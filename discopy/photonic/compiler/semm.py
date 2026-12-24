"""Functions for compiling a fusion network into instructions executable on a
single emitter multiple measure (SEMM) machine

.. autosummary::
    :template: function.rst
    :nosignatures:
    :toctree:

    compile_to_semm
    decompile_from_semm

"""

from copy import deepcopy

import networkx as nx

from discopy.photonic.compiler.mbqc import (
    Fusion,
    FusionNetwork,
    Measurement,
    OpenGraph,
    PartialOrder,
    add_fusion_order,
    fn_to_open_graph,
    get_fused_neighbours
)
from discopy.photonic.compiler.path_cover import find_min_path_cover
from discopy.photonic.compiler.patterns import (
    FusionOp,
    Instruction,
    MeasureOp,
    NextNodeOp
)
from discopy.photonic.compiler.semm_decompiler import (
    decompile_to_fusion_network)


def compile_to_semm(
    g: OpenGraph,
) -> list[Instruction]:
    """Compiles a graph to a single emitter many measurement device

    An edge that the path cover leaves out is a fusion, and fusions add to the
    order of the gflow, see
    :func:`~discopy.photonic.compiler.mbqc.add_fusion_order`. When the minimum
    path cover orders two nodes each before the other, a path cover that does
    not is compiled instead, and a graph with no such cover raises a
    ``ValueError``.

    Example
    -------
    >>> import networkx as nx
    >>> g = nx.Graph([(0, 1), (1, 2)])
    >>> from discopy.photonic.compiler.mbqc import (
    ...     OpenGraph, Measurement, FusionNetwork)
    >>>
    >>> meas = {i: Measurement(i, "XY") for i in range(2)}
    >>> inputs = [0]
    >>> outputs = [2]
    >>>
    >>> og = OpenGraph(g, meas, inputs, outputs)
    >>> from discopy.photonic.compiler.semm import compile_to_semm
    >>> from discopy.photonic.compiler.patterns import (
    ...    FusionOp,
    ...    MeasureOp,
    ...    NextNodeOp,
    ...    Instruction,
    ... )
    >>> instructions = compile_to_semm(og)
    >>> assert instructions == [
    ...     NextNodeOp(node_id=0),
    ...     MeasureOp(delay=0, measurement=meas[0]),
    ...     NextNodeOp(node_id=1),
    ...     MeasureOp(delay=0, measurement=meas[1]),
    ...     NextNodeOp(node_id=2),
    ... ]
    >>> assert decompile_from_semm(instructions, inputs, outputs).isclose(og)
    """
    gflow = g.find_gflow()
    if gflow is None:
        raise ValueError("Graph does not have gflow")

    # Only the measurements of the graph have a past. An output is never
    # measured, so a node fused to it waits for its photons and no more, and
    # the breaks of the resource state are no nodes of the graph.
    gflow_order = gflow.partial_order()

    def order(node: int) -> list[int]:
        return gflow_order(node) if node in g.measurements else [node]

    sfn = _join_into_network(g, _schedulable_path_cover(g.inside, order))

    # Add the fusion ordering (induced by the corrections needing to be
    # performed from the fusions) to the partial order induced by gflow
    order_with_fusions = add_fusion_order(sfn.fusions, order)

    ins = fn_to_semm(sfn, order_with_fusions)
    return ins


def decompile_from_semm(
    ins: list[Instruction],
    inputs: set[int],
    outputs: set[int],
) -> OpenGraph:
    """Decompiles from instructions on an SEMM device back into an open
    graph

    Example
    -------
    >>> from discopy.photonic.compiler.mbqc import (
    ...     OpenGraph, Measurement, FusionNetwork)
    >>> from discopy.photonic.compiler.semm import decompile_from_semm
    >>> from discopy.photonic.compiler.patterns import (
    ...    FusionOp,
    ...    MeasureOp,
    ...    NextNodeOp,
    ...    Instruction,
    ... )
    >>> meas = {i: Measurement(0.5*i, "XY") for i in range(2)}
    >>> ins = [
    ...     NextNodeOp(node_id=0),
    ...     MeasureOp(delay=0, measurement=meas[0]),
    ...     NextNodeOp(node_id=1),
    ...     MeasureOp(delay=0, measurement=meas[1]),
    ...     NextNodeOp(node_id=2),
    ... ]
    >>>
    >>> import networkx as nx
    >>> g = nx.Graph([(0, 1), (1, 2)])
    >>>
    >>> inputs = {0}
    >>> outputs = {2}
    >>>
    >>> og = OpenGraph(g, meas, inputs, outputs)
    >>> assert decompile_from_semm(ins, inputs, outputs).isclose(og)
    """
    sfn = decompile_to_fusion_network(ins)
    g = fn_to_open_graph(sfn, inputs, outputs)
    return g


def fn_to_semm(fn: FusionNetwork, order: PartialOrder) -> list[Instruction]:
    """Compiles the fusion network into a series of instructions that can be
    executed on a single emitter/multi measurement machine.

    Assumes any additional correction induces by the fusions have already been
    incorporated into the given partial order.
    """

    c = get_creation_times(fn)
    m = get_measurement_times(fn, order, c)
    f = _get_fusion_photons(fn)

    ins: list[Instruction] = []

    photon = 0
    for v in fn.path:
        ins.append(NextNodeOp(v))

        # One photon for each fusion of the node, in the order of `fusions`
        for fusion in fn.fusions:
            if not fusion.contains(v):
                continue
            photon += 1
            pair = f[photon]

            delay = max(0, pair - photon)
            ins.append(FusionOp(delay, fusion.fusion_type))

        # Node "v" is an output, and therefore isn't measured
        if v not in fn.measurements:
            continue

        # Calculate measurement delay
        photon += 1
        measurement = fn.measurements[v]
        delay = max(0, m[v] - c[v])
        ins.append(MeasureOp(delay, measurement))

    return ins


# Convert the fusions between nodes into fusions beteen specific photons
# There are more optimisations I could perform here to reduce the delay, but
# for now we will choose an arbitrary order for simplicity
#
# If photon 1 fuses with photon 5, then there will be two entries in the
# returned dictionary. 1: 5, and 5: 1
#
# The photons are numbered by the same walk over the path as `fn_to_semm`,
# rather than computed from the creation times: the machine emits one photon
# per fusion of a node and then one to measure it, which an output has not.
def _get_fusion_photons(fn: FusionNetwork) -> dict[int, int]:
    photon = 0
    photons: dict[tuple[int, int], list[int]] = {}

    for node in fn.path:
        for nbr in get_fused_neighbours(fn.fusions, node):
            photon += 1
            photons.setdefault((node, nbr), []).append(photon)
        photon += node in fn.measurements

    # Two nodes may be fused more than once, so the photons of a pair are
    # paired up by occurrence: both sides list them in the order of `fusions`.
    return {one: other
            for (node, nbr), ones in photons.items()
            for one, other in zip(ones, photons[nbr, node])}


# Returns the number of fusion edges a node has
def _num_fusions(fusions: list[Fusion], node: int) -> int:
    return sum(fusion.contains(node) for fusion in fusions)


def get_creation_times(fn: FusionNetwork) -> dict[int, int]:
    """Returns the creation time of the measurement photon of every node,
    keyed by node ID: the path of a fusion network is a list of node IDs in
    the order the resource state emits them, which is not the order of the
    IDs themselves as soon as its paths are joined."""
    acc = 0
    c = {}
    for node in fn.path:
        # One photon for each fusion, and one measurement photon, which an
        # output has not: it is not measured, so the machine emits nothing
        # for it and the next node's photons come straight after.
        acc += _num_fusions(fn.fusions, node)\
            + (node in fn.measurements)
        c[node] = acc

    return c


def get_measurement_times(
    fn: FusionNetwork, order: PartialOrder, c: dict[int, int]
) -> dict[int, int]:
    """Returns the time the measurement photon of a given node can be
    measured, keyed by node ID as :func:`get_creation_times` is

    Raises a ``ValueError`` when ``order`` puts a node in its own past."""

    m: dict[int, int] = {}

    # The nodes whose time is being evaluated, each in the past of the last
    pending: set[int] = set()

    # Recursively evaluate all the measurement times
    def get_measurement(node: int) -> int:
        if node in m:
            return m[node]

        if node in pending:
            raise ValueError(f"Node {node} is in its own past")
        pending.add(node)

        past = order(node)
        # Don't want to recurse forever
        past.remove(node)

        if len(past) == 0:
            m[node] = c[node]
            return m[node]

        latest_past_measurement = 0
        if len(past) != 0:
            latest_past_measurement = max(get_measurement(u) for u in past) + 1

        m[node] = max(c[node], latest_past_measurement)
        return m[node]

    for v in fn.path:
        get_measurement(v)

    return m


def compile_to_fusion_network(og: OpenGraph) -> FusionNetwork:
    """Compiles an open graph into a fusion network for FBQC with LRS"""

    return _join_into_network(og, find_min_path_cover(og.inside))


# Whether no two nodes are each in the past of the other once the order is
# closed under the fusions
def _is_schedulable(
    nodes, fusions: list[Fusion], order: PartialOrder
) -> bool:
    past = add_fusion_order(fusions, order)
    return nx.is_directed_acyclic_graph(nx.DiGraph(
        (u, v) for v in nodes for u in past(v) if u != v))


# The minimum path cover if it is schedulable, else one that is. Fusing one
# more edge only adds to the pasts, so a cover must take an edge of every
# unschedulable set of fusions: the search branches on the edges of one.
def _schedulable_path_cover(
    g: nx.Graph, order: PartialOrder
) -> list[list[int]]:
    minimum = find_min_path_cover(g)
    if _is_schedulable(g.nodes, _calculate_x_fusions(g, minimum), order):
        return minimum

    def schedulable(edges: list) -> bool:
        return _is_schedulable(
            g.nodes, [Fusion(u, v, "X") for u, v in edges], order)

    def fits(cover: nx.Graph, u: int, v: int) -> bool:
        return cover.degree[u] < 2 and cover.degree[v] < 2\
            and not nx.has_path(cover, u, v)

    def search(cover: nx.Graph, fused: list) -> nx.Graph | None:
        conflict = rest = [e for e in g.edges if not cover.has_edge(*e)]
        if schedulable(rest):
            for u, v in rest:  # The more edges covered, the fewer paths
                if fits(cover, u, v):
                    cover.add_edge(u, v)
            return cover

        for edge in rest:
            smaller = [e for e in conflict if e != edge]
            if not schedulable(smaller):
                conflict = smaller

        for edge in conflict:
            if edge in fused:
                continue
            if fits(cover, *edge):
                bigger = cover.copy()
                bigger.add_edge(*edge)
                found = search(bigger, fused)
                if found is not None:
                    return found
            fused = [*fused, edge]
            if not schedulable(fused):
                break
        return None

    cover = search(nx.empty_graph(g.nodes), [])
    if cover is None:
        raise ValueError(
            "No path cover of the graph can be scheduled: every choice of "
            "fusions puts two nodes each in the past of the other")

    # Each component is a path, walked from one of its ends
    return [list(nx.dfs_preorder_nodes(cover, min(c, key=cover.degree)))
            for c in nx.connected_components(cover)]


# The fusion network of a path cover of an open graph
def _join_into_network(
    og: OpenGraph, pc: list[list[int]]
) -> FusionNetwork:
    path, new_vertices = _join_paths(pc)

    fusions = _calculate_x_fusions(og.inside, pc)

    meas = deepcopy(og.measurements)

    # Add in all the breaks in the linear resource state: measuring a photon
    # in Z cuts it out of the state, with the two edges of the path.
    for i in new_vertices:
        meas[i] = Measurement(0, "XZ")

    return FusionNetwork(path, meas, fusions)


# Calculates the X fusions required to implement the graph given the path cover
def _calculate_x_fusions(g: nx.Graph, paths: list[list[int]]) -> list[Fusion]:
    path_cover_edges: set[tuple[int, int]] = set()

    for path in paths:
        edges = _path_to_edges(path)
        path_cover_edges = path_cover_edges.union(edges)

    graph_edges = g.edges()

    # The edges are all bidirectional so lets keep them in sorted order
    # so they correct remove the edges in the line before
    graph_edges_sorted = {_sorted_tuple(a, b) for a, b in graph_edges}
    path_cover_edges_sorted = {
        _sorted_tuple(a, b) for a, b in path_cover_edges
    }

    remaining_edges = list(graph_edges_sorted - path_cover_edges_sorted)

    fusions = [Fusion(e[0], e[1], "X") for e in remaining_edges]
    return fusions


# Returns a tuple sorted in ascending order
def _sorted_tuple(a: int, b: int) -> tuple[int, int]:
    return (min(a, b), max(a, b))


# Converts a path [1, 4, 6, 3] to a list of the individual edges [1, 4], [4,
# 6], [6, 3]
def _path_to_edges(path: list[int]) -> list[tuple[int, int]]:
    return [(path[i], path[i + 1]) for i in range(len(path) - 1)]


# Joins paths together with an additional vertex.
# Returns the fully joined path along with a list containing the IDs of the
# newly added vertices.
# For example: if we were given [[0, 1], [2, 3]], it would use a new node 4 to
# join the two paths and return [[0, 1, 4, 2, 3], [4]]
def _join_paths(paths: list[list[int]]) -> tuple[list[int], list[int]]:
    total_path = paths[0]
    next_vertex = max(max(p) for p in paths) + 1
    new_vertices = []

    for p in paths[1:]:
        total_path.append(next_vertex)
        total_path.extend(p)
        new_vertices.append(next_vertex)
        next_vertex += 1

    return (total_path, new_vertices)
