import networkx as nx
import pytest

from discopy.photonic.compiler.mbqc import (
    Fusion, FusionNetwork, Measurement, OpenGraph)
from discopy.photonic.compiler.patterns import (
    FusionOp, MeasureOp, NextNodeOp)
from discopy.photonic.compiler.semm import (
    compile_to_fusion_network, compile_to_semm, decompile_from_semm,
    fn_to_semm)
from discopy.photonic.compiler.semm_decompiler import (
    decompile_to_fusion_network)


# Generate many random graphs and confirm all of them can be compiled and
# reconstructed correctly.
# NOTE: This fails when the graph only contains one node since our graph
# structure only stores a dictionary of edges so it doesn't contain any
# information in this case. This would require refactoring the graph
# datastructure
@pytest.mark.parametrize("num_vertices", range(2, 5))
def test_fuzz_semm_compiler(num_vertices: int):
    with open(f"test/photonic/graph_data/graph{num_vertices}c.g6", "rb") as f:
        lines = f.readlines()

    graphs = nx.read_graph6(lines)
    meas = {i: Measurement(i, "XY") for i in range(num_vertices - 1)}

    # This choice of inputs and outputs is completely arbitary.
    # Should write more tests with different inputs and output combinations
    inputs = {0}
    outputs = {num_vertices - 1}

    # For some reason nx.read_graph6 returns a list of graphs if there are many
    # graphs, and the actual graph if there is only one graph, so we need to
    # convert it back into a list here
    graphs = graphs if isinstance(graphs, list) else [graphs]

    for graph in graphs:
        og = OpenGraph(graph, meas, inputs, outputs)

        # If the graph does not have gflow, then we omit this case as
        # compilation will fail.
        if og.find_gflow() is None:
            continue

        ins = compile_to_semm(og)
        og_reconstructed = decompile_from_semm(ins, inputs, outputs)

        assert og.isclose(og_reconstructed)


def test_semm_compiles_a_cover_of_more_than_one_path():
    # next#298: a star has gflow, but no single path covers it, so its
    # fusion network joins two paths with a break and fuses across them.
    # `add_fusion_order` used to recurse forever on the fusion.
    star = nx.Graph([(0, 1), (1, 2), (1, 3)])
    meas = {i: Measurement(0, "XY") for i in range(2)}
    og = OpenGraph(star, meas, {0}, {2, 3})
    assert og.find_gflow() is not None

    ins = compile_to_semm(og)
    assert ins == [
        NextNodeOp(0), MeasureOp(0, meas[0]),
        NextNodeOp(1), FusionOp(3, "X"), MeasureOp(0, meas[1]),
        NextNodeOp(2),
        NextNodeOp(4), MeasureOp(0, Measurement(0, "XZ")),
        NextNodeOp(3), FusionOp(0, "X")]

    # The break joining the two paths is measured in Z, which cuts it out of
    # the resource state, so what reads back is the graph itself.
    assert decompile_from_semm(ins, {0}, {2, 3}).isclose(og)


def test_a_graph_without_gflow_does_not_compile():
    triangle = nx.Graph([(0, 1), (1, 2), (0, 2)])
    meas = {i: Measurement(0, "XY") for i in range(2)}
    og = OpenGraph(triangle, meas, {0}, {2})
    assert og.find_gflow() is None
    with pytest.raises(ValueError, match="gflow"):
        compile_to_semm(og)


def test_fusion_network_joins_the_paths_of_its_cover():
    """A claw has no Hamiltonian path: its cover has two paths, joined by
    one new vertex, and the edge the path misses becomes a fusion."""
    claw = nx.Graph([(0, 1), (0, 2), (0, 3)])
    meas = {i: Measurement(0, "XY") for i in range(2)}
    network = compile_to_fusion_network(OpenGraph(claw, meas, {1}, {2, 3}))
    assert sorted(network.path) == [0, 1, 2, 3, 4]
    assert 4 in network.measurements
    path_edges = set(zip(network.path, network.path[1:]))
    fusion_edges = {(f.node1, f.node2) for f in network.fusions}
    for edge in claw.edges:
        assert {edge, edge[::-1]} & (path_edges | fusion_edges)


def test_fn_to_semm_emits_the_type_of_each_fusion():
    """A Y fusion is emitted as one, so decompiling gives it back."""
    meas = Measurement(0, "XY")
    fusions = [Fusion(0, 2, "Y"), Fusion(1, 2, "X")]
    network = FusionNetwork([0, 1, 2], {0: meas, 1: meas}, fusions)
    ins = fn_to_semm(network, lambda node: [node])
    assert [op.fusion_type for op in ins if isinstance(op, FusionOp)] \
        == ["Y", "X", "Y", "X"]
    assert decompile_to_fusion_network(ins).fusions == fusions


def open_graph(edges, inputs, outputs):
    nodes = {node for edge in edges for node in edge}
    meas = {i: Measurement(0, "XY") for i in sorted(nodes - outputs)}
    return OpenGraph(nx.Graph(edges), meas, inputs, outputs)


@pytest.mark.parametrize("edges, inputs, outputs", [
    # next#1386: a single path, then three paths, where two fused nodes used
    # to be each in the past of the other through the past of an output
    ([(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)], {1}, {0, 3}),
    ([(0, 4), (1, 4), (2, 4), (3, 4)], {3}, {0, 1, 2}),
    # the minimum cover cannot be scheduled and another of two paths can
    ([(0, 1), (1, 2), (1, 3), (2, 4), (3, 5)], {3}, {0, 5}),
    # only a cover with more paths than the minimum can
    ([(0, 2), (1, 2), (1, 3), (1, 4), (2, 4), (3, 5)], {2}, {0, 4}),
])
def test_semm_compiles_a_graph_with_gflow(edges, inputs, outputs):
    og = open_graph(edges, inputs, outputs)
    ins = compile_to_semm(og)
    assert decompile_from_semm(ins, inputs, outputs).isclose(og)


def test_a_node_waits_for_the_photons_of_a_fused_output():
    # Node 4 is in the order of a fusion with the output 3, which is never
    # measured: created at time 3, it is measured at 9, once the last photon
    # of 3 is emitted at 8, hence a delay of 6.
    og = open_graph([(0, 4), (1, 4), (2, 3), (2, 4), (3, 4)], {1}, {0, 3})
    ins = compile_to_semm(og)
    measure = ins[ins.index(NextNodeOp(4)):]
    assert next(op.delay for op in measure if isinstance(op, MeasureOp)) == 6


def test_a_graph_whose_fusions_cannot_be_scheduled_does_not_compile():
    og = open_graph(
        [(0, 1), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (3, 4)],
        {2}, {3, 5})
    assert og.find_gflow() is not None
    with pytest.raises(ValueError, match="can be scheduled"):
        compile_to_semm(og)


def test_fn_to_semm_refuses_a_node_in_its_own_past():
    meas = Measurement(0, "XY")
    network = FusionNetwork([0, 1], {0: meas, 1: meas}, [])
    with pytest.raises(ValueError, match="own past"):
        fn_to_semm(network, lambda node: [node, 1 - node])
