# -*- coding: utf-8 -*-

"""
The double category of drawings, in which horizontal wires are drawn
horizontally and vertical ones vertically, see :mod:`~discopy.double.monoidal`.

A :class:`Drawing` fills the slice between two staircases, both from its
bottom left corner to its top right one. It is the wiring of some boxes,
with a stub for each wire that leaves through an edge, and it composes by
gluing stubs along an edge. The rest is its :class:`Layout`, which depends on
nothing but the wiring:

* every wire is one straight line between two boxes, a vertical one at a
  fixed ``x`` and a horizontal one at a fixed ``y``;
* a permutation, see :mod:`~discopy.double.symmetric`, bends the wires that
  it cannot keep straight, in the region between its two staircases, so that
  two of them cross once if it swaps them and not at all otherwise;
* a box is the region between the staircases of its domain and codomain, a
  rectangle when it is a square and a staircase polygon otherwise;
* wires, boxes and the edges of the slice are at least a :data:`MARGIN`
  apart, which a box and its slice share, so that the slice of a box is the
  box grown by one margin and has square corners at its two ends;
* two wires that cross one edge are at least a ``wire_gap`` apart, or the
  width of the label between them;
* a label sits at the point where it fits that is nearest the centre of the
  diagonal of its box, on the line orthogonal to that diagonal, and the box
  grows until the label fits with its own margin, see :func:`label_size`.

Such straight lines always exist: a wire meets a box at a right angle, and
the angles around each region add up to those of a polygon, so the diagram is
an orthogonal graph, see :cite:t:`Tamassia87`. The layout is the one with the
shortest wires and the smallest boxes, a linear program in the abscissas and
one in the ordinates.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Outline
    Layout
    Drawing

.. autosummary::
    :template: function.rst
    :nosignatures:
    :toctree:

    shortest

Example
-------
A box that is not a square, between two staircases of two steps:

>>> from discopy.double.monoidal import Staircase, Ty, Wire
>>> def H(name):
...     return Ty(Wire(name, is_horizontal=True))
>>> f = Staircase.Box("f", H("L1") @ Ty("X1") @ H("L2") @ Ty("X2"),
...                   Ty("Y1") @ H("R1") @ Ty("Y2") @ H("R2"))
>>> f.draw(doctest="docs/_static/double/two-steps.svg")

.. image:: /_static/double/two-steps.svg
    :align: center

The centre of the diagonal of this one is on a corner, so the box makes room
for its label next to it:

>>> dom, cod = Ty(), Ty()
>>> for i in range(1, 7):
...     dom = dom @ H(f"L{i}") @ Ty(f"X{i}")
>>> for i in range(1, 5):
...     cod = cod @ Ty(f"Y{i}") @ H(f"R{i}")
>>> Staircase.Box("f", dom, cod @ Ty("Y5")).draw(
...     doctest="docs/_static/double/six-steps.svg")

.. image:: /_static/double/six-steps.svg
    :align: center

The two staircases of a box can have different numbers of steps, and the box
still composes with one that has the same staircase:

>>> def stairs(x, y, n, up_first):
...     steps = [(H(f"{x}{i}"), Ty(f"{y}{i}")) for i in range(1, n + 1)]
...     return Ty().tensor(*(
...         z for up, right in steps
...         for z in ((up, right) if up_first else (right, up))))
>>> upper, middle = stairs("L", "X", 3, True), stairs("R", "Y", 2, False)
>>> f = Staircase.Box("f", upper, middle)
>>> f.draw(doctest="docs/_static/double/three-over-two.svg")

.. image:: /_static/double/three-over-two.svg
    :align: center

>>> g = Staircase.Box("g", middle, Ty("Z") @ H("S"))
>>> (f >> g).draw(doctest="docs/_static/double/composite.svg")

.. image:: /_static/double/composite.svg
    :align: center

Any number of wires can cross an edge, and none cross this lower staircase:

>>> Staircase.Box(
...     "f", H("L1") @ H("L2") @ Ty("X1") @ H("L3") @ Ty("X2") @ Ty("X3"),
...     Ty("Y1") @ Ty("Y2") @ H("R1") @ Ty("Y3") @ H("R2") @ H("R3")).draw(
...         doctest="docs/_static/double/many-wires.svg")

.. image:: /_static/double/many-wires.svg
    :align: center

>>> Staircase.Box("f", stairs("L", "X", 2, True), Ty()).draw(
...     doctest="docs/_static/double/no-codomain.svg")

.. image:: /_static/double/no-codomain.svg
    :align: center

The pinwheel, a square that no sequence of ``>>`` and ``@`` composes:

>>> from discopy.double.monoidal import Box, Colour, Diagram
>>> regions = [[Colour(name) for name in row.split()] for row in [
...     "mistyrose lightyellow honeydew lavender",
...     "lightcyan linen aliceblue beige",
...     "thistle seashell mintcream lavenderblush",
...     "cornsilk azure oldlace gainsboro"]]
>>> def x(i, j):
...     return Ty(Wire(f"x{i}{j}", regions[i][j], regions[i][j + 1]))
>>> def y(i, j):
...     return Ty(Wire(f"y{i}{j}", regions[i + 1][j], regions[i][j],
...                    is_horizontal=True))
>>> top = Box("top", x(0, 0) @ x(0, 1), x(1, 0) @ x(1, 1), y(0, 0), y(0, 2))
>>> left = Box("left", x(1, 0), x(3, 0),
...            y(2, 0) @ y(1, 0), y(2, 1) @ y(1, 1))
>>> middle = Box("middle", x(1, 1), x(2, 1), y(1, 1), y(1, 2))
>>> right = Box("right", x(0, 2), x(2, 2),
...             y(1, 2) @ y(0, 2), y(1, 3) @ y(0, 3))
>>> bottom = Box("bottom", x(2, 1) @ x(2, 2), x(3, 1) @ x(3, 2),
...              y(2, 1), y(2, 3))
>>> pinwheel = Diagram(
...     y(2, 0) @ y(1, 0) @ top.inside @ x(0, 2)
...     >> left.inside @ x(1, 1) @ y(0, 2) @ x(0, 2)
...     >> x(3, 0) @ y(2, 1) @ middle.inside @ y(0, 2) @ x(0, 2)
...     >> x(3, 0) @ y(2, 1) @ x(2, 1) @ right.inside
...     >> x(3, 0) @ bottom.inside @ y(1, 3) @ y(0, 3))
>>> pinwheel.draw(doctest="docs/_static/double/pinwheel.svg")

.. image:: /_static/double/pinwheel.svg
    :align: center
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import cached_property
from itertools import combinations, pairwise, product
from math import hypot, inf
from typing import NamedTuple, TYPE_CHECKING

import networkx as nx

from discopy import messages
from discopy.config import BOX_DRAWING_ATTRIBUTES, DRAWING_DEFAULT, wire_label
from discopy.double.monoidal import (
    Diagonal, Diagram, Layer, Staircase, Ty, Wire)
from discopy.drawing import backend
from discopy.symmetric import Permutation
from discopy.utils import Point, RichDisplay, text_width, unbiased

if TYPE_CHECKING:
    from discopy import monoidal
    from discopy.double.monoidal import Colour
    from discopy.drawing.backend import Backend

#: The least distance between a wire and the edge of a box or of a slice.
MARGIN = DRAWING_DEFAULT["box_margin"]

#: Half the length in which a wire bends through a permutation.
BEND = 2 * MARGIN


class Bound(NamedTuple):
    """
    The constraint that ``low + gap <= high``, for two variables of one
    ``axis``, 0 for abscissas and 1 for ordinates.

    >>> assert Bound(axis=0, low=0, high=1, gap=.5).gap == 2 * MARGIN
    """
    axis: int
    low: int
    high: int
    gap: float


def shortest(size: int, bounds: list[tuple[int, int, float]],
             costs: list[tuple[int, int, int]]) -> list[float] | None:
    """
    The variables that minimise the sum of ``weight * (high - low)`` over the
    ``costs`` ``(low, high, weight)`` subject to ``low + gap <= high`` for
    each of the ``bounds`` ``(low, high, gap)``, or ``None`` when no variables
    satisfy the bounds. Variable ``0`` is the least one, at zero, and ``1`` the
    greatest one.

    Of all the solutions it takes the middle, the mean of the least one and
    of the greatest one, so that what is free to move is centred. The program
    is dual to a flow of minimal cost, which is solved over the integers.

    Parameters:
        size : The number of variables.
        bounds : The constraints.
        costs : The lengths to minimise.

    Example
    -------
    >>> shortest(3, [(0, 2, 1), (2, 1, 1), (0, 1, 4)], [(0, 1, 1)])
    [0.0, 4.0, 2.0]
    >>> assert shortest(2, [(0, 1, 1), (1, 0, 0)], []) is None
    """
    grid, gaps = 64, {}
    for low, high, gap in bounds:
        gaps[low, high] = max(gaps.get((low, high), -inf), round(gap * grid))
    if longest_paths(size, gaps, 0) is None:
        return None
    flow = nx.DiGraph()
    flow.add_nodes_from(range(size), demand=0)
    for low, high, weight in costs:
        flow.nodes[high]["demand"] += weight
        flow.nodes[low]["demand"] -= weight
    flow.add_weighted_edges_from(
        (low, high, -gap) for (low, high), gap in gaps.items())
    _, flows = nx.network_simplex(flow)
    tight = {(high, low): -gap for (low, high), gap in gaps.items()
             if flows[low][high]}
    gaps = {key: max(gaps.get(key, -inf), tight.get(key, -inf))
            for key in gaps | tight}
    reverse = {(high, low): gap for (low, high), gap in gaps.items()}
    least, most = (longest_paths(size, arcs, end) or []
                   for end, arcs in enumerate((gaps, reverse)))
    return [(a + least[1] - b) / 2 / grid for a, b in zip(least, most)]


def longest_paths(size: int, gaps: dict[tuple[int, int], int],
                  source: int) -> list[float] | None:
    """
    The length of the longest path to each vertex from a ``source``, or
    ``None`` when they are unbounded.

    >>> longest_paths(3, {(0, 1): 1, (1, 2): 1, (0, 2): 1}, 0)
    [0, 1, 2]
    """
    result, successors = [-inf] * size, [[] for _ in range(size)]
    for (low, high), gap in gaps.items():
        successors[low].append((high, gap))
    result[source], frontier = 0, {source: None}
    for _ in range(size + 1):
        changed = {}
        for low in frontier:
            for high, gap in successors[low]:
                if result[low] + gap > result[high]:
                    result[high] = result[low] + gap
                    changed[high] = None
        if not changed:
            return result
        frontier = changed
    return None


def steps(typ: Ty, horizontal_first: bool) -> list[tuple[list, list]]:
    """
    The steps of a staircase, each one edge followed by an edge at a right
    angle to it, given by the indices of the wires that cross them.

    >>> from discopy.double.monoidal import Ty, Wire
    >>> L, X = Ty(Wire("L", is_horizontal=True)), Ty("X")
    >>> steps(L @ X @ X @ L, True), steps(L @ X, False)
    ([([0], [1, 2]), ([3], [])], [([], [0]), ([1], [])])
    """
    edges = [[]]
    for i, x in enumerate(typ.inside):
        while x.is_horizontal != (horizontal_first == (len(edges) % 2 == 1)):
            edges.append([])
        edges[-1].append(i)
    edges += [[]] * (len(edges) % 2)
    return list(zip(edges[::2], edges[1::2]))


@dataclass
class Outline:
    """
    The two staircases around a box or a slice, from its bottom left corner to
    its top right one: ``upper`` goes up first and ``lower`` goes right first,
    each given by the abscissas and the ordinates where it turns.

    A corner is named by its cardinal points. The convex corners at ``nw`` and
    ``se`` are where a staircase turns away from the inside, the concave ones
    at ``notches`` where it turns towards it.

    Parameters:
        upper : The abscissas and the ordinates of the upper staircase.
        lower : The abscissas and the ordinates of the lower staircase.

    Example
    -------
    >>> L_shape = Outline(([0, 2, 3], [0, 1, 3]), ([0, 3], [0, 3]))
    >>> L_shape.nw, L_shape.se, L_shape.notches
    ([(0, 1), (2, 3)], [(3, 0)], ([(2, 1)], []))
    >>> L_shape.points
    [(0, 0), (0, 1), (2, 1), (2, 3), (3, 3), (3, 0)]
    """
    upper: tuple[list, list]
    lower: tuple[list, list]

    sw = property(lambda self: [(self.upper[0][0], self.upper[1][0])])
    ne = property(lambda self: [(self.upper[0][-1], self.upper[1][-1])])
    nw = property(lambda self: list(zip(self.upper[0], self.upper[1][1:])))
    se = property(lambda self: list(zip(self.lower[0][1:], self.lower[1])))
    notches = property(lambda self: tuple(
        list(zip(*side))[1:-1] for side in (self.upper, self.lower)))

    @property
    def points(self) -> list[tuple]:
        """ The corners clockwise, starting from the bottom left one. """
        def path(convex, notches):
            return [p for pair in zip(convex, notches) for p in pair]\
                + convex[-1:]
        above, below = self.notches
        return self.sw + path(self.nw, above) + self.ne\
            + path(self.se, below)[::-1]

    def at(self, xs, ys) -> Outline:
        """ The outline with its variables replaced by their values. """
        return Outline(*(
            ([xs[x] for x in side[0]], [ys[y] for y in side[1]])
            for side in (self.upper, self.lower)))

    def contains(self, point: Point) -> bool:
        """ Whether a point is inside the outline. """
        x, y = point
        return any(a < x and y < b for a, b in self.nw)\
            and any(x < a and b < y for a, b in self.se)

    def label(self, width: float, height: float) -> Point | None:
        """
        Where the centre of a label of some size goes: at the point nearest the
        centre of the diagonal where the label fits, on the line through it
        orthogonal to the diagonal, below the diagonal when there are two, or
        ``None`` when it fits nowhere.

        A label fits when it fits in one of the largest rectangles, each of
        which spans from a corner at ``nw`` to one at ``se``.

        >>> square = Outline(([0, 4], [0, 4]), ([0, 4], [0, 4]))
        >>> square.label(1, 1)
        Point(x=2.0, y=2.0)
        >>> L_shape = Outline(([0, 3, 4], [0, 1, 4]), ([0, 4], [0, 4]))
        >>> L_shape.label(.5, .5)
        Point(x=3.25, y=0.75)
        """
        (left, bottom), (right, top) = *self.sw, *self.ne
        centre = Point((left + right) / 2, (bottom + top) / 2)
        length = hypot(right - left, top - bottom)
        normal = (top - bottom) / length, (left - right) / length
        best = []
        for (x0, y1), (x1, y0) in product(self.nw, self.se):
            low = Point(x0 + width / 2, y0 + height / 2)
            high = Point(x1 - width / 2, y1 - height / 2)
            if low.x > high.x or low.y > high.y:
                continue
            ends = [sorted(((a - c) / n, (b - c) / n)) for a, b, c, n in zip(
                low, high, centre, normal)]
            start, stop = (f(x) for f, x in zip((max, min), zip(*ends)))
            if start <= stop:
                t = min(max(start, 0), stop)
                best.append((0, abs(t), -t, centre.shift(
                    t * normal[0], t * normal[1])))
            else:  # The line misses the places where the label fits.
                point = Point(*(min(max(c, a), b) for a, b, c in zip(
                    low, high, centre)))
                best.append((1, hypot(
                    point.x - centre.x, point.y - centre.y), 0, point))
        return min(best)[-1] if best else None


def pieces(diagram: Staircase | Layer) -> list[tuple[monoidal.Box, int]]:
    """
    The boxes of a staircase or of a layer with the number of wires on their
    left, each permutation cut into those that permute consecutive wires and
    can be cut no more, without the wires that it leaves in place.

    >>> from discopy.double.symmetric import Staircase
    >>> xs = Ty("X", "Y", "Z", "W", "V")
    >>> perm = Staircase.permutation([1, 0, 2, 4, 3], xs)
    >>> for box, offset in pieces(perm):
    ...     print(box, offset)
    Swap(X, Y) 0
    Swap(W, V) 3
    """
    result, items = [], zip(diagram.boxes, diagram.offsets)\
        if isinstance(diagram, Staircase) else diagram.boxes_and_offsets
    for box, offset in items:
        if not isinstance(box, Permutation):
            result.append((box, offset))
            continue
        start = 0
        for stop in range(1, len(box.perm) + 1):
            if max(box.perm[:stop]) < stop:
                if stop - start > 1:
                    result.append((box.ar.Permutation(box.dom[start:stop], [
                        i - start for i in box.perm[start:stop]]),
                        offset + start))
                start = stop
    return result


class Strand(NamedTuple):
    """
    A wire of a staircase from ``source`` to ``target``, each the index of a
    box, ``None`` for the edge of the slice, and that of the wire in the
    codomain, respectively the domain, of that box.

    >>> strand, = strands(Staircase.id(Ty("X")))
    >>> assert strand == Strand(Wire("X"), (None, 0), (None, 0))
    """
    wire: Wire
    source: tuple[int | None, int]
    target: tuple[int | None, int]


def strands(staircase: Staircase) -> list[Strand]:
    """
    The wires of a staircase, in the order they come in, then out of each box.

    >>> from discopy.double.monoidal import Staircase, Ty
    >>> f = Staircase.Box("f", Ty("X"), Ty("Y"))
    >>> for x, source, target in strands(f >> f[::-1]):
    ...     print(x, source, target)
    X (None, 0) (0, 0)
    Y (0, 0) (1, 0)
    X (1, 0) (None, 0)
    """
    result, row = [], []

    def start(typ, source):
        row = [len(result) + i for i in range(len(typ))]
        result.extend((x, (source, i)) for i, x in enumerate(typ.inside))
        return row
    row, targets = start(staircase.dom, None), {}
    for j, (box, offset) in enumerate(pieces(staircase)):
        stop = offset + len(box.dom)
        targets |= {k: (j, i) for i, k in enumerate(row[offset:stop])}
        row[offset:stop] = start(box.cod, j)
    targets |= {k: (None, i) for i, k in enumerate(row)}
    return [Strand(x, s, targets[k]) for k, (x, s) in enumerate(result)]


def relations(staircase: Staircase) -> tuple[nx.DiGraph, nx.DiGraph]:
    """
    Two graphs on the boxes and the :func:`strands` of a staircase, numbered
    in this order, whose paths say which of two is before the other, i.e.
    towards the top left, or else beside it, i.e. towards the bottom left.

    The first follows the wires and the second crosses them, from the region
    on one side of a wire or a box to that on the other, as in the visibility
    representations of :cite:t:`TamassiaTollis86`. A box with no domain cuts
    its region in two, after the box that opens the region and the boxes with
    no codomain that it finds there.

    >>> from discopy.double.monoidal import Staircase, Ty
    >>> f, g = (Staircase.Box(name, Ty("X"), Ty("X")) for name in "fg")
    >>> before, beside = relations(f >> g)
    >>> assert nx.has_path(before, 0, 1) and not nx.has_path(beside, 0, 1)
    >>> before, beside = relations(f @ g)
    >>> assert nx.has_path(beside, 0, 1) and not nx.has_path(before, 0, 1)
    """
    before, beside, size = nx.DiGraph(), nx.DiGraph(), len(pieces(staircase))
    wires = strands(staircase)
    before.add_nodes_from(range(size + len(wires)))
    beside.add_nodes_from(range(size + len(wires)))
    outputs = {source: size + k for k, (_, source, _) in enumerate(wires)}

    openings = {}

    def region(opening=None):
        i = beside.number_of_nodes()
        beside.add_edge(("into", i), ("from", i))
        openings[i] = opening
        return i

    def cross(items, regions):
        for left, item, right in zip(regions, items, regions[1:]):
            beside.add_edge(("from", left), item)
            beside.add_edge(item, ("into", right))
    items = [outputs[None, i] for i in range(len(staircase.dom))]
    regions = [region() for _ in range(len(items) + 1)]
    cross(items, regions)
    for j, (box, offset) in enumerate(pieces(staircase)):
        places = [-1] + [i for i, k in enumerate(items) if k >= size]\
            + [len(items)]
        start, stop = (places[offset + 1], places[offset + len(box.dom)] + 1)\
            if box.dom else (places[offset] + 1, places[offset + 1])
        before.add_edges_from((k, j) for k in items[start:stop])
        left, right = regions[start], regions[stop]
        if start == stop:
            opening = openings[regions[start]]
            if opening is not None:
                before.add_edge(opening, j)
            left, right = region(opening), region(opening)
            beside.add_edge(("into", regions[start]), ("from", left))
            beside.add_edge(("into", right), ("from", regions[start]))
        cross([j], [left, right])
        found = [outputs[j, i] for i in range(len(box.cod))]
        before.add_edges_from((j, k) for k in found)
        items[start:stop] = found or [j]
        regions[start:stop + 1] = [left] + [
            region(j) for _ in found[1:]] + [right]
        cross(items, regions)
    return before, beside


class Bend(NamedTuple):
    """
    A wire through a permutation, given by variables: the lines it comes in
    and goes out on, the edges at its two ``ends``, the bounds of its lines and
    the ``turn`` around which it goes from one line to the other, within
    :data:`BEND`.

    >>> bend = Bend(is_horizontal=False, source=0, lines=(0, 0), ends=(1, 0),
    ...             span=(0, 0), turn=2, is_bent=False)
    >>> start, *_, stop = bend.at(xs=[3], ys=[0, 1, .5])
    >>> assert start == (3, 1) and stop == (3, 0)
    """
    is_horizontal: bool
    source: int
    lines: tuple[int, int]
    ends: tuple[int, int]
    span: tuple[int, int]
    turn: int
    is_bent: bool

    def pass_by(self, other: Bend) -> list[list[Bound]]:
        """
        The ways to cross another wire, whose output comes after, once if the
        permutation swaps them and not at all otherwise.

        >>> f, g = (Bend(False, i, (i, i), (0, 1), (i, i), 5 + i, True)
        ...         for i in range(2))
        >>> assert len(f.pass_by(g)) == 3 and not g.pass_by(f)
        """
        is_swap, axis = self.source > other.source, int(self.is_horizontal)
        if self.is_horizontal == other.is_horizontal:
            if is_swap:
                return []
            # Of two that go the same way, the one in front turns first.
            forward, back = (
                [Bound(axis, x.lines[k], x.lines[1 - k], 0)
                 for x in (self, other)] for k in range(2))
            turns = [Bound(1 - axis, self.turn, other.turn, 0),
                     Bound(1 - axis, other.turn, self.turn, 0)]
            return [[Bound(axis, self.span[1], other.span[0], MARGIN)],
                    [*forward, turns[axis]], [*back, turns[1 - axis]]]
        down, across = (other, self) if axis else (self, other)
        after = [[Bound(1, down.turn, across.span[0], BEND)],
                 [Bound(0, down.span[1], across.turn, BEND)]]
        before = [[Bound(1, across.span[1], down.turn, BEND)],
                  [Bound(0, across.turn, down.span[0], BEND)]]
        if is_swap and axis:  # Both turn, one into the other.
            return [[Bound(0, down.span[0], across.turn, MARGIN),
                     Bound(0, across.turn, down.span[1], MARGIN),
                     Bound(1, across.span[0], down.turn, MARGIN),
                     Bound(1, down.turn, across.span[1], MARGIN)]]
        return after + before if is_swap else before if axis else after

    def at(self, xs, ys) -> tuple[Point, ...]:
        """
        The points of the wire: its two ends and the control points of the
        cubic Bezier curve between its lines.

        >>> bend = Bend(False, 0, (0, 1), (1, 0), (0, 1), 2, True)
        >>> for x, y in bend.at([0, 3], [0, 2, 1]):
        ...     print(x, y)
        0 2
        0 1.5
        0 1
        3 1
        3 0.5
        3 0
        """
        along, across = (xs, ys) if self.is_horizontal else (ys, xs)
        (start, stop), (first, last), turn = (
            [across[i] for i in self.lines], [along[i] for i in self.ends],
            along[self.turn])
        half = (BEND if self.is_bent else MARGIN) * (1 if first < last else -1)
        points = ((first, start), (turn - half, start), (turn, start),
                  (turn, stop), (turn + half, stop), (last, stop))
        return tuple(Point(*(p if self.is_horizontal else p[::-1]))
                     for p in points)


class Layout:  # pylint: disable=too-many-instance-attributes
    """
    The layout of a staircase, the :class:`Outline`
    of the slice and of each box and the two ends of each wire.

    An edge is a variable, the abscissa of a vertical one and the ordinate of a
    horizontal one, and so is the line of a wire. What touches is kept apart by
    ``bounds``. What does not is kept apart by a choice, one of two boxes
    being either above the other or on its left, and the layout chooses what
    is closest to hold already, going back on a choice when the bounds have no
    solution.

    Parameters:
        staircase : The staircase to lay out.
        is_mirrored : Whether it goes along the NW-SE diagonal, in which case
            this is the layout of its mirror image, with room for the labels
            of vertical wires on their left.

    Example
    -------
    >>> from discopy.double.monoidal import Box, Ty, Wire
    >>> L = Ty(Wire("L", is_horizontal=True))
    >>> layout = Layout(Box("f", Ty("X"), Ty("Y"), L, L).inside)
    >>> layout.slice.points
    [(0.0, 0.0), (0.0, 1.0), (1.0, 1.0), (1.0, 0.0)]
    >>> layout.boxes[0].points
    [(0.25, 0.25), (0.25, 0.75), (0.75, 0.75), (0.75, 0.25)]
    >>> for line in layout.lines:
    ...     print(*map(tuple, line))
    (0.0, 0.5) (0.25, 0.5)
    (0.5, 1.0) (0.5, 0.75)
    (0.5, 0.25) (0.5, 0.0)
    (0.75, 0.5) (1.0, 0.5)
    """
    def __init__(self, staircase: Staircase, is_mirrored: bool = False):
        self.drawn = [box for layer in staircase.inside for box, _ in (
            pieces(layer)[::-1] if is_mirrored else pieces(layer))]
        if is_mirrored:
            staircase = staircase.ar(
                tuple(layer.flip() for layer in staircase.inside),
                staircase.dom.dagger(), staircase.cod.dagger())
        self.staircase, self.strands = staircase, strands(staircase)
        self.is_mirrored = is_mirrored
        self.labels = [
            wire.dagger() if is_mirrored and not wire.is_horizontal else wire
            for wire, *_ in self.strands]
        self.sizes, self.bounds, self.choices = [2, 2], [], []
        self.costs, self.edges = ([(0, 1, 1)], [(0, 1, 1)]), {}
        self.tracks = [self.variable(int(x.is_horizontal))
                       for x, *_ in self.strands]
        frame = self.outline(None, staircase.dom, staircase.cod)
        shapes = [self.outline(j, box.dom, box.cod)
                  for j, (box, _) in enumerate(pieces(staircase))]
        bends = [end for j, (box, _) in enumerate(pieces(staircase))
                 if isinstance(box, Permutation)
                 for end in self.permute(j, box, shapes[j])]
        ends = [self.connect(*item) for item in zip(self.strands, self.tracks)]
        self.choices += self.separations(frame, shapes, ends)
        values = self.solve(shapes)
        self.slice = frame.at(*values)
        self.boxes = [shape.at(*values) for shape in shapes]
        self.lines = [tuple(
            Point(values[0][x], values[1][y]) for x, y in end) for end in ends]
        self.bends = [bend.at(*values) for bend in bends]

    def variable(self, axis: int) -> int:
        """ A new variable. """
        self.sizes[axis] += 1
        return self.sizes[axis] - 1

    def outline(self, j: int | None, dom: Ty, cod: Ty) -> Outline:
        """
        The outline of box ``j``, or of the slice when it is ``None``, whose
        ``upper`` staircase is ``dom`` and whose ``lower`` one is ``cod``.

        A wire is a margin away from the ends of its edge, two from a notch
        of a box, where the slice around it takes one.
        """
        first = (0, 0) if j is None else (self.variable(0), self.variable(1))
        last = (1, 1) if j is None else (self.variable(0), self.variable(1))
        notch, sides = MARGIN * (1 if j is None else 2), []
        for kind, typ, turn in [("dom", dom, 1), ("cod", cod, 0)]:
            stairs, turns = steps(typ, bool(turn)), ([first[0]], [first[1]])
            for k, step in enumerate(stairs):
                for axis, wires in zip((turn, 1 - turn), step):
                    start, is_last = turns[axis][-1], k == len(stairs) - 1
                    stop = last[axis] if is_last else self.variable(axis)
                    turns[axis].append(stop)
                    # Notches are where the first edge of a step starts, and
                    # where its second one stops.
                    self.edge(axis, start, stop, [
                        self.track(kind, j, i) for i in wires],
                        MARGIN if axis != turn or k == 0 else notch,
                        MARGIN if axis == turn or is_last else notch)
                    line = turns[1 - axis][-1]
                    self.edges |= {(kind, j, i): line for i in wires}
            sides.append(turns)
        if j is not None:
            self.costs[0].append((first[0], last[0], 2))
            self.costs[1].append((first[1], last[1], 2))
            for axis in range(2):
                self.bounds += [Bound(axis, 0, first[axis], MARGIN),
                                Bound(axis, last[axis], 1, MARGIN)]
        return Outline(*sides)

    def track(self, kind: str, j: int | None, i: int) -> int:
        """ The index of the strand at a wire of a box or of the slice. """
        side = int((kind == "dom") != (j is None))
        return next(k for k, strand in enumerate(self.strands)
                    if strand[1 + side] == (j, i))

    # pylint: disable-next=too-many-arguments,too-many-positional-arguments
    def edge(self, axis: int, start: int, stop: int, wires: list[int],
             before: float, after: float) -> None:
        """ Keep the wires across an edge apart, and away from its ends. """
        if not wires:
            self.bounds.append(Bound(axis, start, stop, 2 * MARGIN))
            return
        lines = [self.tracks[k] for k in wires]
        labels = [0 if axis else label_width(self.labels[k]) for k in wires]
        if start == 0 and self.is_mirrored:
            before = max(before, labels[0])
        if stop == 1 and not self.is_mirrored:
            after = max(after, labels[-1])
        self.bounds += [Bound(axis, start, lines[0], before),
                        Bound(axis, lines[-1], stop, after)]
        self.bounds += [
            Bound(axis, low, high, max(DRAWING_DEFAULT["wire_gap"], label))
            for label, (low, high) in
            zip(labels[self.is_mirrored:], pairwise(lines))]

    def connect(self, strand: Strand, track: int) -> tuple:
        """ The two ends of a strand, from left to right or from top to
        bottom, long enough for a horizontal label. """
        x, source, target = strand
        ends = [self.edges["dom" if source[0] is None else "cod", *source],
                self.edges["cod" if target[0] is None else "dom", *target]]
        margins = sum(j is not None for j, _ in (source, target)) or 2
        # A stub is as long as its label, a wire between boxes has a space
        # after it too.
        if x.is_horizontal:
            length = max(margins * MARGIN, label_width(x)
                         + (margins - 1) * DRAWING_DEFAULT["textpad"][0])
            self.bounds.append(Bound(0, ends[0], ends[1], length))
            self.costs[0].append((ends[0], ends[1], 1))
            return (ends[0], track), (ends[1], track)
        self.bounds.append(Bound(1, ends[1], ends[0], margins * MARGIN))
        self.costs[1].append((ends[1], ends[0], 1))
        return (track, ends[0]), (track, ends[1])

    def permute(self, j: int, box: Permutation,
                shape: Outline) -> list[Bend]:
        """
        Lay out the :class:`Bend` of each wire through a permutation, kept
        clear of the notches of the ``shape`` around it, and choose which of
        two wires bends first so that they cross once or not at all.

        >>> from discopy.double.symmetric import Staircase
        >>> X, L = Ty("X"), Ty(Wire("L", is_horizontal=True))
        >>> for start, *_, stop in Layout(Staircase.swap(L, X)).bends:
        ...     print(*start, "->", *stop)
        0.5 0.75 -> 0.5 0.25
        0.25 0.5 -> 0.75 0.5
        """
        def step(typ, up_first, i):
            """ The step of a staircase that a wire crosses. """
            return next(k for k, edges in enumerate(steps(typ, up_first))
                        if i in edges[0] + edges[1])
        cod, bends = box.cod.inside, []
        for i, (source, x) in enumerate(zip(box.perm, cod)):
            axis = int(x.is_horizontal)
            start, stop = (self.tracks[self.track(kind, j, k)]
                           for kind, k in (("dom", source), ("cod", i)))
            low, high, turn = map(self.variable, (axis, axis, 1 - axis))
            self.bounds += [Bound(axis, 0, low, 0), Bound(axis, high, 1, 0)]
            self.bounds += [bound for line in (start, stop) for bound in (
                Bound(axis, low, line, 0), Bound(axis, line, high, 0))]
            self.costs[axis].append((low, high, 4))
            # A notch of the upper staircase is before an output, on the left
            # of a vertical one, and one of the lower staircase after an input.
            above = step(box.dom, True, source) + axis
            below = step(box.cod, False, i) + 1 - axis
            upper, lower = shape.upper[axis], shape.lower[axis]
            if 0 < above < len(upper) - 1:
                self.bounds.append(Bound(axis, *(
                    (stop, upper[above]) if axis else (upper[above], stop)),
                    MARGIN))
            if 0 < below < len(lower) - 1:
                self.bounds.append(Bound(axis, *(
                    (lower[below], start) if axis else (start, lower[below])),
                    MARGIN))
            is_bent = any((k < i) != (other < source) and (
                y.is_horizontal == x.is_horizontal
                or (other < source) == x.is_horizontal)
                for k, (other, y) in enumerate(zip(box.perm, cod)))
            if not is_bent:
                self.bounds += [Bound(axis, start, stop, 0),
                                Bound(axis, stop, start, 0)]
            ends = self.edges["dom", j, source], self.edges["cod", j, i]
            first, last = ends if axis else ends[::-1]
            self.bounds += [Bound(1 - axis, *x, BEND if is_bent else MARGIN)
                            for x in ((first, turn), (turn, last))]
            bends.append(Bend(x.is_horizontal, source, (start, stop), ends,
                              (low, high), turn, is_bent))
        self.choices += filter(None, (
            f.pass_by(g) for f, g in combinations(bends, 2)
            if f.is_bent and g.is_bent))
        return bends

    def separations(self, frame, shapes, ends):
        """
        The choices that keep apart what does not touch, each a list of
        alternatives, each a list of bounds.
        """
        def corners(k):
            """ The corners of a box or a strand facing each direction. """
            if k < len(shapes):
                return shapes[k]
            (start, stop) = ends[k - len(shapes)]
            horizontal = start[1] == stop[1]
            return Outline(([start[0], stop[0]], [stop[1], start[1]]),
                           ([start[0], stop[0]], [stop[1], start[1]]))\
                if horizontal else Outline(
                    ([start[0], start[0]], [stop[1], start[1]]),
                    ([start[0], start[0]], [stop[1], start[1]]))

        def gaps(i, j):
            """ The margins between two, more to the right of a label. """
            gap = MARGIN * max(1, sum(k < len(shapes) for k in (i, j)))
            left = j if self.is_mirrored else i
            wire = None if left < len(shapes)\
                else self.labels[left - len(shapes)]
            return gap if wire is None or wire.is_horizontal\
                else max(gap, label_width(wire)), gap

        def apart(i, j):
            (x, y), ((a, b), ), ((c, d), ) = (
                gaps(i, j), corners(i).ne, corners(j).sw)
            return [[Bound(0, a, c, x)], [Bound(1, b, d, y)]]

        size = len(shapes) + len(ends)
        before, beside = ([nx.descendants(graph, i) for i in range(size)]
                          for graph in relations(self.staircase))
        touching = {(j, len(shapes) + k) for k, strand in enumerate(
            self.strands) for j, _ in strand[1:]}
        for i, j in combinations(range(size), 2):
            if (i, j) in touching:
                continue
            if j in before[i] or i in before[j]:
                (first, last) = (i, j) if j in before[i] else (j, i)
                x, y = gaps(first, last)
                for (a, b), (c, d) in product(
                        corners(first).se, corners(last).nw):
                    yield [[Bound(0, a, c, x)], [Bound(1, d, b, y)]]
            else:  # Two that float in one region go either way.
                yield [bound for first, last in ((i, j), (j, i))
                       if last in beside[first] or first not in beside[last]
                       for bound in apart(first, last)]
        above, below = frame.notches
        for k in range(size):
            source, target = (0, 0) if k < len(shapes)\
                else (j for j, _ in self.strands[k - len(shapes)][1:])
            if source is not None:
                for (a, b), (c, d) in product(above, corners(k).nw):
                    yield [[Bound(0, a, c, MARGIN)], [Bound(1, d, b, MARGIN)]]
            if target is not None:
                for (a, b), (c, d) in product(corners(k).se, below):
                    yield [[Bound(0, a, c, MARGIN)], [Bound(1, d, b, MARGIN)]]
        for shape in [frame, *shapes]:
            for (a, b), (c, d) in product(*shape.notches):
                yield [[Bound(0, a, c, MARGIN)], [Bound(1, d, b, MARGIN)]]

    def label_bounds(self, shape: Outline, box, now) -> list[Bound]:
        """
        What makes room for the label of a box in the largest rectangle that
        is nearest the centre of its diagonal, of those the one that grows the
        least, below the diagonal when there are two.
        """
        values, (width, height) = shape.at(*now), label_size(box)
        (left, bottom), (right, top) = *values.sw, *values.ne
        centre = (left + right) / 2, (bottom + top) / 2

        def distance(corners):
            """ From the centre to the label moved in the rectangle, how much
            the rectangle grows, then the height of the label. """
            (x0, y1), (x1, y0) = corners[1]
            growth = max(0, width - x1 + x0) + max(0, height - y1 + y0)
            point = [min(max(c, a), b) if a <= b else (a + b) / 2
                     for a, b, c in zip(
                         (x0 + width / 2, y0 + height / 2),
                         (x1 - width / 2, y1 - height / 2), centre)]
            return round(hypot(*(
                a - b for a, b in zip(point, centre))), 6), growth, point[::-1]
        ((a, b), (c, d)), _ = min(zip(
            product(shape.nw, shape.se), product(values.nw, values.se)),
            key=distance)
        return [Bound(0, a, c, width), Bound(1, d, b, height)]

    def solve(self, shapes: list[Outline]) -> tuple[list, list]:
        """
        The least layout found that satisfies the bounds and one alternative
        of each choice, with room for the label of each box where the layout
        without labels has its centre.
        """
        def values(bounds):
            found = [shortest(self.sizes[axis], [
                b[1:] for b in bounds if b.axis == axis], self.costs[axis])
                for axis in range(2)]
            return None if None in found else found

        def excess(alternative, now):
            return sum(max(0, b.gap - now[b.axis][b.high] + now[b.axis][b.low])
                       for b in alternative)

        def place(choice, now):
            """ An order on choices that does not depend on that of layers. """
            return [[(b.axis, now[b.axis][b.low], now[b.axis][b.high], b.gap)
                     for b in alternative] for alternative in choice]

        def search(bounds):
            now = values(bounds)
            if now is None:
                return None
            broken = [sorted(choice, key=lambda x: excess(x, now))
                      for choice in self.choices
                      if min(excess(x, now) for x in choice) > 0]
            if not broken:
                return now, bounds
            broken.sort(key=lambda choice: place(choice, now))
            result = search(bounds + [b for best, *_ in broken for b in best])\
                if len(broken) > 1 else None
            return result or next(filter(None, (
                search(bounds + alternative) for alternative in broken[0])),
                None)
        result = search(self.bounds)
        if result is not None:
            labels = [bound for item in zip(shapes, self.drawn)
                      if not isinstance(item[1], Permutation)
                      for bound in self.label_bounds(*item, result[0])]
            result = search(result[1] + labels)\
                or search(self.bounds + labels)
        if result is None:
            raise ValueError(messages.NO_LAYOUT.format(self.staircase))
        return result[0]


def attribute(box: monoidal.Box, name: str):
    """ A drawing attribute of a box, its default when it is not given.

    >>> assert attribute(Staircase.Box("f", Ty(), Ty()), "color") == "white"
    """
    return getattr(box, name) if hasattr(box, name)\
        else BOX_DRAWING_ATTRIBUTES[name](box)


def label_size(box: monoidal.Box) -> tuple[float, float]:
    """ The width and the height that the label of a box takes, with a margin
    around its text that a label of one line has in a box two margins high.

    >>> assert label_size(Staircase.Box("f", Ty(), Ty()))[1] == 2 * MARGIN
    """
    if attribute(box, "draw_as_spider"):
        return 0, 0
    lines = attribute(box, "drawing_name").split("\n")
    width = getattr(box, "min_width", max(map(text_width, lines)))
    return width + 1.5 * MARGIN, MARGIN * (len(lines) + 1)


def label_width(wire: Wire) -> float:
    """ The width that the label of a wire takes, with the space before it.

    >>> assert label_width(Wire("X")) < label_width(Wire("a long label"))
    """
    return text_width(wire_label(wire), DRAWING_DEFAULT["fontsize"])\
        + DRAWING_DEFAULT["textpad"][0]


class Drawing(RichDisplay):
    """
    The drawing of a staircase along one of the two diagonals. Those with the
    boundary of a square are the squares of the double category of drawings,
    which ``>>`` and ``@`` compose.

    Two drawings are equal when they are the same picture. The layout forgets
    the order of the layers, so equality is up to interchange as long as every
    box is linked by wires to the boundary.

    Parameters:
        inside : The wiring of the drawing, whose layout is computed.
        diagonal : The diagonal of its staircases. A drawing along ``NW_SE``
            is laid out as the mirror image of one along ``NE_SW``.

    Example
    -------
    Drawing is a double functor and the interchange law holds on the nose.

    >>> from discopy.double.monoidal import Box, Diagram, Ty, Wire
    >>> X, L = Ty("X"), Ty(Wire("L", is_horizontal=True))
    >>> f, g, h, k = (Box(name, X, X, L, L) for name in "fghk")
    >>> F = Diagram.to_drawing
    >>> assert F(f @ g) == F(f) @ F(g) and F(f >> h) == F(f) >> F(h)
    >>> rows, columns = (f @ g) >> (h @ k), (f >> h) @ (g >> k)
    >>> assert rows != columns and F(rows) == F(columns)
    """
    def __init__(self, inside: Staircase, diagonal: Diagonal | str = "NE-SW"):
        self.inside, self.diagonal = inside, Diagonal(diagonal)
        self.is_mirrored = self.diagonal is Diagonal.NW_SE

    dom = property(lambda self: self.sides()[0])
    right = property(lambda self: self.sides()[1])
    cod = property(lambda self: self.sides()[2])
    left = property(lambda self: self.sides()[3])
    width = property(lambda self: self.layout.slice.ne[0][0])
    height = property(lambda self: self.layout.slice.ne[0][1])

    @cached_property
    def layout(self) -> Layout:
        """ The layout of the drawing, before it is mirrored. """
        return Layout(self.inside, self.is_mirrored)

    @property
    def square(self) -> Diagram:
        """ The square that the drawing is the drawing of.

        Raises:
            AxiomError : When its boundary is not that of a square.
        """
        return Diagram(self.inside, self.diagonal)

    def sides(self) -> tuple[Ty, Ty, Ty, Ty]:
        """ The four sides clockwise from north, see
        :meth:`~discopy.double.monoidal.Diagram.sides`. """
        return self.square.sides()

    @classmethod
    def id(cls, dom: Ty | None = None,
           diagonal: Diagonal | str = "NE-SW") -> Drawing:
        """
        The drawing of wires that all go in one direction.

        >>> from discopy.double.monoidal import Ty
        >>> assert Drawing.id(Ty("X")).width == .5
        """
        return Diagram.id(dom, diagonal).to_drawing()

    @unbiased
    def then(self, other: Drawing) -> Drawing:
        """ Glue the bottom of a square to the top of another. """
        return (self.square >> other.square).to_drawing()

    @unbiased
    def tensor(self, other: Drawing) -> Drawing:
        """ Glue the right of a square to the left of another. """
        return (self.square @ other.square).to_drawing()

    __rshift__ = lambda self, other: self.then(other)  # noqa: E731
    __matmul__ = lambda self, other: self.tensor(other)  # noqa: E731

    @property
    def picture(self) -> tuple:
        """ The outline of the slice, then that of each box, the two ends of
        each wire and the bends of the permutations, in the order of their
        coordinates. """
        layout = self.layout
        boxes = [(shape.points, box.name) for shape, box in zip(
            layout.boxes, layout.drawn)]
        wires = [(line, repr(strand.wire)) for line, strand in zip(
            layout.lines, layout.strands)]
        return layout.slice.points, sorted(boxes), sorted(wires), sorted(
            layout.bends)

    def __eq__(self, other):
        return isinstance(other, Drawing)\
            and (self.inside.dom, self.inside.cod, self.diagonal) == (
                other.inside.dom, other.inside.cod, other.diagonal)\
            and self.picture == other.picture

    def __hash__(self):
        return hash((self.inside.dom, self.inside.cod, self.diagonal))

    def to_drawing(self) -> Drawing:
        """ A drawing is its own drawing. """
        return self

    def draw(self, **params):
        """
        Draw the picture, see :func:`~discopy.drawing.backend.draw` for the
        ``params``, all but ``legend`` and ``left_to_right``.

        The boundary of a slice that is not a rectangle is dashed.

        >>> from discopy.double.monoidal import Diagram, Ty
        >>> Diagram.id(Ty("X")).draw(legend=True)
        Traceback (most recent call last):
        ...
        NotImplementedError: A double drawing takes no legend yet.
        """
        for name in ("legend", "left_to_right"):
            if params.get(name):
                raise NotImplementedError(
                    messages.NOT_ON_DOUBLE_DRAWINGS.format(name))
        return backend.draw(self, **params)  # ty: ignore

    def regions(self) -> list[tuple[Point, Point, Colour | None]]:
        """
        The coloured regions, cut in rectangles given by their bottom left and
        top right corners.

        >>> from discopy.double.monoidal import Colour, Diagram, Ty, Wire
        >>> X = Ty(Wire("X", Colour("red"), Colour("blue")))
        >>> for low, high, colour in Diagram.id(X).to_drawing().regions():
        ...     print(tuple(low), tuple(high), colour)
        (0.0, 0.0) (0.25, 0.5) red
        (0.25, 0.0) (0.5, 0.5) blue
        """
        layout = self.layout
        xs, ys = (sorted({p[axis] for points in [
            layout.slice.points, *layout.lines,
            *(box.points for box in layout.boxes)] for p in points})
            for axis in range(2))
        cells = nx.Graph()
        for (i, x), (j, y) in product(
                enumerate(pairwise(xs)), enumerate(pairwise(ys))):
            centre = Point(sum(x) / 2, sum(y) / 2)
            if layout.slice.contains(centre) and not any(
                    shape.contains(centre)
                    for shape, box in zip(layout.boxes, layout.drawn)
                    if not isinstance(box, Permutation)):
                cells.add_node((i, j))
        colours = {(0, 0): layout.staircase.dom.dom}
        walls = set()
        for (wire, *_), (a, b) in zip(layout.strands, layout.lines):
            along = range(xs.index(a.x), xs.index(b.x)) if wire.is_horizontal\
                else range(ys.index(b.y), ys.index(a.y))
            k = ys.index(a.y) if wire.is_horizontal else xs.index(a.x)
            for i in along:
                low, high = ((i, k - 1), (i, k)) if wire.is_horizontal\
                    else ((k - 1, i), (k, i))
                walls.add((low, high))
                colours |= {low: wire.dom, high: wire.cod}
        cells.add_edges_from(
            (cell, other) for cell in cells for other in [
                (cell[0] + 1, cell[1]), (cell[0], cell[1] + 1)]
            if other in cells and (cell, other) not in walls)
        result = []
        for region in nx.connected_components(cells):
            colour = next((colours[c] for c in sorted(region)
                           if c in colours), None)
            for i, j in sorted(region):
                if (i - 1, j) in region:
                    continue
                stop = next(k for k in range(i, len(xs))
                            if (k, j) not in region)
                result.append((
                    Point(xs[i], ys[j]), Point(xs[stop], ys[j + 1]), colour))
        return result

    def draw_on(self, canvas: Backend, **params):
        """ Draw the regions, the wires, the boxes and the labels. """
        layout = self.layout

        def place(point):
            return Point(self.width - point[0], point[1])\
                if self.is_mirrored else Point(*point)
        for low, high, colour in self.regions():
            if colour is not None:
                left, right = ([place((x, high.y + t * (low.y - high.y)))
                                for t in (0, 1 / 3, 2 / 3, 1)]
                               for x in sorted((low.x, high.x),
                                               reverse=self.is_mirrored))
                canvas.draw_region_cell(left, right, colour.name)
        outline = [place(p) for p in layout.slice.points]
        if len(outline) > 4:
            for start, stop in zip(outline, outline[1:] + outline[:1]):
                for a, b in dashes(start, stop):
                    canvas.draw_wire(a, b, linewidth=.5)
        nodes = {}
        for start, *points, stop in layout.bends:
            if start.x == stop.x or start.y == stop.y:
                canvas.draw_wire(place(start), place(stop))
                continue
            canvas.draw_wire(place(start), place(points[0]))
            canvas.draw_bezier(list(map(place, points)))
            canvas.draw_wire(place(points[-1]), place(stop))
        for j, (shape, box) in enumerate(zip(layout.boxes, layout.drawn)):
            if isinstance(box, Permutation):
                continue
            centre = place(shape.label(*label_size(box)))
            is_spider, colour = attribute(box, "draw_as_spider"), attribute(
                box, "color")
            if is_spider:
                nodes[j] = centre
                canvas.draw_node(
                    *centre, nodesize=params.get("nodesize", 1), color=colour,
                    shape=attribute(box, "shape"))
            else:
                canvas.draw_polygon(
                    *map(place, shape.points), facecolor=colour)
            if params.get("draw_box_labels", True):
                canvas.draw_text(
                    attribute(box, "drawing_name"), *centre, ha="center",
                    va="center", fontsize=params.get("fontsize"),
                    color="black" if is_spider
                    else canvas.readable_foreground(colour))
        for wire, (_, *ends), line in zip(
                layout.labels, layout.strands, layout.lines):
            line = tuple(map(place, line))
            self.draw_strand(canvas, wire, *line, **params)
            for (j, _), port in zip(ends, line):
                if j in nodes:
                    canvas.draw_wire(
                        nodes[j], port, bend_out=not wire.is_horizontal)

    @staticmethod
    def draw_strand(canvas: Backend, wire: Wire, start: Point,
                    stop: Point, **params):
        """ Draw a wire, its label above it or on its right, at the end it
        starts from. """
        neutral = wire.dom is None and wire.cod is None
        canvas.draw_wire(start, stop, adaptive=neutral)
        if not params.get("wire_labels", True):
            return
        x, y = params.get("textpad", DRAWING_DEFAULT["textpad"])
        canvas.draw_text(
            wire_label(wire), min(start.x, stop.x) + x,
            start.y + (y if wire.is_horizontal else -y),
            verticalalignment="bottom" if wire.is_horizontal else "top",
            fontsize=params.get("fontsize_types", params.get("fontsize")),
            color=canvas.readable_foreground(
                "white" if wire.cod is None else wire.cod.name),
            adaptive=wire.cod is None)


def dashes(start: Point, stop: Point, length: float = .0625) -> list[tuple]:
    """ A segment cut into dashes, one at each end.

    >>> for a, b in dashes(Point(0, 0), Point(3, 0), length=1):
    ...     print(a.x, b.x)
    0.0 1.0
    2.0 3.0
    """
    size = abs(stop.x - start.x) + abs(stop.y - start.y)
    count = max(1, round((size / length - 1) / 2) * 2 + 1)
    points = [Point(start.x + i / count * (stop.x - start.x),
                    start.y + i / count * (stop.y - start.y))
              for i in range(count + 1)]
    return list(pairwise(points))[::2]
