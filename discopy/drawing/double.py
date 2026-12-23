# -*- coding: utf-8 -*-

"""
The drawings of staircases, in which horizontal wires are drawn horizontally
and vertical ones vertically, see :mod:`~discopy.double.monoidal`. Those of
squares are the squares of a double category.

A :class:`Staircase` fills the slice between two staircases, both from its
bottom left corner to its top right one. Two drawings that share a staircase
are glued along it, after making just enough space in each for the wires on it
to align. Gluing is associative on the nose, and both compositions of a
:class:`Drawing`, that of a square, come from it: they are those of the
2-category of staircases. What a drawing keeps is its :class:`Spacing`, the
least gaps between its wires and edges, and its :class:`Layout` follows from
them:

* every wire is one straight line, a vertical one at a fixed ``x`` and a
  horizontal one at a fixed ``y``;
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

Such a layout always exists, with no choice to make: two layers lie on either
side of the staircase they share, along which abscissas and ordinates both
increase.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Outline
    Spacing
    Layout
    Staircase
    Drawing

.. autosummary::
    :template: function.rst
    :nosignatures:
    :toctree:

    stretch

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

from collections import defaultdict
from copy import copy
from dataclasses import dataclass
from functools import cached_property, reduce
from graphlib import TopologicalSorter
from itertools import chain, groupby, pairwise, product
from math import ceil, hypot
from typing import NamedTuple, Self, TYPE_CHECKING

import networkx as nx

from discopy import messages
from discopy.config import BOX_DRAWING_ATTRIBUTES, DRAWING_DEFAULT, wire_label
from discopy.double import monoidal as double
from discopy.double.monoidal import Diagonal, Diagram, Ty, Wire, glue
from discopy.drawing import backend
from discopy.utils import Point, RichDisplay, text_width, unbiased

if TYPE_CHECKING:
    from discopy import monoidal
    from discopy.double.monoidal import Colour, Layer
    from discopy.drawing.backend import Backend

#: The least distance between a wire and the edge of a box or of a slice.
MARGIN = DRAWING_DEFAULT["box_margin"]


#: The number of parts of a unit, so that sums of gaps are exact.
GRID = 64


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


def runs(typ: Ty) -> list[tuple[bool, list[int]]]:
    """
    The edges of the staircase of a type, one for each run of wires of one
    kind: whether they are horizontal, then their indices. The staircase of the
    empty type is one horizontal edge.

    >>> L, X = Ty(Wire("L", is_horizontal=True)), Ty("X")
    >>> runs(L @ X @ X @ L)
    [(True, [0]), (False, [1, 2]), (True, [3])]
    >>> runs(Ty())
    [(False, [])]
    """
    result = [(kind, [i for i, _ in run]) for kind, run in groupby(
        enumerate(typ.inside), key=lambda x: x[1].is_horizontal)]
    return result or [(False, [])]


class Strand(NamedTuple):
    """
    A wire of a drawing, given by the indices of the coordinate that is the
    same all along it, then of those where it starts and where it stops.

    >>> strand, = Spacing((Ty("X"), )).strands
    >>> assert strand.wire == Wire("X")
    """
    wire: Wire
    track: int
    start: int
    stop: int


class Path(NamedTuple):
    """
    A staircase of a drawing, given by the indices of the strands that cross
    it, then of the coordinates where its edges lie, one for each of the
    :func:`runs` of its type: the abscissa of a vertical edge and the ordinate
    of a horizontal one. Its ends are the least abscissa and ordinate then the
    greatest ones of what it bounds, i.e. of a rectangle around it.

    >>> path = Spacing((Ty("X") @ Ty("Y"), )).lower
    >>> assert len(path.strands) == 2 and len(path.edges) == 1
    """
    strands: list[int]
    edges: list[int]
    ends: list[int]


class Spacing:
    """
    The space that a slice takes: a list of coordinates, abscissas and
    ordinates, with the least gap from one to another.

    The ``coordinates`` are the least ones with these gaps. To :meth:`glue` two
    slices along the staircase they share is to :func:`stretch` both until the
    shared coordinates agree. The gaps of the result are those of either slice,
    so that gluing is associative on the nose. It would not be if a slice
    forgot its gaps, since room made for one neighbour can be room enough for
    the next.

    Gluing always works: along a staircase both coordinates increase, so no two
    slices disagree on the order of what they share.

    Parameters:
        inside : The boxes and types of one layer, along the NE-SW diagonal.
        drawn : The boxes to take the labels from, those inside by default.
        is_mirrored : Whether the labels of vertical wires are on their left.

    Example
    -------
    >>> X, Y = Ty("X"), Ty("Y")
    >>> f, g, h = (double.Staircase.Box(*x) for x in [
    ...     ("f", X @ X, X), ("g", X, Y @ Y), ("h", Y @ Y, X)])
    >>> F, G, H = (Spacing((box, )) for box in (f, g, h))
    >>> left, right = F.glue(G).glue(H), F.glue(G.glue(H))
    >>> assert left.coordinates == right.coordinates
    """
    def __init__(self, inside: tuple, drawn: list | None = None,
                 is_mirrored: bool = False):
        self.is_mirrored = is_mirrored
        self.axes: list[int] = []
        self.gaps: dict[tuple[int, int], int] = {}
        self.strands: list[Strand] = []
        self.boxes: list[Outline] = []
        self.labels: list[tuple[tuple[int, int, int], ...]] = []
        cod, spans = [], []
        dom = [self.new_strand(x) for item in inside for x in (
            item if isinstance(item, Ty) else item.dom).inside]
        for item in inside:
            start = spans[-1][-1] if spans else 0
            stop = start + len(item if isinstance(item, Ty) else item.dom)
            spans.append((item, start, len(cod), stop))
            cod += dom[start:stop] if isinstance(item, Ty)\
                else [self.new_strand(x) for x in item.cod.inside]
        self.upper, self.lower = self.path(dom), self.path(cod)
        for path, is_stop in ((self.upper, False), (self.lower, True)):
            for (_, run), edge in zip(self.runs(path), path.edges):
                for i in run:
                    self.end(path.strands[i], edge, is_stop)
        drawn = [item for item in inside if not isinstance(item, Ty)]\
            if drawn is None else drawn
        labels = iter(drawn)
        for item, i, j, stop in spans:
            if isinstance(item, Ty):
                for k in dom[i:stop]:
                    wire, _, start, stop = self.strands[k]
                    self.gap(*(start, stop) if wire.is_horizontal
                             else (stop, start), 0)
                continue
            self.add_box(item, i, j, next(labels))
        for a, b in pairwise(self.boxes):
            self.gap(a.lower[0][-1], b.upper[0][0], 2 * MARGIN)
            self.gap(a.upper[1][-1], b.lower[1][0], 2 * MARGIN)
        # Going down, a path starts and ends further right and lower.
        for i, (above, below) in enumerate(zip(
                self.upper.ends, self.lower.ends)):
            self.gap(*(below, above) if i % 2 else (above, below), 0)
        self.coordinates = stretch([0] * len(self.axes), self.gaps)

    def runs(self, path: Path) -> list[tuple[bool, list[int]]]:
        """ The :func:`runs` of the type of a path. """
        return runs(Ty(*(self.strands[k].wire for k in path.strands)))

    def new(self, axis: int) -> int:
        """ A new coordinate, 0 for an abscissa and 1 for an ordinate. """
        self.axes.append(axis)
        return len(self.axes) - 1

    def new_strand(self, wire: Wire) -> int:
        """ A new strand, whose ends are not known yet. """
        self.strands.append(
            Strand(wire, self.new(int(wire.is_horizontal)), -1, -1))
        return len(self.strands) - 1

    def end(self, k: int, edge: int, is_stop: bool) -> None:
        """ Set the coordinate where a strand starts, or stops. """
        wire, track, start, stop = self.strands[k]
        self.strands[k] = Strand(wire, track, start, edge) if is_stop\
            else Strand(wire, track, edge, stop)

    def gap(self, low: int, high: int, size: float) -> None:
        """ Keep a coordinate ``size`` below another, in whole parts of the
        :data:`GRID`, so that sums of gaps are exact. """
        size = ceil(size * GRID)
        self.gaps[low, high] = max(size, self.gaps.get((low, high), size))

    def room(self, k: int, after: bool, least: float = MARGIN) -> float:
        """ The gap that a strand needs on one side, where the label of a
        vertical one may be. """
        wire = self.strands[k].wire
        if wire.is_horizontal or after == self.is_mirrored:
            return least
        return max(least, label_width(self.label(k)))

    def label(self, k: int) -> Wire:
        """ The wire that labels a strand, not mirrored. """
        wire = self.strands[k].wire
        return wire.dagger()\
            if self.is_mirrored and not wire.is_horizontal else wire

    def path(self, strands: list[int]) -> Path:
        """ A new path across some strands, each of its wires and edges apart
        from the next one along the same axis. """
        kinds = [self.strands[k].wire.is_horizontal for k in strands]
        path = Path(strands, [], [])
        items: list[list[tuple[int, int | None]]] = [[], []]
        for is_horizontal, run in self.runs(path):
            path.edges.append(self.new(1 - is_horizontal))
            items[1 - is_horizontal].append((path.edges[-1], None))
            items[is_horizontal] += [
                (self.strands[k].track, k) for k in (strands[i] for i in run)]
        first, last = (kinds[0], kinds[-1]) if kinds else (False, False)
        for is_edge, i, axis in [(first, 0, 0), (not first, 0, 1), (
                last, -1, 0), (not last, -1, 1)]:
            path.ends.append(path.edges[i] if is_edge else self.new(axis))
            if not is_edge:
                items[axis].insert(
                    len(items[axis]) if i else 0, (path.ends[-1], None))
        for low, high in chain(*map(pairwise, items)):
            self.gap(low[0], high[0], self.between(low[1], high[1]))
        return path

    def between(self, low: int | None, high: int | None) -> float:
        """ The gap between two strands, or one and the edge of a path. """
        least = MARGIN if None in (low, high) else DRAWING_DEFAULT["wire_gap"]
        return max(least if low is None else self.room(low, True, least),
                   least if high is None else self.room(high, False, least))

    def add_box(self, box, i: int, j: int, drawn) -> None:
        """ Add a box to a layer, from wire ``i`` of the upper path to wire
        ``j`` of the lower one, with room for the label of ``drawn``. """
        west, south, east, north = map(self.new, (0, 1, 0, 1))
        sides = []
        for path, typ, start, is_upper in [
                (self.upper, box.dom, i, True),
                (self.lower, box.cod, j, False)]:
            stairs = steps(typ, is_upper)
            xs, ys = [west], [south]
            for step in stairs[1:]:
                xs.append(self.new(0))
                ys.append(self.new(1))
            xs, ys = xs + [east], ys + [north]
            sides.append((xs, ys))
            for n, step in enumerate(stairs):
                for is_first, wires in zip((True, False), step):
                    turns, across = (ys, xs) if is_first == is_upper\
                        else (xs, ys)
                    self.edge(turns[n], turns[n + 1], [
                        path.strands[start + k] for k in wires])
                    edge = across[n + (not is_first)]
                    for k in wires:
                        self.attach(path.strands[start + k], edge, is_upper)
            self.around(path, start, start + len(typ), is_upper, (
                west, south, east, north))
        self.gap(self.upper.ends[0], west, MARGIN)
        self.gap(self.lower.ends[1], south, MARGIN)
        self.gap(east, self.lower.ends[2], MARGIN)
        self.gap(north, self.upper.ends[3], MARGIN)
        shape = Outline(*sides)
        (xs, ys), (us, vs) = sides
        count, other = len(xs) - 1, len(us) - 1
        for m, n in product(range(1, count), range(1, other)):
            # Both staircases follow the diagonal, one step after another.
            self.gap(*(xs[m], us[n]) if m * other < n * count
                     else (vs[n], ys[m]), 2 * MARGIN)
        m, n = (count - 1) // 2, other // 2
        width, height = label_size(drawn)
        self.boxes.append(shape)
        self.labels.append(tuple(
            (low, high, ceil(size * GRID)) for low, high, size in [
                (xs[m], us[n + 1], width), (vs[n], ys[m + 1], height)]))
        for low, high, size in self.labels[-1]:
            self.gap(low, high, size / GRID)

    def edge(self, start: int, stop: int, strands: list[int]) -> None:
        """ Keep the ends of the edge of a box apart from its strands. """
        if not strands:
            return self.gap(start, stop, 2 * MARGIN)
        self.gap(start, self.strands[strands[0]].track, MARGIN)
        return self.gap(self.strands[strands[-1]].track, stop, MARGIN)

    def attach(self, k: int, edge: int, is_dom: bool) -> None:
        """ End a strand on the edge of a box, a margin away from the path it
        comes through, or the width of its label when it comes in. """
        wire, _, start, stop = self.strands[k]
        if wire.is_horizontal:
            self.gap(*(start, edge) if is_dom else (edge, stop), max(
                MARGIN, label_width(self.label(k)) if is_dom else 0))
        else:
            self.gap(*(edge, start) if is_dom else (stop, edge), MARGIN)
        self.end(k, edge, is_stop=is_dom)

    def around(self, path: Path, start: int, stop: int, is_upper: bool,
               box: tuple[int, int, int, int]) -> None:
        """
        Keep a box inside a path and apart from its strands before ``start``
        and from ``stop`` on.
        """
        west, south, east, north = box
        kinds = [self.strands[k].wire.is_horizontal for k in path.strands]
        for low, high, kind in [(west, east, False), (south, north, True)]:
            for k in [k for k, x in zip(path.strands[:start], kinds)
                      if x == kind][-1:]:
                self.gap(self.strands[k].track, low, self.room(k, True))
            for k in [k for k, x in zip(path.strands[stop:], kinds[stop:])
                      if x == kind][:1]:
                self.gap(high, self.strands[k].track, self.room(k, False))
        edges = [(is_horizontal, edge) for (is_horizontal, run), edge in zip(
            self.runs(path), path.edges) for _ in run or [None]]
        before, after = edges[:start][-1:], edges[stop:][:1]
        empty = start == stop
        for is_last, (is_horizontal, edge) in [
                *((False, x) for x in before), *((True, x) for x in after),
                *((True, x) for x in edges if not path.strands)]:
            # The first edge of a box is on its left when it is the upper one.
            if empty or is_last != (is_horizontal == is_upper):
                if is_upper:
                    self.gap(*(edge, west) if is_horizontal
                             else (north, edge), MARGIN)
                else:
                    self.gap(*(east, edge) if is_horizontal
                             else (edge, south), MARGIN)

    def glue(self, other: Spacing) -> Spacing:
        """
        Glue the lower path of a slice to the upper path of another, with just
        enough space in each for their wires and their edges to align. A slice
        with no boxes takes no space, it is the unit.

        Parameters:
            other : The slice below.
        """
        if not self.boxes or not other.boxes:
            return other if other.boxes else self
        result = copy(self)
        above, below = self.lower, other.upper
        shared = {other.strands[b].track: self.strands[a].track
                  for a, b in zip(above.strands, below.strands)}\
            | dict(zip(below.edges + below.ends, above.edges + above.ends))
        new = [i for i in range(len(other.axes)) if i not in shared]
        shared |= {i: len(self.axes) + n for n, i in enumerate(new)}
        result.axes = self.axes + [other.axes[i] for i in new]
        result.gaps = dict(self.gaps)
        for (low, high), size in other.gaps.items():
            key = shared[low], shared[high]
            result.gaps[key] = max(size, result.gaps.get(key, size))
        strands = dict(zip(below.strands, above.strands))
        result.strands = list(self.strands)
        for k, (wire, *ends) in enumerate(other.strands):
            track, start, stop = (shared[i] for i in ends)
            if k in strands:
                result.strands[strands[k]] = result.strands[
                    strands[k]]._replace(stop=stop)
            else:
                strands[k] = len(result.strands)
                result.strands.append(Strand(wire, track, start, stop))
        result.lower = Path([strands[k] for k in other.lower.strands],
                            [shared[i] for i in other.lower.edges],
                            [shared[i] for i in other.lower.ends])
        result.boxes = self.boxes + [shape.at(shared, shared)
                                     for shape in other.boxes]
        result.labels = self.labels + [tuple(
            (shared[low], shared[high], size) for low, high, size in label)
            for label in other.labels]
        result.coordinates = self.coordinates + [
            other.coordinates[i] for i in new]
        for i, k in shared.items():
            result.coordinates[k] = max(
                result.coordinates[k], other.coordinates[i])
        result.coordinates = stretch(result.coordinates, result.gaps)
        return result

    def frame(self) -> tuple[Spacing, Outline]:
        """
        The slice with square corners at its two ends and room for the labels
        of the wires on its boundary, and the outline of its boundary.
        """
        result = copy(self)
        result.gaps = dict(self.gaps)
        for k, (wire, _, start, stop) in enumerate(self.strands):
            on_edge = [k in path.strands for path in (self.upper, self.lower)]
            if any(on_edge):
                least = MARGIN * sum(on_edge)
                result.gap(*(start, stop, max(least, label_width(
                    self.label(k)))) if wire.is_horizontal
                    else (stop, start, least))
        result.coordinates = stretch(self.coordinates, result.gaps)
        west, _, _, north = self.upper.ends
        _, south, east, _ = self.lower.ends

        def turns(path, low, high, is_horizontal):
            inner = [edge for (kind, _), edge in zip(
                self.runs(path), path.edges) if kind == is_horizontal]
            return [low] + [i for i in inner if i not in (low, high)] + [high]
        return result, Outline(*(
            (turns(path, west, east, True), turns(path, south, north, False))
            for path in (self.upper, self.lower)))


def stretch(coordinates: list[int],
            gaps: dict[tuple[int, int], int]) -> list[int]:
    """
    The least coordinates that are above some given ones and have some gaps.

    >>> stretch([0, 1, 2], {(0, 1): 1, (1, 2): 3})
    [0, 1, 4]
    """
    result, above = list(coordinates), [[] for _ in coordinates]
    for (low, high), size in gaps.items():
        above[low].append((high, size))
    order = TopologicalSorter(dict.fromkeys(range(len(result)), ()))
    for low, high in gaps:
        order.add(high, low)
    for low in order.static_order():
        for high, size in above[low]:
            result[high] = max(result[high], result[low] + size)
    return result


class Layout:
    """
    The coordinates at which a :class:`Spacing` is drawn, those of the slice
    and of each box as an :class:`Outline` and the two ends of each wire. What
    is free to move is centred, then each box shrinks around its wires.

    Parameters:
        spacing : The spacing to draw.

    Example
    -------
    >>> from discopy.double.monoidal import Box, Ty, Wire
    >>> L = Ty(Wire("L", is_horizontal=True))
    >>> layout = Box("f", Ty("X"), Ty("Y"), L, L).to_drawing().layout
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
    def __init__(self, spacing: Spacing):
        framed, outline = spacing.frame()
        least, gaps = framed.coordinates, framed.gaps
        ends = outline.upper[0][-1], outline.upper[1][-1]
        most = [least[ends[axis]] - x for axis, x in zip(framed.axes, stretch(
            [0] * len(least), {(high, low): x
                               for (low, high), x in gaps.items()}))]
        self.values = [(a + b) / 2 for a, b in zip(least, most)]
        self.shrink(framed)
        values = self.values = [x / GRID for x in self.values]
        self.slice = outline.at(values, values)
        self.boxes = [shape.at(values, values) for shape in framed.boxes]
        self.lines = [tuple(
            Point(values[end], values[track]) if wire.is_horizontal
            else Point(values[track], values[end]) for end in ends)
            for wire, track, *ends in framed.strands]

    def shrink(self, spacing: Spacing) -> None:
        """ Bring the edges of each box as close to its wires as the gaps let
        them, then apart again to make room for its label, then the edges of
        the slice close to the boxes. """
        values, labels = self.values, {
            label[:2] for box in spacing.labels for label in box}
        before, after = defaultdict(list), defaultdict(list)
        for (low, high), size in spacing.gaps.items():
            if (low, high) in labels:
                size = min(size, int(2 * MARGIN * GRID))
            after[low].append((high, size))
            before[high].append((low, size))

        def least(i):
            return max(values[k] + size for k, size in before[i])

        def most(i):
            return min(values[k] - size for k, size in after[i])
        for shape, label in zip(spacing.boxes, spacing.labels):
            (xs, ys), (us, vs) = shape.upper, shape.lower
            for i in xs[-2::-1] + vs[-2::-1]:
                values[i] = most(i)
            for i in us[1:] + ys[1:]:
                values[i] = least(i)
            for low, high, size in label:
                missing = size - values[high] + values[low]
                if missing > 0:
                    values[low] = max(least(low), min(
                        values[low] - missing / 2, most(high) - size))
                    values[high] = values[low] + size
        (west, _, _, north), (_, south, east, _) = (
            path.ends for path in (spacing.upper, spacing.lower))
        for path, axis in [(spacing.upper, 0), (spacing.lower, 1)]:
            for i in path.edges:
                if i not in (west, south, east, north):
                    values[i] = most(i) if spacing.axes[i] == axis\
                        else least(i)
        values[west], values[south] = most(west), most(south)
        values[east], values[north] = least(east), least(north)


def attribute(box: monoidal.Box, name: str):
    """ A drawing attribute of a box, its default when it is not given.

    >>> f = double.Staircase.Box("f", Ty(), Ty())
    >>> assert attribute(f, "color") == "white"
    """
    return getattr(box, name) if hasattr(box, name)\
        else BOX_DRAWING_ATTRIBUTES[name](box)


def label_size(box: monoidal.Box) -> tuple[float, float]:
    """ The width and the height that the label of a box takes, with a margin
    around its text that a label of one line has in a box two margins high.

    >>> f = double.Staircase.Box("f", Ty(), Ty())
    >>> assert label_size(f)[1] == 2 * MARGIN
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


class Staircase(RichDisplay):
    """
    The drawing of a :class:`double.monoidal.Staircase
    <discopy.double.monoidal.Staircase>` along one of the two diagonals, which
    composes by :meth:`glue`.

    Drawings have no equality, which would be isotopy: to compare two diagrams
    use their :meth:`~discopy.double.monoidal.Diagram.normal_form`. The two
    sides of the interchange law can be drawn differently.

    Parameters:
        inside : The wiring of the drawing, whose layout is computed.
        diagonal : The diagonal of its staircases. A drawing along ``NW_SE``
            is laid out as the mirror image of one along ``NE_SW``.
        spacing : The space it takes, that of its layers glued together by
            default.

    Example
    -------
    >>> L, X = Ty(Wire("L", is_horizontal=True)), Ty("X")
    >>> L_shape = Staircase(double.Staircase.Box("f", L @ X @ L @ X, X @ L))
    >>> assert len(L_shape.layout.slice.points) == 6
    """
    def __init__(self, inside: double.Staircase,
                 diagonal: Diagonal | str = "NE-SW",
                 spacing: Spacing | None = None):
        self.inside, self.diagonal = inside, Diagonal(diagonal)
        self.is_mirrored = self.diagonal is Diagonal.NW_SE
        if spacing is None:
            spacing = reduce(Spacing.glue, map(self.slice, inside.inside))\
                if inside.inside else self.slice(inside.dom)
        self.spacing = spacing

    width = property(lambda self: self.layout.slice.ne[0][0])
    height = property(lambda self: self.layout.slice.ne[0][1])

    @property
    def boxes(self) -> list[monoidal.Box]:
        """ The boxes of the drawing, in the order of its spacing. """
        return [box for layer in self.inside.inside for box in (
            layer.boxes[::-1] if self.is_mirrored else layer.boxes)]

    @cached_property
    def layout(self) -> Layout:
        """ The layout of the drawing, before it is mirrored. """
        return Layout(self.spacing)

    def slice(self, layer: Layer | Ty) -> Spacing:
        """ The :class:`Spacing` of one layer, or of the identity on a type,
        that of its mirror image when the drawing is along ``NW_SE``.

        >>> f = double.Staircase.Box("f", Ty("X"), Ty("Y"))
        >>> assert Staircase(f).slice(*f.inside).boxes
        """
        if isinstance(layer, Ty):
            return Spacing((layer.dagger() if self.is_mirrored else layer, ),
                           is_mirrored=self.is_mirrored)
        if not self.is_mirrored:
            return Spacing(layer.boxes_or_types)
        return Spacing(layer.flip().boxes_or_types, layer.boxes[::-1], True)

    def glue(self, other: Staircase) -> Staircase:
        """
        Glue the lower staircase of a drawing to the upper one of another, see
        :meth:`Spacing.glue`: the drawing of ``self.inside >> other.inside``.

        Gluing is associative on the nose, i.e. on coordinates.

        >>> X, Y = Ty("X"), Ty("Y")
        >>> f, g, h = (Staircase(double.Staircase.Box(*x)) for x in [
        ...     ("f", X @ X, X), ("g", X, Y @ Y), ("h", Y @ Y, X)])
        >>> assert f.glue(g).glue(h).layout.values\\
        ...     == f.glue(g.glue(h)).layout.values
        """
        return Staircase(self.inside >> other.inside, self.diagonal,
                         self.spacing.glue(other.spacing))

    def whisker(self, left: Ty, right: Ty) -> Staircase:
        """
        The drawing with some wires towards the bottom left and the top right,
        or the top left and the bottom right along the other diagonal, which
        cross each of its layers.

        >>> drawing = Drawing.id(Ty("X")).whisker(Ty("Y"), Ty())
        >>> print(drawing.inside.dom)
        Y @ X
        """
        if left == Ty() == right:
            return self
        return Staircase(
            glue(glue(left, self.inside), right), self.diagonal)

    def to_drawing(self) -> Self:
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
                    box.contains(centre) for box in layout.boxes):
                cells.add_node((i, j))
        colours = {(0, 0): (
            self.inside.dom.cod if self.is_mirrored else self.inside.dom.dom)}
        walls = set()
        for (wire, *_), (a, b) in zip(self.spacing.strands, layout.lines):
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
        for ids, shape, box in zip(
                self.spacing.boxes, layout.boxes, self.boxes):
            centre = place(shape.label(*label_size(box)))
            is_spider, colour = attribute(box, "draw_as_spider"), attribute(
                box, "color")
            if is_spider:
                nodes |= {i: centre for point in ids.points for i in point}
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
        for k, line in enumerate(layout.lines):
            wire, line = self.spacing.label(k), tuple(map(place, line))
            self.draw_strand(canvas, wire, *line, **params)
            for i, port in zip(self.spacing.strands[k][2:], line):
                if i in nodes:
                    canvas.draw_wire(
                        nodes[i], port, bend_out=not wire.is_horizontal)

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


class Drawing(Staircase):
    """
    The drawing of a square, a :class:`Staircase` with four sides. These are
    the squares of the double category of drawings, which ``>>`` and ``@``
    compose by whiskering, then :meth:`~Staircase.glue`.

    Parameters:
        inside : The wiring of the drawing, whose layout is computed.
        diagonal : The diagonal of its staircases.
        spacing : The space it takes, see :class:`Staircase`.

    Raises:
        AxiomError : When the boundary of ``inside`` is not that of a square.

    Example
    -------
    Drawing is a double functor on the nose, i.e. on coordinates.

    >>> from discopy.double.monoidal import Box
    >>> X, L = Ty("X"), Ty(Wire("L", is_horizontal=True))
    >>> f, g, h = (Box(name, X, X, L, L) for name in "fgh")
    >>> F = Diagram.to_drawing
    >>> for left, right in [
    ...         (F(f @ g), F(f) @ F(g)), (F(f >> h), F(f) >> F(h))]:
    ...     assert left.layout.values == right.layout.values
    """
    def __init__(self, inside: double.Staircase,
                 diagonal: Diagonal | str = "NE-SW",
                 spacing: Spacing | None = None):
        super().__init__(inside, diagonal, spacing)
        self.dom, self.right, self.cod, self.left = self.sides()

    @property
    def square(self) -> Diagram:
        """ The square that the drawing is the drawing of. """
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
        self.square.assert_composable(other.square)
        if self.is_mirrored:
            glued = self.whisker(Ty(), other.right.dagger()).glue(
                other.whisker(self.left.dagger(), Ty()))
        else:
            glued = self.whisker(other.left, Ty()).glue(
                other.whisker(Ty(), self.right))
        return Drawing(glued.inside, self.diagonal, glued.spacing)

    @unbiased
    def tensor(self, other: Drawing) -> Drawing:
        """ Glue the right of a square to the left of another. """
        self.square.assert_composable(other.square)
        if self.is_mirrored:
            glued = other.whisker(self.dom, Ty()).glue(
                self.whisker(Ty(), other.cod))
        else:
            glued = self.whisker(Ty(), other.dom).glue(
                other.whisker(self.cod, Ty()))
        return Drawing(glued.inside, self.diagonal, glued.spacing)

    __rshift__ = lambda self, other: self.then(other)  # noqa: E731
    __matmul__ = lambda self, other: self.tensor(other)  # noqa: E731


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
