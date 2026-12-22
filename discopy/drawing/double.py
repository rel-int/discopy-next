# -*- coding: utf-8 -*-

"""
The drawing of the squares of :mod:`~discopy.double.monoidal`, boxes with
wires on four sides.

Where the boxes go is given, where the wires go is read from the diagram: a
wire is one straight line between the facing sides of the two boxes it
connects, so that the picture has the wiring of the diagram or is refused.
Finding the layout is part of
`rel-int/discopy-next#1297 <https://github.com/rel-int/discopy-next/issues/1297>`_.

Summary
-------

.. autosummary::
    :template: function.rst
    :nosignatures:
    :toctree:

    strands
    segments
    draw
"""

from __future__ import annotations

from collections.abc import Iterator, Mapping, Sequence
from itertools import combinations

from discopy import messages
from discopy.config import DRAWING_DEFAULT as DEFAULT
from discopy.double.monoidal import Diagonal, Diagram, Wire
from discopy.drawing.backend import Matplotlib, doctest_or_path
from discopy.utils import Point, text_width

#: The left, bottom, right and top of a box.
Rectangle = tuple[float, float, float, float]


def strands(diagram: Diagram) -> Iterator[tuple[Wire, int | None, int | None]]:
    """
    The wires of a diagram, each with the index of the box it comes from,
    above it or on its left, and of the one it goes to, ``None`` for the
    boundary.

    Parameters:
        diagram : The double diagram.

    Example
    -------
    >>> from discopy.double.monoidal import Box, Ty, Wire
    >>> X, L = Ty("X"), Ty(Wire("L", is_horizontal=True))
    >>> f, g = Box("f", X, Ty(), right=L), Box("g", Ty(), X, left=L)
    >>> for diagram in (f @ g, (f @ g).flip()):
    ...     print(*((x.name, i, j) for x, i, j in strands(diagram)))
    ('X', None, 0) ('L', 0, 1) ('X', 1, None)
    ('X', None, 0) ('L', 1, 0) ('X', 1, None)
    """
    def strand(x, source, target):
        turned = x.is_horizontal and diagram.diagonal is Diagonal.NW_SE
        return (x.dagger(), target, source) if turned\
            else (x, source, target)
    scan = [(x, None) for x in diagram.inside.dom.inside]
    for j, (box, offset) in enumerate(zip(
            diagram.inside.boxes, diagram.inside.offsets)):
        end = offset + len(box.dom)
        yield from (strand(x, i, j) for x, i in scan[offset:end])
        scan[offset:end] = [(x, j) for x in box.cod.inside]
    yield from (strand(x, i, None) for x, i in scan)


def segments(diagram: Diagram, boxes: Sequence[Rectangle],
             size: tuple[float, float],
             wires: Mapping[Wire, float] | None = None
             ) -> list[tuple[Point, Point]]:
    """
    The two ends of each of the :func:`strands` of a diagram, in order. Wires
    between the same two boxes are spread evenly over the interval their
    facing sides share, unless ``wires`` says where they go.

    Parameters:
        diagram : The double diagram.
        boxes : The rectangle of each box of ``diagram.inside``, in order.
        size : The width and height of the page.
        wires : The height of a horizontal wire, or the abscissa of a
            vertical one.

    Raises:
        ValueError : When there is not one rectangle for each box, a wire is
            no straight line between its two boxes, or two boxes, two wires
            or a box and a wire overlap.

    Example
    -------
    >>> from discopy.double.monoidal import Box, Ty, Wire
    >>> L = Ty(Wire("L", is_horizontal=True))
    >>> f, g = Box("f", Ty(), Ty(), right=L), Box("g", Ty(), Ty(), left=L)
    >>> (source, target), = segments(
    ...     f @ g, [(0, 0, 1, 2), (3, 1, 4, 4)], size=(4, 4))
    >>> assert source == (1, 1.5) and target == (3, 1.5)
    >>> segments(f @ g, [(0, 0, 1, 1), (3, 2, 4, 4)], size=(4, 4))
    Traceback (most recent call last):
    ...
    ValueError: Expected a straight line between the boxes of the wire L.
    """
    if len(boxes) != len(diagram.inside.boxes):
        raise ValueError(messages.NOT_ONE_RECTANGLE_EACH.format(
            len(diagram.inside.boxes), len(boxes)))
    found, result = list(strands(diagram)), []
    for k, (x, source, target) in enumerate(found):
        low, high = (1, 3) if x.is_horizontal else (0, 2)
        ends = [boxes[j] for j in (source, target) if j is not None]\
            or [(0, 0, *size)]
        start, stop = max(r[low] for r in ends), min(r[high] for r in ends)
        twins = [i for i, (y, *js) in enumerate(found)
                 if js == [source, target]
                 and y.is_horizontal == x.is_horizontal]
        if x.is_horizontal and diagram.diagonal is Diagonal.NW_SE:
            twins.reverse()  # Its staircases step down.
        z = (wires or {}).get(x, start + (stop - start) * (
            twins.index(k) + 1) / (len(twins) + 1))
        a, b = (
            Point(0 if source is None else boxes[source][2], z),
            Point(size[0] if target is None else boxes[target][0], z)
        ) if x.is_horizontal else (
            Point(z, size[1] if source is None else boxes[source][1]),
            Point(z, 0 if target is None else boxes[target][3]))
        if not start < z < stop or a.x > b.x or a.y < b.y:
            raise ValueError(messages.NOT_A_STRAIGHT_WIRE.format(x))
        result.append((a, b))
    shapes = list(boxes) + [(a.x, b.y, b.x, a.y) for a, b in result]
    if len(set(shapes)) < len(shapes) or any(
            r[0] < s[2] and s[0] < r[2] and r[1] < s[3] and s[1] < r[3]
            for r, s in combinations(shapes, 2)):
        raise ValueError(messages.NOT_APART)
    return result


def draw(  # pylint: disable=too-many-locals  # its boxes, wires and page
        diagram: Diagram, boxes: Sequence[Rectangle],
        size: tuple[float, float] = (16, 9),
        wires: Mapping[Wire, float] | None = None, *,
        path: str | None = None, doctest: str | None = None,
        show: bool = True, **params):
    """
    Draw a double diagram on a whole page, vertical wires from its top to its
    bottom and horizontal ones from its left to its right. The regions are
    not coloured. A label of two lines is written across its wire, one of one
    line above it or on its right, and none on a horizontal wire shorter than
    it. A box with ``draw_as_spider`` is a node, level with its inputs, whose
    outputs are not labelled.

    Parameters:
        diagram : The double diagram.
        boxes : The rectangle of each box, see :func:`segments`.
        size : The width and height of the page.
        wires : Where some of the wires go, see :func:`segments`.
        path : Where to save the picture.
        doctest : The baseline to check the picture against.
        show : Whether to show the picture.
        params : ``figsize``, ``linewidth``, ``fontsize``,
            ``fontsize_types`` and ``nodesize``, as for
            :meth:`~discopy.monoidal.Diagram.draw`.

    Example
    -------
    A box that reads and extends a shared store, for each of two sentences.

    >>> from discopy.double.monoidal import Box, Ty, Wire
    >>> store = Ty("store")
    >>> text, term = (
    ...     Ty(Wire(x, is_horizontal=True)) for x in ("text", "term"))
    >>> parse = Box("parse", store, store, text, term, color="red")
    >>> draw(parse >> parse, [(2, 3.5, 4, 5), (2, 1, 4, 2.5)], size=(6, 6),
    ...      doctest="docs/_static/double/parse-twice.svg")

    .. image:: /_static/double/parse-twice.svg
        :align: center
    """
    lines = segments(diagram, boxes, size, wires)
    fontsize = params.get("fontsize", DEFAULT["fontsize"])
    typesize = params.get("fontsize_types", fontsize)
    figsize = params.get("figsize", size)
    backend = Matplotlib(
        figsize=figsize, linewidth=params.get("linewidth", 1))
    drawn, spiders = [f.to_drawing().box for f in diagram.inside.boxes], {}
    for j, (box, (left, bottom, right, top)) in enumerate(zip(drawn, boxes)):
        centre = Point((left + right) / 2, (bottom + top) / 2)
        if not box.draw_as_spider:
            backend.draw_polygon(
                Point(left, bottom), Point(right, bottom),
                Point(right, top), Point(left, top), facecolor=box.color)
            backend.draw_text(
                box.drawing_name, *centre, fontsize=fontsize,
                horizontalalignment="center", verticalalignment="center")
            continue
        ends = [(x, b) for (x, _, target), (_, b) in zip(
            strands(diagram), lines) if target == j]
        xs = [b.x for x, b in ends if not x.is_horizontal] or [centre.x]
        ys = [b.y for x, b in ends if x.is_horizontal] or [centre.y]
        spiders[j] = Point(sum(xs) / len(xs), sum(ys) / len(ys))
    for (x, source, target), (a, b) in zip(strands(diagram), lines):
        backend.draw_wire(a, b, adaptive=False)
        for j, port in ((source, a), (target, b)):
            if j in spiders:
                backend.draw_wire(spiders[j], port, adaptive=False,
                                  bend_out=not x.is_horizontal)
        label, vertical = str(x), not x.is_horizontal
        length = (b.x - a.x) * figsize[0] / size[0]
        if source in spiders or not vertical and length < max(
                text_width(line, typesize) for line in label.split("\n")):
            continue
        above = x.is_horizontal and "\n" not in label
        backend.draw_text(
            label,
            (a.x + b.x + .2 * size[0] / figsize[0] * vertical) / 2,
            (a.y + b.y + .1 * size[1] / figsize[1] * above) / 2,
            fontsize=typesize,
            horizontalalignment="left" if vertical else "center",
            verticalalignment="bottom" if above else "center")
    for j, centre in spiders.items():
        backend.draw_node(*centre, nodesize=params.get("nodesize", 1),
                          color=drawn[j].color)
    path, compare = doctest_or_path(path, doctest)
    return backend.output(
        path=path, compare=compare, show=show, margins=(0, 0),
        xlim=(0, size[0]), ylim=(0, size[1]))
