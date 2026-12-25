"""
The drawings that animate the rewrite steps of :mod:`~discopy.balanced`.

Summary
-------

.. autosummary::
    :template: function.rst
    :nosignatures:
    :toctree:

    scaled
    restyled
    grow
    box_twisting
    on_rails
"""

from __future__ import annotations

from copy import copy
from typing import TYPE_CHECKING

from discopy import config
from discopy.utils import Node, Point
from discopy.drawing import string
from discopy.drawing.string import between

if TYPE_CHECKING:
    from discopy.balanced import TwistSliding


def scaled(drawing: string.Diagram, scale: float) -> string.Diagram:
    """
    The drawing with each of its boxes and their labels drawn ``scale``
    times their size about their centre, see the ``scale`` of
    :data:`~discopy.config.BOX_DRAWING_ATTRIBUTES`.

    Parameters:
        drawing : The drawing whose boxes to scale.
        scale : The size of each box, from ``0`` for nothing to ``1``.

    Example
    -------
    >>> from discopy.balanced import Twist, Ty
    >>> drawing = scaled(Twist(Ty("X")).to_drawing(), .5)
    >>> drawing.boxes[0].scale
    0.5
    >>> drawing.add_box_corners()
    >>> drawing.rectangle(0)
    (Point(x=0.375, y=0.375), Point(x=0.625, y=0.625))
    """
    return restyled(drawing, {
        j: {"scale": scale} for j in range(len(drawing.boxes))})


def restyled(
        drawing: string.Diagram, styles: dict[int, dict]) -> string.Diagram:
    """
    The drawing with box ``j`` drawn with the attributes ``styles[j]``, see
    :data:`~discopy.config.BOX_DRAWING_ATTRIBUTES`.

    Parameters:
        drawing : The drawing to restyle.
        styles : The attributes of each box, by its index.

    Example
    -------
    >>> from discopy.balanced import Twist, Ty
    >>> drawing = restyled(Twist(Ty("X")).to_drawing(), {0: {"turn": 1}})
    >>> drawing.boxes[0].turn
    1
    """
    boxes = list(drawing.boxes)
    for j, attributes in styles.items():
        boxes[j] = copy(boxes[j])
        for key, value in attributes.items():
            setattr(boxes[j], key, value)
    result = drawing.relabel_nodes({
        node: Node(node.kind, **dict(node.data, box=boxes[node.j]))
        for node in drawing.nodes if node.kind == "box"})
    result.boxes = tuple(boxes)
    return result


def grow(dom: string.Diagram, cod: string.Diagram, t: float
         ) -> string.Diagram:
    """
    The drawing a fraction ``t`` of the way from ``dom`` to ``cod``, two
    drawings of one wire: ``dom`` shrinks to a point as ``cod`` grows from
    one, i.e. the drawing of ``dom`` then ``cod`` with each node of ``cod``
    moving in a straight line from the end of the last wire of ``dom`` to
    its place in ``cod``, and each node of ``dom`` from its place to the
    centre of the first box of ``cod``, under the box, or its bottom when it
    has none. The
    boxes of ``cod`` and their labels grow with it, see :func:`scaled`, and
    those of ``dom`` shrink, so that its ports stay on the edge of each box,
    and the drawing is that of ``dom`` at ``t = 0`` and of ``cod`` at
    ``t = 1``. A loop pulled straight is a ``cod`` with no box.

    Parameters:
        dom : The drawing at ``t = 0``.
        cod : The drawing at ``t = 1``.
        t : The fraction of the way, from ``0`` to ``1``.

    Example
    -------
    >>> from discopy.balanced import Id, Twist, Ty
    >>> X = Ty("X")
    >>> wire, twist = Id(X).to_drawing(), Twist(X).to_drawing()
    >>> assert grow(wire, twist, 0) == wire and grow(wire, twist, 1) == twist
    >>> middle = grow(wire, twist, .5)
    >>> middle.boxes[0].scale, middle.height
    (0.5, 1.0)
    """
    if t == 0:
        return dom
    if t == 1:
        return cod
    composite = scaled(dom, 1 - t).then(scaled(cod, t))
    above, = dom.graph.predecessors(dom.cod_nodes[0])
    n, bottom = len(dom.boxes), dom.positions[above]
    sink = cod.centre(0) if cod.boxes else cod.positions[cod.cod_nodes[0]]

    def ends(node):
        if node.kind in ("dom", "cod"):
            return dom.positions[node], cod.positions[node]
        if node.j < n:
            return dom.positions[node], sink
        return bottom, cod.positions[node.shift_j(-n)]
    result = composite.relabel_nodes(positions={
        node: between(a, b, t)
        for node in composite.nodes for a, b in [ends(node)]})
    return result.resized(dom, cod, t)


def box_twisting(step: TwistSliding, t: float) -> string.Diagram:
    """
    The frame ``t`` of the way through a
    :class:`~discopy.balanced.TwistSliding`: the drawing of
    ``twist(f.dom) >> f >> twist(f.cod)`` with the first twist growing out of
    the top of the box as the second shrinks into its bottom.

    Parameters:
        step : The step to draw.
        t : The fraction of the way, from ``0`` to ``1``.

    Example
    -------
    >>> from discopy.balanced import Box, TwistSliding, Ty
    >>> step = TwistSliding(Box("f", Ty("x"), Ty("y")))
    >>> assert box_twisting(step, 0) == step.dom.to_drawing()
    >>> assert box_twisting(step, 1) == step.cod.to_drawing()
    """
    if step.is_dagger:
        return box_twisting(step.dagger(), 1 - t)
    if t == 0:
        return step.dom.to_drawing()
    if t == 1:
        return step.cod.to_drawing()
    twist, f = step.category.twist, step.f
    above, below = twist(f.dom).to_drawing(), twist(f.cod).to_drawing()
    composite = scaled(above, t).then(
        f.to_drawing().relabel_nodes()).then(scaled(below, 1 - t))
    start, end = step.dom.to_drawing(), step.cod.to_drawing()
    n = len(above.boxes)

    def port(drawing, kind, j):
        xs = [p for node, p in drawing.positions.items()
              if node.kind == kind and node.j == j]
        return Point(sum(p.x for p in xs) / len(xs), xs[0].y) if xs\
            else drawing.centre(j)

    def ends(node):
        if node.kind in ("dom", "cod"):
            return start.positions[node], end.positions[node]
        if node.j < n:
            return port(start, "box_dom", 0), end.positions[node]
        if node.j == n:
            return start.positions[node.shift_j(-n)], end.positions[node]
        return start.positions[node.shift_j(-n)], port(end, "box_cod", n)
    result = composite.relabel_nodes(positions={
        node: between(a, b, t)
        for node in composite.nodes for a, b in [ends(node)]})
    return result.resized(start, end, t)


def on_rails(frame: string.Diagram, rails: string.Diagram
             ) -> string.Diagram:
    """
    The dual rail drawing ``rails`` with each pair of rails following the
    path of its port in ``frame``, a drawing with the same boxes on single
    wires, see :class:`~discopy.balanced.DualRailStep`.

    Parameters:
        frame : The drawing on single wires, e.g. a frame of a rewrite step.
        rails : The dual rail drawing of the same boxes.

    Example
    -------
    >>> from discopy.balanced import Box, Ty
    >>> from discopy.monoidal import Interchanging
    >>> X = Ty("X")
    >>> step = Interchanging(Box("f", X, X), Box("g", X, X))
    >>> rails = step.dom.to_braided().to_drawing()
    >>> moved = on_rails(step.frame(.5), rails)
    >>> assert moved.boxes == rails.boxes
    >>> assert moved.positions != rails.positions
    """
    width = config.DRAWING_DEFAULT["ribbon_width"]
    positions = {(n.kind, *n.index): p for n, p in frame.positions.items()}

    def position(node):
        j, i = node.index
        point = positions[node.kind, j, i // 2]
        offset = 0 if i < 0 else width * (i % 2 - .5)
        return Point(point.x * (1 + width) + offset, point.y)

    result = rails.relabel_nodes(positions={
        node: position(node) for node in rails.nodes})
    result.height, result.width = frame.height, frame.width * (1 + width)
    return result
