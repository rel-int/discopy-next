"""
The drawings that animate the rewrite steps of :mod:`~discopy.symmetric`.

Summary
-------

.. autosummary::
    :template: function.rst
    :nosignatures:
    :toctree:

    swap_sliding
"""

from __future__ import annotations

from typing import TYPE_CHECKING

from discopy.drawing.string import Diagram
from discopy.utils import Node, Point

if TYPE_CHECKING:
    from discopy.symmetric import SwapSliding


def swap_sliding(step: SwapSliding, t: float) -> Diagram:
    """
    The frame ``t`` of the way through a
    :class:`~discopy.symmetric.SwapSliding`: the crossings shrink into the
    box and grow out of its other side, see
    :meth:`~discopy.drawing.string.Diagram.slide`. When the box passes no
    crossing, i.e. the permutation only crosses wires on one side of it,
    the box and those crossings interchange instead, see
    :class:`~discopy.monoidal.Interchanging`, from and to the drawings of
    the two ends.

    Parameters:
        step : The step to draw.
        t : The fraction of the way, from ``0`` to ``1``.

    Example
    -------
    >>> from discopy.symmetric import Box, Permutation, SwapSliding, Ty
    >>> X = Ty("X")
    >>> swap = Permutation(X @ X @ X, [1, 0, 2])
    >>> step = SwapSliding(Box("f", X, X), swap, 2)
    >>> middle = swap_sliding(step, .5)
    >>> print(*sorted(str(node.box) for node in middle.box_nodes))
    Swap(X, X) f
    """
    xs, i, n = list(step.perm.perm), step.i, len(step.box.cod)
    left, right = xs[:i], [x - i - n for x in xs[i + n:]]
    if step.j != i or sorted(left) != list(range(i))\
            or (left == sorted(left)) == (right == sorted(right)):
        return step.dom.to_drawing().slide(step.cod.to_drawing(), t)
    dom, box = step.perm.dom, step.box
    on_the_left = left != sorted(left)
    crossing = box.ar.Permutation(dom[:i], left) if on_the_left\
        else box.ar.Permutation(dom[i + n:], right)
    whiskered = Diagram.id(dom[:i]) @ box.to_drawing()\
        @ Diagram.id(dom[i + n:])
    upper, lower = (step.cod, step.dom) if step.is_dagger else (
        step.dom, step.cod)
    ends = []
    for j, end, real in ((1, box.cod, upper.to_drawing()),
                         (0, box.dom, lower.to_drawing())):
        beside = Diagram.id(end @ dom[i + n:]) if on_the_left\
            else Diagram.id(dom[:i] @ end)
        crossed = crossing.to_drawing() @ beside if on_the_left\
            else beside @ crossing.to_drawing()
        split = whiskered >> crossed if j else crossed >> whiskered
        offset = 0 if on_the_left else i + len(end)
        ports = {node: Node(node.kind, **dict(
            node.data, i=node.i + offset)) for node in split.nodes
            if node.data.get("j") == j and node.kind != "box"}
        points = [real.positions[port] for port in ports.values()]
        centre = Point(sum(p.x for p in points) / len(points),
                       sum(p.y for p in points) / len(points))
        result = split.relabel_nodes(positions={
            node: real.positions[ports.get(node, node)]
            if node.data.get("j") != j or node.kind != "box" else centre
            for node in split.nodes})
        result.width, result.height = real.width, real.height
        ends.append(result)
    ends = ends[::-1] if step.is_dagger else ends
    return ends[0].interpolate(ends[1], t)
