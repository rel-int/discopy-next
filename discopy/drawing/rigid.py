"""
The drawings that animate the rewrite steps of :mod:`~discopy.rigid`.

Summary
-------

.. autosummary::
    :template: function.rst
    :nosignatures:
    :toctree:

    snaking
    bend_sliding
    bend_sliding_times
"""

from __future__ import annotations

import copy
from functools import lru_cache

from typing import TYPE_CHECKING

from networkx import node_connected_component

from discopy.utils import Node, Point
from discopy.drawing import string
from discopy.drawing.string import between

from discopy import rewrite

if TYPE_CHECKING:
    from discopy.rigid import BendSliding, Snaking


def snaking(step: Snaking, t: float) -> string.Diagram:
    """
    The frame ``t`` of the way through a :class:`~discopy.rigid.Snaking`:
    the wire bends into a snake. In the dagger, each node moves in a
    straight line to the bottom of its wire, and the height to zero, that
    of a wire composed with other drawings, see
    :meth:`~discopy.drawing.string.Diagram.then`, so that the drawing around
    the snake closes up without a jump at ``t = 1``, where it is the drawing of
    the wire. The caps stay above the cups throughout. The cups and caps
    are ``placed``, so that :meth:`~discopy.drawing.string.Diagram.then` moves
    none of their ports and the two ends of the wire meet in any context,
    see :meth:`~discopy.drawing.string.Diagram.strand_end`.

    Parameters:
        step : The step to draw.
        t : The fraction of the way, from ``0`` to ``1``.

    Example
    -------
    >>> from discopy.rigid import Id, Ty, Snaking
    >>> X = Ty("X")
    >>> step = Snaking(X)
    >>> assert snaking(step, 0) == Id(X).to_drawing()
    >>> assert snaking(step, 1) == step.cod.to_drawing()
    >>> middle = snaking(step, .5)
    >>> sorted(p.x for node, p in middle.positions.items()
    ...        if node.kind in ("dom", "cod"))
    [0.375, 1.375]
    >>> middle.height
    1.0
    """
    if not step.is_dagger:
        return snaking(step.dagger(), 1 - t)
    snake, wire = step.dom.to_drawing(), step.cod.to_drawing()
    if t == 1:
        return wire
    strands = snake.graph.to_undirected()
    target = {}
    for node in snake.nodes:
        if node.kind == "dom":
            x = wire.positions[node].x
            for other in node_connected_component(strands, node):
                target[other] = Point(x, 0)
    result = snake.relabel_nodes(positions={
        node: between(p, target[node], t)
        for node, p in snake.positions.items()}).resized(snake, wire, t)
    result.height = (1 - t) * snake.height
    placed = {node: Node("box", j=node.j, box=copy.copy(node.box))
              for node in result.box_nodes}
    for node in placed.values():
        node.box.placed = True
    result = result.relabel_nodes(placed)
    result.boxes = tuple(node.box for node in result.box_nodes)
    return result


def bend_sliding(step: BendSliding, t: float) -> string.Diagram:
    """
    The frame ``t`` of the way through a :class:`~discopy.rigid.CupSliding`
    or a :class:`~discopy.rigid.CapSliding`: the snake and interchangers of
    its forward slide, see :attr:`~discopy.rigid.BendSliding.motion`, each
    for as long as it travels, see
    :meth:`~discopy.rewrite.Rewrite.lengths`, so that the slide plays at
    one speed. With more than one box in a layer the interchangers do not
    apply, so it shows the two sides as an ordinary equation does.

    Parameters:
        step : The step to draw.
        t : The fraction of the way, from ``0`` to ``1``.

    Example
    -------
    >>> from discopy.rigid import Box, CupSliding, Ty
    >>> step = CupSliding(Box("f", Ty("X"), Ty("Y")))
    >>> assert bend_sliding(step, 0) == step.dom.to_drawing()
    >>> assert bend_sliding(step, 1) == step.cod.to_drawing()
    """
    if step.dom == step.cod or any(
            len(layer.boxes) != 1 for layer in step.f.inside):
        return rewrite.Equation.frame(step, t)
    ends = bend_sliding_times(step)
    time = 1 - t if step.is_dagger else t
    i = next(i for i, end in enumerate(ends)
             if time <= end or i == len(ends) - 1)
    start, end = ends[i - 1] if i else 0, ends[i]
    return step.motion[i]((time - start) / (end - start) if end > start
                          else 1)


@lru_cache(maxsize=128)
def bend_sliding_times(step: BendSliding) -> tuple[float, ...]:
    """
    The times at which each move of a slide ends, see
    :func:`bend_sliding`, from ``0`` to ``1``, each lasting as long as it
    travels, see :meth:`~discopy.rewrite.Rewrite.lengths`, cached, since
    every frame of the slide needs them and measuring them draws the slide.

    Parameters:
        step : The slide.

    Example
    -------
    >>> from discopy.rigid import Box, CupSliding, Ty
    >>> times = bend_sliding_times(CupSliding(Box("f", Ty("X"), Ty("Y"))))
    >>> print(*(round(time, 2) for time in times))
    0.62 0.81 1
    """
    lengths = step.forward(step.cod if step.is_dagger else step.dom).lengths()
    total, ends = sum(lengths), []
    for length in lengths:
        ends.append((ends[-1] if ends else 0) + (
            length / total if total else 1 / len(lengths)))
    return (*ends[:-1], 1)
