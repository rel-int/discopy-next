"""
The drawings that animate the rewrite steps of :mod:`~discopy.traced`.

Summary
-------

.. autosummary::
    :template: function.rst
    :nosignatures:
    :toctree:

    tightening
"""

from __future__ import annotations

from typing import TYPE_CHECKING

from discopy.drawing import string
from discopy.drawing.string import between

if TYPE_CHECKING:
    from discopy.traced.monoidal import Tightening


def tightening(step: Tightening, t: float) -> string.Diagram:
    """
    The frame ``t`` of the way through a
    :class:`~discopy.traced.monoidal.Tightening`: every node moves in a
    straight line from its place in the loose drawing to its place in the
    tight one. Their plane graphs are equal once the boxes of ``g`` and ``h``
    are taken out of the loop, i.e. the caps moved after ``g`` and the cups
    before ``h``.

    Parameters:
        step : The step to draw.
        t : The fraction of the way, from ``0`` to ``1``.

    Example
    -------
    >>> from discopy.traced.monoidal import Box, Tightening, Ty
    >>> m, x = Ty("m"), Ty("x")
    >>> f, g = Box("f", x @ m, x @ m), Box("g", x, x)
    >>> step = Tightening(f, g, g)
    >>> assert tightening(step, 0) == step.dom.to_drawing()
    >>> assert tightening(step, 1) == step.cod.to_drawing()
    """
    if step.is_dagger:
        return tightening(step.dagger(), 1 - t)
    loose, tight = step.dom.to_drawing(), step.cod.to_drawing()
    if t in (0, 1):
        return tight if t else loose
    a, b, c = (len(d.to_drawing().boxes) for d in (step.g, step.f, step.h))
    k = (len(loose.boxes) - a - b - c) // 2
    order = [*range(a, a + k), *range(a), *range(a + k, a + k + b),
             *range(a + 2 * k + b, a + 2 * k + b + c),
             *range(a + k + b, a + 2 * k + b)]
    tight = tight.relabel_nodes({
        node: node.shift_j(j - node.j) for node in tight.nodes
        if "j" in node.data for j in [order.index(node.j)]})
    return loose.relabel_nodes(positions={
        node: between(loose.positions[node], tight.positions[node], t)
        for node in loose.nodes})
