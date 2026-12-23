"""
The drawings that animate the rewrite steps of :mod:`~discopy.ribbon`.

Summary
-------

.. autosummary::
    :template: function.rst
    :nosignatures:
    :toctree:

    curling
"""

from __future__ import annotations

from typing import TYPE_CHECKING

from discopy.drawing import string
from discopy.drawing.balanced import scaled
from discopy.drawing.string import between, ease

if TYPE_CHECKING:
    from discopy.ribbon import CupYanking


def curling(step: CupYanking, t: float) -> string.Diagram:
    """
    The frame ``t`` of the way through a
    :class:`~discopy.ribbon.CupYanking` or
    :class:`~discopy.ribbon.CapYanking`: in the first half the braid and the
    cup or cap close in on a point, the middle of the loop, where the wires
    meet as a V, and in the second half the cup or the cap opens from it to
    its place, each half eased, see :func:`~discopy.drawing.string.ease`, so
    that nothing stops short. Over the whole step the twist grows on its wire
    from the end of the braid and the drawing goes from the size of the curl
    to that of the twist.

    Parameters:
        step : The step to draw.
        t : The fraction of the way, from ``0`` to ``1``.

    Example
    -------
    >>> from discopy.ribbon import CupYanking, Ty
    >>> step = CupYanking(Ty("X"))
    >>> assert curling(step, 0) == step.dom.to_drawing()
    >>> assert curling(step, 1) == step.cod.to_drawing()
    """
    if step.is_dagger:
        return curling(step.dagger(), 1 - t)
    curl, flat = step.dom.to_drawing(), step.cod.to_drawing()
    if t in (0, 1):
        return flat if t else curl
    twist = step.category.twist(step.x)[::-1]
    if step.inverse:
        twist = twist[::-1]
    wire = (step.x.r @ twist) if step.cap else (twist @ step.x.r)
    grown = scaled(wire.to_drawing(), t)
    middle = t < .5
    part = (step.dom if middle else step.cod.boxes[
        0 if step.cap else -1]).to_drawing()
    composite = part.then(grown) if step.cap else grown.then(part)
    curl_at, flat_at = ({
        (node.kind, node.data.get("i"), node.data.get("j")): point
        for node, point in drawing.positions.items()}
        for drawing in (curl, flat))
    # The middle of the loop, where the curl closes and the flat opens.
    mid = between(curl_at["box", None, 0], curl_at["box", None, 1], .5)
    # The end of the braid on the wire of the twist, where it grows.
    seed = curl_at["box_cod", 1, 1] if step.cap\
        else curl_at["box_dom", 0, 0]
    twisted = len(part.boxes) if step.cap else 0

    def ends(node):
        i, j = node.data.get("i"), node.data.get("j")
        if node.kind in ("dom", "cod"):
            return curl_at[node.kind, i, j], flat_at[node.kind, i, j], t
        if j == twisted:
            return seed, flat_at[node.kind, i, int(step.cap)], t
        if middle:
            return curl_at[node.kind, i, j - (not step.cap)], mid, \
                ease(2 * t)
        return mid, flat_at[node.kind, i, j], ease(2 * t - 1)
    result = composite.relabel_nodes(positions={
        node: between(*ends(node)) for node in composite.nodes})
    return result.resized(curl, flat, t)
