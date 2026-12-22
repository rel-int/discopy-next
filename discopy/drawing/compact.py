"""
The drawings that animate the rewrite steps of :mod:`~discopy.compact`.

Summary
-------

.. autosummary::
    :template: function.rst
    :nosignatures:
    :toctree:

    twisting
"""

from __future__ import annotations

from typing import TYPE_CHECKING

from discopy.drawing.planegraph import Drawing, between
from discopy.rewrite import Substitution
from discopy.utils import Node, Point

if TYPE_CHECKING:
    from discopy.compact import Twisting


def twisting(step: Twisting, t: float) -> Drawing:
    """
    The frame ``t`` of the way through a
    :class:`~discopy.compact.Twisting`, in which the curl of a wire
    untwists: the cup or the cap turns over, its legs trading places, so
    that the curl narrows to nothing and opens the other way round, as a
    ribbon turned over would, while the crossing row of the swap closes up.
    Every node of the twisted drawing moves in a straight line to where it
    lies in the plain one: each port of the cup or the cap to its other
    port, each port of the swap to the node it is wired to. A twist of
    types of more than one wire plays as a substitution, see
    :meth:`~discopy.rewrite.Substitution.frame`.

    Parameters:
        step : The step to draw.
        t : The fraction of the way, from ``0`` to ``1``.

    Example
    -------
    >>> from discopy.compact import Twisting, Ty
    >>> X = Ty("X")
    >>> step = Twisting(X, X.r)
    >>> assert twisting(step, 0) == step.dom.to_drawing()
    >>> middle, (a, b) = twisting(step, .5), (
    ...     node for node in step.cod.to_drawing().nodes
    ...     if node.kind == "box_dom" and node.j == 1)
    >>> print(middle.positions[a].x == middle.positions[b].x)
    True
    """
    if len(step.x) != 1 or len(step.y) != 1:
        return Substitution(step.dom, step.cod).frame(t)
    twisted, plain = (step.dom, step.cod) if step.is_dagger else (
        step.cod, step.dom)
    start, end = twisted.to_drawing(), plain.to_drawing()
    s = t if step.is_dagger else 1 - t
    if s == 1:
        return end
    bend = 0 if step.cap else 1
    target = {node: end.positions[end.box_nodes[0]]
              if node.kind == "box" else end.positions[Node(
                  node.kind, **dict(node.data, j=0, i=1 - node.i))]
              for node in start.nodes if node.data.get("j") == bend}
    target.update({node: end.positions[node] for node in start.nodes
                   if node.data.get("j") is None})
    for a, b in start.edges:
        for port, other in ((a, b), (b, a)):
            if port.data.get("j") == 1 - bend\
                    and other.data.get("j") != 1 - bend:
                target[port] = target[other]
    swap = start.box_nodes[1 - bend]
    ports = [p for node, p in target.items()
             if node.data.get("j") == 1 - bend]
    target[swap] = Point(sum(p.x for p in ports) / len(ports),
                         sum(p.y for p in ports) / len(ports))
    result = start.relabel_nodes(positions={
        node: between(p, target[node], s)
        for node, p in start.positions.items()})
    result.width, result.height = (
        a + s * (b - a) for a, b in ((start.width, end.width),
                                     (start.height, end.height)))
    return result
