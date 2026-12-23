"""
The drawings that animate the rewrites of :mod:`~discopy.rewrite`.

Summary
-------

.. autosummary::
    :template: function.rst
    :nosignatures:
    :toctree:

    laxator
"""

from __future__ import annotations

from collections.abc import Callable

from discopy.drawing import string


def laxator(source: Callable[[], string.Diagram],
            target: Callable[[], string.Diagram], t: float) -> string.Diagram:
    """
    The drawing a fraction ``t`` of the way from ``source()`` to
    ``target()``, two drawings of one diagram, see
    :meth:`~discopy.drawing.string.Diagram.interpolate`: a move of
    :meth:`~discopy.rewrite.Rewrite.moves`, given by the calls that draw
    its ends, e.g. ``partial(layer.frame, 1)``, drawn only when the move is
    played. Two drawings of one diagram that no single move takes from one
    to the other, e.g. a permutation drawn inside a hole and the same
    permutation fused with the wires beside it, draw the same picture: the
    laxator switches from one to the other when they have the same boundary
    and the same boxes, but for those drawn as wires, and raises otherwise,
    so that a frame drawn of the wrong diagram does not play as a jump.

    Parameters:
        source : The call that draws the start.
        target : The call that draws the end.
        t : The fraction of the way, from ``0`` to ``1``.

    Example
    -------
    >>> from discopy.monoidal import Box, Interchanging, Ty
    >>> X = Ty("X")
    >>> step = Interchanging(Box("f", Ty(), X), Box("g", X, Ty()))
    >>> source, target = step.dom.to_drawing, step.cod.to_drawing
    >>> assert laxator(source, target, 1) == step.cod.to_drawing()
    >>> laxator(source, Box("h", X, X).to_drawing, .5)
    Traceback (most recent call last):
    ...
    ValueError: These drawings are not of diagrams one move apart.
    """
    start, end = source(), target()

    def boxes(drawing):
        return [box for box in drawing.boxes if not box.draw_as_wires]
    try:
        return start.interpolate(end, t)
    except ValueError:
        if (start.dom, start.cod, boxes(start)) != (
                end.dom, end.cod, boxes(end)):
            raise
        return end if t > 0 else start
