"""
The drawings that animate the rewrites of :mod:`~discopy.rewrite`.

Summary
-------

.. autosummary::
    :template: function.rst
    :nosignatures:
    :toctree:

    laxator
    substitution_easing
    timing
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from typing import TYPE_CHECKING

from discopy.drawing import string

if TYPE_CHECKING:
    from discopy.rewrite import Layer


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


def substitution_easing(t: float, easing: str
                        ) -> tuple[float, int, float, float]:
    """
    How far a substitution is played a fraction ``t`` of the way through
    it, see :meth:`~discopy.rewrite.Layer.to_manim`: the fraction ``s`` of
    the way the context has moved, the side, ``0`` for the domain and ``1``
    for the codomain, drawn in the hole, its scale and the opacity of the
    outline. The domain shrinks to a point by the first half of the way and
    the codomain grows out of it by the second, each half eased on its own,
    so that the domain comes to rest before the codomain grows. With
    ``easing="steady"``, the context moves at one speed and the outline
    fades over the first and the last quarter, otherwise the context is
    eased between a tenth of the way and nine tenths, and the outline fades
    over the first and the last tenth.

    Parameters:
        t : The fraction of the way, from ``0`` to ``1``.
        easing : ``"steady"``, ``"rewrite"`` or ``"move"``.

    Example
    -------
    >>> import manim  # doctest: +EXTRA
    >>> def show(t, easing):
    ...     s, side, scale, opacity = substitution_easing(t, easing)
    ...     print(f"{s:.2g} {side} {scale:.2g} {opacity:.2g}")
    >>> show(.25, "steady")
    0.25 0 0.5 1
    >>> show(.05, "rewrite")
    0 0 1 0.5
    >>> show(.5, "rewrite")
    0.5 1 0 1
    """
    # pylint: disable-next=import-outside-toplevel  # it needs manim
    from manim import smooth
    if easing == "steady":
        s = u = t
        opacity = smooth(min(1, 4 * t, 4 - 4 * t))
    else:
        u = min(1, max(0, (t - .1) / .8))
        s, opacity = smooth(u), smooth(min(1, 10 * t, 10 - 10 * t))
    side, scale = (0, 1 - smooth(2 * u)) if u < .5\
        else (1, smooth(2 * u - 1))
    return s, side, scale, opacity


def timing(layers: Sequence[Layer | None], lengths: Sequence[float],
           easing: str, run_time: float
           ) -> tuple[list[list[int]], list[float]]:
    """
    The runs of moves of :meth:`~discopy.rewrite.Rewrite.to_manim` eased at
    once, and the time each move plays for. With ``easing="move"`` each
    move is a run of its own, with ``"steady"`` the whole rewrite is one,
    and with ``"rewrite"`` a layer that rests, a substitution or one whose
    steps all rest, see :attr:`~discopy.rewrite.Step.rests`, is a run of
    its own, played for twice ``run_time``, and the moves between are
    eased at once. Each move of a run plays for a share of ``run_time``
    times the number of moves in it, its share of the run's ``lengths``.

    Parameters:
        layers : The layer each move is a frame of, ``None`` for a move of
            no layer.
        lengths : How far each move goes, empty to play every move for
            ``run_time``.
        easing : ``"rewrite"``, ``"steady"`` or ``"move"``.
        run_time : The time a move plays for.

    Example
    -------
    >>> from discopy.compact import Twisting, Ty
    >>> from discopy.rewrite import Layer
    >>> X = Ty("X")
    >>> twist = Layer(Twisting(X, X.r))
    >>> print(timing([None, twist, None, None], [1, 1, 1, 3], "rewrite", 1))
    ([[0], [1], [2, 3]], [1, 2, 0.5, 1.5])
    >>> print(timing([None, twist, None], [], "steady", 1))
    ([[0, 1, 2]], [1, 1, 1])
    """
    rests = [layer is not None and (layer.is_substitution or all(
        step.rests for step in layer.steps)) for layer in layers]
    groups: list[list[int]] = []
    for k, rest in enumerate(rests):
        if not groups or easing == "move" or easing == "rewrite" and (
                rest or rests[k - 1]):
            groups.append([])
        groups[-1].append(k)
    times = [run_time * (2 if rest and easing == "rewrite" else 1)
             for rest in rests]
    for group in groups if lengths else ():
        total = sum(lengths[k] for k in group)
        for k in group if len(group) > 1 and total else ():
            times[k] = run_time * len(group) * lengths[k] / total
    return groups, times
