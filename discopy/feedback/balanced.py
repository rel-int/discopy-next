# -*- coding: utf-8 -*-

"""
The free balanced feedback category, i.e. balanced diagrams with feedback,
whose wires carry a time step, see :mod:`~discopy.feedback`.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ty
    Nat
    Diagram
    Box
    Layer
    BraidWord
    Braid
    Twist
    DualRailBraid
    DualRailTwist
    Feedback
    Feedforward
    Trace
    Wait
    Sum
    Functor

Note
----
Not every balanced category embeds faithfully into a traced one (see the
`nLab`_), but the free balanced category does have the cancellation property
and embeds faithfully into the free balanced traced category.

.. _nLab: https://ncatlab.org/nlab/show/traced+monoidal+category

The trace of a braid is not its twist on the nose, and a braid delays as
its wires do.

>>> X = Ty("X")
>>> assert Braid(X, X).trace() != Twist(X) and Braid(X, X).trace().dom == X
>>> assert Braid(X, X).delay() == Braid(X.d, X.d)
"""

from __future__ import annotations

from discopy import (
    balanced, braided, cmap, feedback, hypergraph, messages, monoidal)
from discopy.abc import BalancedTracedCategory
from discopy.balanced import (  # noqa: F401  pylint: disable=unused-import
    Equation)
from discopy.cat import category, kappa_calculus
# pylint: disable-next=unused-import
from discopy.feedback.monoidal import (  # noqa: F401
    Wire, Tuple, wait)
from discopy.utils import export


class Layer(feedback.monoidal.Layer, braided.Layer):
    """
    A balanced feedback layer is a feedback layer whose plumbing is a
    :class:`BraidWord` when it braids its wires.

    >>> X, Y, Z = map(Ty, "XYZ")
    >>> assert Layer(BraidWord(X @ Y, [1]), Z)\\
    ...     == Layer(BraidWord(X @ Y @ Z, [1]))
    >>> assert Layer.is_plumbing_box(BraidWord(X @ Y, [1]))
    """


@category
class Diagram(balanced.Diagram, feedback.monoidal.Diagram,
              BalancedTracedCategory):
    """
    A balanced feedback diagram is a balanced diagram and a feedback diagram.

    Parameters:
        inside(Layer) : The layers inside the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.
    """
    Layer = Layer
    yanking = BalancedTracedCategory.yanking.failing(messages.FREE_YANKING)
    spherical = BalancedTracedCategory.spherical.failing(
        messages.FREE_SPHERICAL)
    flip_involution = monoidal.Diagram.flip_involution\
        .inapplicable(messages.NO_FLIP_LEVEL)
    flip_identity = monoidal.Diagram.flip_identity\
        .inapplicable(messages.NO_FLIP_LEVEL)
    flip_functoriality = monoidal.Diagram.flip_functoriality\
        .inapplicable(messages.NO_FLIP_LEVEL)
    flip_whiskering = monoidal.Diagram.flip_whiskering\
        .inapplicable(messages.NO_FLIP_LEVEL)
    flip_monoidality = monoidal.Diagram.flip_monoidality\
        .inapplicable(messages.NO_FLIP_LEVEL)
    flip_dagger = monoidal.Diagram.flip_dagger\
        .inapplicable(messages.NO_FLIP_LEVEL)
    flip_braid = braided.Diagram.flip_braid\
        .inapplicable(messages.NO_FLIP_LEVEL)
    flip_twist = balanced.Diagram.flip_twist\
        .inapplicable(messages.NO_FLIP_LEVEL)
    half_twist_unit = balanced.Diagram.half_twist_unit\
        .inapplicable(messages.NO_FLIP_LEVEL)
    half_twist_monoidality = balanced.Diagram.half_twist_monoidality\
        .inapplicable(messages.NO_FLIP_LEVEL)
    half_twist_squared = balanced.Diagram.half_twist_squared\
        .inapplicable(messages.NO_FLIP_LEVEL)
    flip_half_twist = balanced.Diagram.flip_half_twist\
        .inapplicable(messages.NO_FLIP_LEVEL)
    half_twist_sliding = balanced.Diagram.half_twist_sliding\
        .inapplicable(messages.NO_FLIP_LEVEL)


Layer.plumbing = (monoidal.Ty, Diagram.BraidWord)


CMap = cmap.CMap[Diagram]
Hypergraph = hypergraph.Hypergraph[Diagram]
Id = Diagram.id

TermBase = kappa_calculus(Diagram)
Term = TermBase.Variable | TermBase.Constant | TermBase.Application\
    | TermBase.Kappa | TermBase.Let | TermBase._TraceTerm


Bubble = Diagram.Box.from_args

export(__name__)
