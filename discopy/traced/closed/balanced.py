# -*- coding: utf-8 -*-

"""
The free balanced traced closed category, the balanced closed feedback
diagrams of :mod:`~discopy.feedback.closed.balanced` whose delay is the
identity, the setting of :cite:t:`Hasegawa09`.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ty
    Diagram
    Box
    Eval
    Curry
    Braid
    Twist
    Trace
    Sum
    Functor

Example
-------
>>> X, Y = map(Ty, "XY")
>>> assert Braid(X, X).trace().dom == X
>>> assert Twist(X << Y).delay() == Twist(X << Y)
"""

from __future__ import annotations

from discopy import cmap, feedback, hypergraph, messages
from discopy.abc import DaggerMonoidalCategory
from discopy.cat import category
from discopy.traced import balanced
from discopy.traced.closed import monoidal as planar
# pylint: disable-next=unused-import
from discopy.traced.closed.monoidal import (  # noqa: F401
    Wire, Exp, Equation)
from discopy.utils import export


@category
# pylint: disable-next=inconsistent-mro  # astroid's, not Python's
class Diagram(feedback.closed.balanced.Diagram, planar.Diagram,
              balanced.Diagram):
    """
    A balanced traced closed diagram is a balanced closed feedback diagram
    and a balanced traced diagram.

    Parameters:
        inside(Layer) : The layers of the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.

    Example
    -------
    >>> f = Box("f", Ty("x", "m"), Ty("x", "m"))
    >>> assert f.feedback() == f.trace()
    >>> assert Diagram.wait(Ty("x")) == Diagram.id(Ty("x"))
    """


CMap = cmap.CMap[Diagram]
Hypergraph = hypergraph.Hypergraph[Diagram]
for law in (
        "dagger_involution", "dagger_contravariance", "dagger_monoidality"):
    setattr(Hypergraph, law, getattr(DaggerMonoidalCategory, law).failing(
        messages.CURRY_HAS_NO_DAGGER))

Id = Diagram.id

Bubble = Diagram.Box.from_args

export(__name__)
