# -*- coding: utf-8 -*-

"""
The free comarkov traced category, i.e. comarkov diagrams with traces, the
comarkov feedback diagrams of :mod:`~discopy.feedback.comarkov` whose delay
is the identity, the dual of :mod:`~discopy.traced.copydiscard`.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ty
    Layer
    Diagram
    Box
    Permutation
    Swap
    Merge
    Noise
    Trace
    Sum
    Functor

Example
-------
>>> X = Ty("X")
>>> assert Merge(X).delay() == Merge(X)
>>> assert (Merge(X) >> Box("f", X, X)).trace().dom == X
"""

from __future__ import annotations

from discopy import cmap, feedback, hypergraph
from discopy.cat import category, kappa_calculus
from discopy.mergenoise import (  # noqa: F401  pylint: disable=unused-import
    Equation)
from discopy.traced import symmetric
from discopy.utils import export


class Layer(feedback.comarkov.Layer, symmetric.Layer):
    """
    A comarkov traced layer, its own delay.

    Example
    -------
    >>> layer = Layer(Ty(), Box("f", Ty("x"), Ty("x")), Ty())
    >>> assert layer.delay() == layer
    """


@category
class Diagram(feedback.comarkov.Diagram, symmetric.Diagram):
    """
    A comarkov traced diagram is a comarkov feedback diagram and a symmetric
    traced diagram.

    Parameters:
        inside(Layer) : The layers inside the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.

    Example
    -------
    >>> f = Box("f", Ty("x", "m"), Ty("x", "m"))
    >>> assert f.feedback() == f.trace()
    >>> assert Diagram.wait(Ty("x")) == Diagram.id(Ty("x"))
    """
    Layer = Layer


CMap = cmap.CMap[Diagram]
Hypergraph = hypergraph.Hypergraph[Diagram]
Id = Diagram.id

TermBase = kappa_calculus(Diagram)
Term = TermBase.Variable | TermBase.Constant | TermBase.Application\
    | TermBase.Kappa | TermBase.Let | TermBase.TraceTerm

Bubble = Diagram.Box.from_args

export(__name__)
