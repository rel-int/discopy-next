# -*- coding: utf-8 -*-

"""
The free merge-noise feedback category, i.e. :mod:`~discopy.mergenoise`
diagrams with feedback,
whose wires carry a time step, the dual of
:mod:`~discopy.feedback.copydiscard`.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ty
    Nat
    Layer
    Diagram
    Box
    Function
    Permutation
    Swap
    Merge
    Noise
    Feedback
    Feedforward
    Trace
    Wait
    Sum
    Functor

Example
-------
>>> X = Ty("X")
>>> assert Merge(X).delay() == Merge(X.d)
>>> assert Swap(X, X).trace().dom == X
"""

from __future__ import annotations

from discopy import cmap, mergenoise, hypergraph, monoidal
from discopy.cat import category, kappa_calculus
from discopy.mergenoise import (  # noqa: F401  pylint: disable=unused-import
    Equation)
from discopy.feedback import symmetric
# pylint: disable-next=unused-import
from discopy.feedback.monoidal import (  # noqa: F401
    Wire, Tuple, wait)
from discopy.utils import export


class Layer(mergenoise.Layer, symmetric.Layer):
    """ A comarkov feedback layer is a comarkov layer that delays. """


@category
class Diagram(mergenoise.Diagram, symmetric.Diagram):
    """
    A comarkov feedback diagram is a merge-noise diagram and a symmetric
    feedback diagram.

    Parameters:
        inside(Layer) : The layers inside the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.
    """
    Layer = Layer


Layer.plumbing = (monoidal.Ty, Diagram.Function)


Diagram.Function.register(Diagram.Permutation)


CMap = cmap.CMap[Diagram]
Hypergraph = hypergraph.Hypergraph[Diagram]
Id = Diagram.id

TermBase = kappa_calculus(Diagram)
Term = TermBase.Variable | TermBase.Constant | TermBase.Application\
    | TermBase.Kappa | TermBase.Let | TermBase._TraceTerm


Bubble = Diagram.Box.from_args

export(__name__)
