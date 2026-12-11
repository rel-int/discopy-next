# -*- coding: utf-8 -*-

"""
The free traced closed copy-discard category, the closed copy-discard
feedback diagrams of :mod:`~discopy.feedback.closed.copydiscard` whose delay
is the identity: an exponential and a product are their own delay.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Wire
    Ty
    Exp
    Product
    Unitype
    Diagram
    Box
    Eval
    Curry
    Pack
    Unpack
    Swap
    Copy
    Discard
    Trace
    Sum
    Functor

Example
-------
>>> X, Y = map(Ty, "XY")
>>> assert (X * Y).delay() == X * Y and (X << Y).delay() == X << Y
>>> assert Pack(X * Y).delay() == Pack(X * Y)
"""

from __future__ import annotations

from discopy import cmap, feedback, hypergraph, messages, monoidal
from discopy.abc import DaggerMonoidalCategory
from discopy.cat import category
# pylint: disable-next=unused-import
from discopy.closed.copydiscard import Equation  # noqa: F401
from discopy.traced import copydiscard
from discopy.traced.closed import symmetric
from discopy.utils import export


class Wire(feedback.closed.copydiscard.Wire, symmetric.Wire):
    """ A traced closed copy-discard object, its own delay. """


@category
class Ty(feedback.closed.copydiscard.Ty, copydiscard.Ty, symmetric.Ty):
    """ A traced closed copy-discard type, its own delay. """
    Atom = Wire


class Exp(Wire, feedback.closed.copydiscard.Exp, symmetric.Exp):
    """ An exponential object, its own delay. """


@Ty.extend
class Product(feedback.closed.copydiscard.Product, Wire):
    """ The product of a tuple of types, its own delay. """


class Unitype(feedback.closed.copydiscard.Unitype, Exp):
    """
    The unitype, its own exponential and its own delay.

    >>> U = Ty(Unitype())
    >>> assert U == U >> U and U.delay() == U
    """
    def __init__(self, time_step: int = 0):
        monoidal.Wire.__init__(self, "U")
        self.time_step = time_step
        self.base = self.exponent = Ty(self)


@category
# pylint: disable-next=inconsistent-mro  # astroid's, not Python's
class Diagram(feedback.closed.copydiscard.Diagram, copydiscard.Diagram,
              symmetric.Diagram):
    """
    A traced closed copy-discard diagram is a closed copy-discard feedback
    diagram and a copy-discard traced diagram.

    Parameters:
        inside(Layer) : The layers of the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.
    """
    ob = Ty


@Diagram.extend
class Box(feedback.closed.copydiscard.Box, copydiscard.Box, symmetric.Box,
          Diagram):
    """ A traced closed copy-discard box, its own delay. """


class Untimed:
    """
    A closed copy-discard box of :mod:`~discopy.feedback.closed.copydiscard`
    built from arguments, its own delay.

    >>> X, Y = map(Ty, "XY")
    >>> assert Eval(X << Y).delay() == Eval(X << Y)
    """
    def delay(self, n_steps=1):
        """ A box built from arguments, its own delay. """
        return self


@Diagram.extend
class Eval(Untimed, feedback.closed.copydiscard.Eval, Box):
    """ The evaluation of an exponential type, its own delay. """


@Diagram.extend
class Curry(Untimed, feedback.closed.copydiscard.Curry, Box):
    """ The currying of a diagram, its own delay. """


@Diagram.extend
class Pack(Untimed, feedback.closed.copydiscard.Pack, Box):
    """ The packing of a product type, its own delay. """


@Diagram.extend
class Unpack(Untimed, feedback.closed.copydiscard.Unpack, Box):
    """ The unpacking of a product type, its own delay. """


CMap = cmap.CMap[Diagram]
Hypergraph = hypergraph.Hypergraph[Diagram]
for law in (
        "dagger_involution", "dagger_contravariance", "dagger_monoidality"):
    setattr(Hypergraph, law, getattr(DaggerMonoidalCategory, law).failing(
        messages.CURRY_HAS_NO_DAGGER))
Ty.Under = Ty.Over = staticmethod(Exp)

Id = Diagram.id

Bubble = Box.from_args

export(__name__)
