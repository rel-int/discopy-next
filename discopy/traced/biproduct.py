# -*- coding: utf-8 -*-

"""
The free biproduct traced category, i.e. biproduct diagrams with traces, the
traced biproduct categories of :cite:t:`Selinger10` §6.4: the biproduct
feedback diagrams of :mod:`~discopy.feedback.biproduct` whose delay is the
identity, see :mod:`~discopy.traced`.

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
    Matrix
    Permutation
    Swap
    Copy
    Discard
    Merge
    Noise
    Trace
    Sum
    Functor

Example
-------
>>> X = Ty("X")
>>> loop = (Merge(X) >> Copy(X)).trace()
>>> assert (loop.dom, loop.cod) == (X, X) and loop.delay() == loop
"""

from __future__ import annotations

from discopy import feedback, monoidal
from discopy.biproduct import (  # noqa: F401  pylint: disable=unused-import
    Equation)
from discopy.cat import category, kappa_calculus
from discopy.traced import comarkov, copydiscard
from discopy.utils import export


class Layer(feedback.biproduct.Layer, copydiscard.Layer, comarkov.Layer):
    """
    A biproduct traced layer, its own delay.

    Example
    -------
    >>> layer = Layer(Ty(), Box("f", Ty("x"), Ty("x")), Ty())
    >>> assert layer.delay() == layer
    """


@category
class Diagram(feedback.biproduct.Diagram, copydiscard.Diagram,
              comarkov.Diagram):
    """
    A biproduct traced diagram is a biproduct feedback diagram and a
    copy-discard and a comarkov traced diagram.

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
    Spider = vars(feedback.biproduct.Diagram)["Spider"]
    hypergraph_section = monoidal.Diagram.hypergraph_section


@Diagram.extend
class Matrix:
    """
    A matrix of paths in a biproduct traced diagram, its own delay.

    >>> X = Ty("X")
    >>> assert Matrix(X, X @ X, [[1, 1]]) == Diagram.copy(X)
    """


Layer.plumbing = (monoidal.Ty, Matrix)
Matrix.register(Diagram.Permutation)


@Diagram.extend
class Copy(feedback.biproduct.Copy, Matrix):
    """
    A copy in a biproduct traced diagram.

    Example
    -------
    >>> f = Copy(Ty("x"))
    >>> assert f.delay() == f
    """


@Diagram.extend
class Discard(feedback.biproduct.Discard, Copy):
    """
    A discard in a biproduct traced diagram.

    Example
    -------
    >>> f = Discard(Ty("x"))
    >>> assert f.delay() == f
    """


@Diagram.extend
class Merge(feedback.biproduct.Merge, Matrix):
    """
    A merge in a biproduct traced diagram.

    Example
    -------
    >>> f = Merge(Ty("x"))
    >>> assert f.delay() == f
    """


@Diagram.extend
class Noise(feedback.biproduct.Noise, Merge):
    """
    A noise in a biproduct traced diagram.

    Example
    -------
    >>> f = Noise(Ty("x"))
    >>> assert f.delay() == f
    """


Id = Diagram.id

TermBase = kappa_calculus(Diagram)
Term = TermBase.Variable | TermBase.Constant | TermBase.Application\
    | TermBase.Kappa | TermBase.Let | TermBase.TraceTerm

Bubble = Diagram.Box.from_args

export(__name__)
