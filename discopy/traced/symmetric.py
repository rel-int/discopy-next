# -*- coding: utf-8 -*-

"""
The free symmetric traced category, i.e. symmetric diagrams with traces, the
symmetric feedback diagrams of :mod:`~discopy.feedback.symmetric` whose delay
is the identity, see :mod:`~discopy.traced`. Their traces satisfy the axioms
of a symmetric traced category up to the hypergraph of each side, see
:class:`Equation`, and yanking pulls the trace of a swap straight, see
:class:`Yanking`.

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
    Trace
    Sum
    Functor
    Yanking

Example
-------
>>> X = Ty("X")
>>> assert Equation(Swap(X, X).trace(), Id(X))
>>> assert Diagram.wait(X) == Id(X)
"""

from __future__ import annotations

from discopy import cmap, feedback, hypergraph, rewrite, symmetric
from discopy.abc import SymmetricFeedbackCategory
from discopy.cat import category, kappa_calculus
from discopy.symmetric import (  # noqa: F401  pylint: disable=unused-import
    Equation)
from discopy.traced import balanced
from discopy.utils import export


class Layer(feedback.symmetric.Layer, balanced.Layer):
    """
    A symmetric traced layer is a symmetric feedback layer, its own
    delay.

    Example
    -------
    >>> layer = Layer(Ty(), Box("f", Ty("x"), Ty("x")), Ty())
    >>> assert layer.delay() == layer
    """


@category
class Diagram(feedback.symmetric.Diagram, balanced.Diagram):
    """
    A symmetric traced diagram is a symmetric feedback diagram and a balanced
    traced diagram, whose wait, the identity, is the trace of the swap up to
    its hypergraph.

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
    wait_swap = SymmetricFeedbackCategory.wait_swap.modulo(
        symmetric.Diagram.to_hypergraph)


CMap = cmap.CMap[Diagram]
Hypergraph = hypergraph.Hypergraph[Diagram]
Id = Diagram.id

TermBase = kappa_calculus(Diagram)
TermBase.extend(feedback.lifting(symmetric.Kappa))
Term = TermBase.Variable | TermBase.Constant | TermBase.Application\
    | TermBase.Kappa | TermBase.Let | TermBase.TraceTerm

Bubble = Diagram.Box.from_args


class Yanking[category](balanced.Yanking):
    """
    The trace of the swap of a wire with itself pulled straight: the
    instance of ``yanking`` of :class:`~discopy.abc.TracedCategory`, the
    yanking of :class:`~discopy.traced.balanced.Yanking` whose twist is the
    identity, a step of the rewrites of the ``category``, :class:`Diagram`
    when not given. Its dagger curls the wire back into the loop.

    Parameters:
        x : The type of the wire, atomic.
        left : Whether the trace is on the left.
        is_dagger : Whether the step goes the other way, from the wire to
            the loop.

    Example
    -------
    >>> X = Ty("X")
    >>> step = Yanking(X)
    >>> print(step.dom, "|", step.cod)
    Trace(Swap(X, X)) | Id(X)
    >>> assert Equation(step.dom, step.cod)
    >>> _ = step.to_gif(tween=12, timestep=60, loop=True,
    ...     doctest="docs/_static/traced/yanking.gif")

    .. image:: /_static/traced/yanking.gif
        :align: center
    """
    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """
        The steps of the category, of which a yanking is one.

        >>> assert Yanking.levels(Diagram) == (rewrite.Step[Diagram], )
        """
        return (rewrite.Step[C], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ Symmetric traced diagrams, unless the class is given a category.
        """
        return Diagram


export(__name__)
