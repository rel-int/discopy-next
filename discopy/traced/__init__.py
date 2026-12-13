# -*- coding: utf-8 -*-

"""
The free traced category, i.e. diagrams with feedback loops that are not
delayed: a traced category is a feedback category whose delay is the
identity, see :class:`~discopy.abc.TracedCategory`.

Each module of this package is the level of :mod:`~discopy.feedback` of the
same name with the delay the identity: its wires carry no time step, its
:meth:`Diagram.feedback` is the :class:`Trace` and its wait the identity, so
that the laws of :class:`~discopy.abc.FeedbackCategory` are those of a traced
category. This package is the monoidal level, :mod:`~discopy.traced.cat` the
free category with the identity delay, and its other submodules the levels of
the hierarchy with a trace: :mod:`~discopy.traced.spacial`,
:mod:`~discopy.traced.balanced`, whose yanking gives the twist,
:mod:`~discopy.traced.symmetric`, whose yanking gives the identity,
:mod:`~discopy.traced.copydiscard`, :mod:`~discopy.traced.comarkov`,
:mod:`~discopy.traced.biproduct` and the package
:mod:`~discopy.traced.closed`.

.. autosummary::
    :template: module.rst
    :toctree: ../_api

    cat
    spacial
    balanced
    symmetric
    copydiscard
    comarkov
    biproduct
    closed

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Wire
    Ty
    Layer
    Diagram
    Box
    Trace
    Sum
    Functor

Example
-------
>>> X, Y, M = map(Ty, "XYM")
>>> f = Box("f", X @ M, Y @ M)
>>> assert M.delay() == M and f.delay() == f
>>> assert f.feedback() == f.trace() == Trace(f)
>>> assert Diagram.wait(X) == Id(X)
>>> print(f.trace())
Trace(f)
"""

from __future__ import annotations

from discopy import cmap, feedback, hypergraph, messages
from discopy.abc import DelayCategory
from discopy.cat import category, kappa_calculus
from discopy.feedback import (  # noqa: F401  pylint: disable=unused-import
    Equation, Tuple, wait)
from discopy.utils import export


class Wire(feedback.Wire):
    """
    A traced wire is a feedback wire that its delay leaves as it is.

    Example
    -------
    >>> from discopy import traced
    >>> X = Wire("X")
    >>> assert X.delay() == X.d == X and eval(repr(X)) == X
    """
    def delay(self, n_steps=1) -> Wire:
        """ A traced wire, its own delay. """
        return self


@category
class Ty(feedback.Ty):
    """
    A traced type is a feedback type, its own delay.

    Example
    -------
    >>> x = Ty("x")
    >>> assert x.delay() == x
    """
    Atom = Wire

    def delay(self, n_steps=1) -> Ty:
        """ A traced type, its own delay. """
        return self


class Layer(feedback.Layer):
    """
    A traced layer is a feedback layer, its own delay.

    Example
    -------
    >>> layer = Layer(Ty(), Box("f", Ty("x"), Ty("x")), Ty())
    >>> assert layer.delay() == layer
    """
    def delay(self, n_steps=1) -> Layer:
        """ A traced layer, its own delay. """
        return self


@category
class Diagram(feedback.Diagram):
    """
    A traced diagram is a feedback diagram, its own delay, so that its
    :meth:`feedback` is its :meth:`trace` and its :meth:`wait` the identity.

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
    ob = Ty
    Layer = Layer
    wait_naturality = DelayCategory.wait_naturality

    def delay(self, n_steps=1) -> Diagram:
        """ A traced diagram, its own delay. """
        return self

    @classmethod
    def wait(cls, dom: Ty) -> Diagram:
        """
        The wait on a type, its identity.

        >>> X = Ty("X")
        >>> assert Diagram.wait(X) == Id(X)
        """
        return cls.id(dom)


@Diagram.extend
class Box:
    """
    A traced box is a feedback box, its own delay.

    Parameters:
        name (str) : The name of the box.
        dom (Ty) : The domain of the box, i.e. its input.
        cod (Ty) : The codomain of the box, i.e. its output.

    Example
    -------
    >>> f = Box("f", Ty("X"), Ty("Y"))
    >>> assert f.delay() == f and f.time_step == 0
    >>> Box("f", Ty("X"), Ty("Y"), time_step=1)
    Traceback (most recent call last):
    ...
    ValueError: A traced box has no time step, its delay is the identity.
    """
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        if self.time_step:
            raise ValueError(messages.TRACED_TIME_STEP)

    # pylint: disable-next=unused-argument  # every delay is the identity
    def delay(self, n_steps=1) -> Box:
        """ A traced box, its own delay. """
        return self


CMap = cmap.CMap[Diagram]
Hypergraph = hypergraph.Hypergraph[Diagram]
Id = Diagram.id

TermBase = kappa_calculus(Diagram)
Term = TermBase.Variable | TermBase.Constant | TermBase.Application\
    | TermBase.Kappa | TermBase.Let | TermBase.TraceTerm

Bubble = Box.from_args


# The traced levels subclass this one, so they are imported last.
# pylint: disable-next=wrong-import-position
from discopy.traced import (  # noqa: E402,F401
    cat, spacial, balanced, symmetric, copydiscard, comarkov, biproduct,
    closed)

export(__name__)
