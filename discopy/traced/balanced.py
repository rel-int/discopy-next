# -*- coding: utf-8 -*-

"""
The free balanced traced category, i.e. balanced diagrams with traces, the
balanced feedback diagrams of :mod:`~discopy.feedback.balanced` whose delay
is the identity, see :mod:`~discopy.traced`. Yanking traces the braid of a
wire with itself into its twist, see :class:`Yanking`.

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
    Braid
    Twist
    Trace
    Sum
    Functor
    Yanking

Example
-------
>>> X = Ty("X")
>>> assert Braid(X, X).delay() == Braid(X, X)
>>> assert Braid(X, X).feedback() == Braid(X, X).trace()
"""

from __future__ import annotations

from discopy import cmap, feedback, hypergraph, monoidal, rewrite, traced
from functools import cached_property

from discopy.balanced import (  # noqa: F401  pylint: disable=unused-import
    DualRailStep, Equation, grow)
from discopy.cat import category, kappa_calculus
from discopy.drawing import Drawing
from discopy.drawing.strip import Simulation, simulate
from discopy.utils import export


class Layer(feedback.balanced.Layer, traced.Layer):
    """
    A balanced traced layer is a balanced feedback layer, its own delay.

    Example
    -------
    >>> layer = Layer(Ty(), Box("f", Ty("x"), Ty("x")), Ty())
    >>> assert layer.delay() == layer
    """


@category
class Diagram(feedback.balanced.Diagram, traced.Diagram):
    """
    A balanced traced diagram is a balanced feedback diagram and a traced
    diagram.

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


class Yanking[category](rewrite.Step):
    """
    The trace of the braid of a wire with itself pulled into its twist: the
    instance of ``yanking`` of :class:`~discopy.abc.BalancedTracedCategory`,
    a step of the rewrites of the ``category``, :class:`Diagram` when not
    given. Its dagger curls the twist back into the loop. In a symmetric
    traced category the twist is the identity, so the loop is pulled
    straight, see :class:`~discopy.traced.symmetric.Yanking`.

    Parameters:
        x : The type of the wire, atomic.
        left : Whether the trace is on the left.
        inverse : Whether the braid is the inverse, which yanks into the
            inverse twist.
        is_dagger : Whether the step goes the other way, from the twist to
            the loop.

    Example
    -------
    >>> X = Ty("X")
    >>> step = Yanking(X)
    >>> print(step.dom, "|", step.cod)
    Trace(Braid(X, X)) | Twist(X)
    >>> print(Yanking(X, left=True, inverse=True))
    Yanking(X, left=True, inverse=True)
    >>> print(Yanking(X, inverse=True).cod)
    Twist(X)[::-1]
    >>> _ = step.to_gif(tween=12, timestep=60, loop=True,
    ...     doctest="docs/_static/traced/yanking-twist.gif")

    .. image:: /_static/traced/yanking-twist.gif
        :align: center
    """
    serialised_attrs = ("x", "*", "left", "inverse", "is_dagger")

    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """
        The steps of the category, of which a yanking is one.

        >>> assert Yanking.levels(Diagram) == (rewrite.Step[Diagram], )
        """
        return (rewrite.Step[C], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ Balanced traced diagrams, unless the class is given a category.
        """
        return Diagram

    # pylint: disable-next=too-many-arguments
    def __init__(self, x: monoidal.Ty, *, left=False, inverse=False,
                 is_dagger=False):
        self.x, self.left, self.inverse = x, left, inverse
        braid, twist = self.category.braid(x, x), self.category.twist(x)
        if inverse:
            braid, twist = braid[::-1], twist[::-1]
        loop = braid.trace(left=left)
        name = f"Yanking({x}" + (", left=True" if left else "")\
            + (", inverse=True" if inverse else "") + ")"
        rewrite.Step.__init__(
            self, name, *((twist, loop) if is_dagger else (loop, twist)),
            is_dagger=is_dagger)

    def __repr__(self):
        if self.is_dagger:
            return repr(self.dagger()) + ".dagger()"
        return f"{self.__module__.removeprefix('discopy.')}.Yanking("\
            + repr(self.x) + (", left=True" if self.left else "")\
            + (", inverse=True" if self.inverse else "") + ")"

    def dagger(self) -> Yanking:
        return type(self)(self.x, left=self.left, inverse=self.inverse,
                          is_dagger=not self.is_dagger)

    def frame(self, t: float) -> Drawing:
        """
        The loop is pulled into the twist, which grows where it shrinks, or
        pulled straight when the twist is the identity, see
        :func:`~discopy.balanced.grow`.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.

        Example
        -------
        >>> step = Yanking(Ty("X"))
        >>> assert step.frame(0) == step.dom.to_drawing()
        >>> assert step.frame(1) == step.cod.to_drawing()
        >>> assert step.dagger().frame(.25) == step.frame(.75)
        """
        if self.is_dagger:
            return self.dagger().frame(1 - t)
        return grow(self.dom.to_drawing(), self.cod.to_drawing(), t)

    @cached_property
    def simulation(self) -> Simulation:
        """
        The ribbon pulled straight, simulated in space, see
        :func:`~discopy.drawing.strip.simulate`: pulled ever tighter, its
        loop rolls behind it out of the page and its curl turns into the
        twist, as a ribbon pulled straight does.
        """
        dom, cod = (side.to_braided().to_drawing()
                    for side in (self.dom, self.cod))
        return simulate(dom, cod, curl="coil", tension=(.015, .5),
                        release=(.3, .5))

    def dual_rail_frame(self, t: float) -> Drawing:
        """
        The frame of the ribbon pulled straight, see :attr:`simulation` and
        :class:`~discopy.balanced.DualRailStep`.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.

        Example
        -------
        >>> step = DualRailStep(Yanking(Ty("X")))
        >>> assert step.frame(0) == step.dom.to_drawing()
        >>> assert step.frame(1) == step.cod.to_drawing()
        >>> _ = (step >> step.dagger()).to_gif(
        ...     tween=12, timestep=60, loop=True,
        ...     doctest="docs/_static/traced/yanking-ribbon.gif")

        .. image:: /_static/traced/yanking-ribbon.gif
            :align: center
        """
        if self.is_dagger:
            return self.dagger().dual_rail_frame(1 - t)
        return self.simulation(t)


export(__name__)
