# -*- coding: utf-8 -*-

"""
The free `traced category
<https://ncatlab.org/nlab/show/traced+monoidal+category>`_, i.e. diagrams with
feedback loops that are not delayed: a traced category is a feedback category
whose delay is the identity, see :class:`~discopy.abc.TracedCategory`.

The naturality of the trace is a rewrite step, :class:`Tightening`.

These diagrams are planar. Yanking gives the twist in
:mod:`~discopy.traced.balanced` and the identity in
:mod:`~discopy.traced.symmetric`.

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Wire
    Ty
    Nat
    Layer
    Diagram
    Box
    Trace
    Sum
    Functor
    Tightening

.. autosummary::
    :template: trace_term.rst
    :nosignatures:
    :toctree:

    TraceTerm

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

from discopy import combinatorial, feedback, messages, rewrite
from discopy import cospan
from discopy.abc import DelayCategory
from discopy.cat import category, kappa_calculus
# pylint: disable-next=unused-import
from discopy.feedback.monoidal import (  # noqa: F401
    Equation, Tuple, wait)
from discopy.drawing import string
from discopy.drawing.traced import tightening
from discopy.utils import export


class Wire(feedback.monoidal.Wire):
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
class Ty(feedback.monoidal.Ty):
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


class Layer(feedback.monoidal.Layer):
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
class Diagram(feedback.monoidal.Diagram):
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


class Tightening[category](rewrite.Equation):
    """
    The boxes on the open wires of a trace pulled out of its loop, which
    tightens round what is left, the naturality of the trace: when ``g`` and
    ``h`` are equal, the instance of ``tightening_left``, or
    ``tightening_right``, of :class:`~discopy.abc.TracedCategory`, from
    ``(mem @ g >> f >> mem @ h).trace(left=True)`` to
    ``g >> f.trace(left=True) >> h``, a step of the rewrites of the
    ``category``, :class:`Diagram` when not given. Its dagger loosens the
    loop round the boxes again.

    Parameters:
        f : The diagram inside the trace.
        g : The diagram above it on the open wires.
        h : The diagram below it on the open wires.
        mem : The traced wires, the first of ``f.dom`` on the left, its last
            otherwise, one when not given.
        left : Whether the trace is on the left.
        is_dagger : Whether the step goes the other way.

    Example
    -------
    >>> m, x = Ty("m"), Ty("x")
    >>> f, g = Box("f", m @ x, m @ x), Box("g", x, x)
    >>> step = Tightening(f, g, g, left=True)
    >>> print(step.dom, "|", step.cod)
    Trace(m @ g >> f >> m @ g, left=True) | g >> Trace(f, left=True) >> g
    >>> assert step.terms == Diagram.tightening_left.instance(m, f, g).terms
    >>> _ = step.to_gif(tween=12, timestep=60, loop=True,
    ...     doctest="docs/_static/traced/tightening.gif")

    .. image:: /_static/traced/tightening.gif
        :align: center
    """
    serialised_attrs = ("f", "g", "h", "*", "mem", "left", "is_dagger")
    __str__, to_tree = rewrite.Step.__str__, rewrite.Step.to_tree
    from_tree = classmethod(rewrite.Step.from_tree.__func__)

    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """
        The equations of the category, of which a tightening is one.

        >>> assert Tightening.levels(Diagram) == (Diagram.Equation[Diagram], )
        """
        return (C.Equation[C], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ The category of the diagram inside the trace, the first argument.
        """
        return (args[0] if args else kwargs["f"]).ar

    # pylint: disable-next=too-many-arguments
    def __init__(self, f: Diagram, g: Diagram, h: Diagram, *,
                 mem: Ty | None = None, left=False, is_dagger=False):
        mem = (f.dom[:1] if left else f.dom[-1:]) if mem is None else mem
        self.f, self.g, self.h = f, g, h
        self.mem, self.left = mem, left
        loose = (mem @ g >> f >> mem @ h if left else g @ mem >> f >> h @ mem)
        loose = loose.trace(len(mem), left=left)
        tight = g >> f.trace(len(mem), left=left) >> h
        self.root.__init__(
            self, *((tight, loose) if is_dagger else (loose, tight)),
            name=f"Tightening({f}, {g}, {h}"
            + (", left=True)" if left else ")"), is_dagger=is_dagger)

    def __repr__(self):
        if self.is_dagger:
            return repr(self.dagger()) + ".dagger()"
        return f"{self.__module__.removeprefix('discopy.')}.Tightening("\
            f"{self.f!r}, {self.g!r}, {self.h!r}, mem={self.mem!r}"\
            + (", left=True)" if self.left else ")")

    def dagger(self) -> Tightening:
        return type(self)(self.f, self.g, self.h, mem=self.mem,
                          left=self.left, is_dagger=not self.is_dagger)

    def frame(self, t: float) -> string.Diagram:
        """
        The loop tightens round ``f``, see
        :func:`~discopy.drawing.traced.tightening`.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.

        Example
        -------
        >>> m, x = Ty("m"), Ty("x")
        >>> f, g = Box("f", x @ m, x @ m), Box("g", x, x)
        >>> step = Tightening(f, g, g)
        >>> assert step.frame(0) == step.dom.to_drawing()
        >>> assert step.frame(1) == step.cod.to_drawing()
        >>> assert step.dagger().frame(.25) == step.frame(.75)
        """
        return tightening(self, t)


Map = combinatorial.Map[Diagram]
Hypergraph = cospan.hypergraph.Hypergraph[Diagram]
Id = Diagram.id

TermBase = kappa_calculus(Diagram)


@TermBase.factory
class TraceTerm(TermBase._TraceTerm):
    """
    The binding of a recursive variable: ``U.trace(lambda w: e)`` binds
    ``w : U`` in a body ``e`` of no stack and feeds its last outputs, of
    type ``U``, back into ``w``, so that it evaluates to the trace of the
    diagram of ``e``. A state fed back with a delay has a binder of its
    own, see :class:`~discopy.feedback.monoidal.FeedbackTerm`.

    Parameters:
        variables : The variables fed back, a block at the end of the
            context of the body where nothing crosses.
        body : The term whose last outputs are fed back.

    Example
    -------
    >>> X, U = map(Ty, "XU")
    >>> f = Box("f", X @ U, X @ U)
    >>> a, w = Variable("a", X), Variable("w", U)
    >>> term = TraceTerm((w, ), Constant(f)(a, w))
    >>> assert term.freevars == [a] and term.cod == X
    >>> assert term.eval() == f.trace()
    >>> TraceTerm((w, ), a)
    Traceback (most recent call last):
        ...
    ValueError: Expected the outputs of a to be fed back into w.
    """


Term = TermBase.Variable | TermBase.Constant | TermBase.Application\
    | TermBase.Kappa | TermBase.Let | TermBase.TraceTerm

Bubble = Box.from_args

export(__name__)
