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
:mod:`~discopy.traced.closed`. Yanking is also a rewrite step,
:class:`symmetric.Yanking <discopy.traced.symmetric.Yanking>` and
:class:`balanced.Yanking <discopy.traced.balanced.Yanking>`, and so is
the naturality of the trace, :class:`Tightening`.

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
    Tightening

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

from discopy import cmap, feedback, hypergraph, messages, rewrite
from discopy.abc import DelayCategory
from discopy.cat import category, kappa_calculus
from discopy.feedback import (  # noqa: F401  pylint: disable=unused-import
    Equation, Tuple, wait)
from discopy.drawing import Drawing
from discopy.drawing.planegraph import between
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


class Tightening[category](rewrite.Step):
    """
    The boxes on the open wires of a trace pulled out of its loop, which
    tightens round what is left: the instance of ``trace_naturality_left``,
    or ``trace_naturality_right``, of :class:`~discopy.abc.TracedCategory`,
    from ``(mem @ g >> f >> mem @ h).trace(left=True)`` to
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
    >>> _ = step.to_gif(tween=12, timestep=60, loop=True,
    ...     doctest="docs/_static/traced/tightening.gif")

    .. image:: /_static/traced/tightening.gif
        :align: center
    """
    serialised_attrs = ("f", "g", "h", "*", "mem", "left", "is_dagger")

    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """
        The steps of the category, of which a tightening is one.

        >>> assert Tightening.levels(Diagram) == (rewrite.Step[Diagram], )
        """
        return (rewrite.Step[C], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ Traced diagrams, unless the class is given a category. """
        return Diagram

    # pylint: disable-next=too-many-arguments
    def __init__(self, f: Diagram, g: Diagram, h: Diagram, *,
                 mem: Ty | None = None, left=False, is_dagger=False):
        mem = (f.dom[:1] if left else f.dom[-1:]) if mem is None else mem
        self.f, self.g, self.h = f, g, h
        self.mem, self.left = mem, left
        loose = (mem @ g >> f >> mem @ h if left else g @ mem >> f >> h @ mem)
        loose = loose.trace(len(mem), left=left)
        tight = g >> f.trace(len(mem), left=left) >> h
        rewrite.Step.__init__(
            self, f"Tightening({f}, {g}, {h}"
            + (", left=True)" if left else ")"),
            *((tight, loose) if is_dagger else (loose, tight)),
            is_dagger=is_dagger)

    def __repr__(self):
        if self.is_dagger:
            return repr(self.dagger()) + ".dagger()"
        return f"{self.__module__.removeprefix('discopy.')}.Tightening("\
            f"{self.f!r}, {self.g!r}, {self.h!r}, mem={self.mem!r}"\
            + (", left=True)" if self.left else ")")

    def dagger(self) -> Tightening:
        return type(self)(self.f, self.g, self.h, mem=self.mem,
                          left=self.left, is_dagger=not self.is_dagger)

    def frame(self, t: float) -> Drawing:
        """
        Every node moves in a straight line from its place in the loose
        drawing to its place in the tight one: their plane graphs are equal
        once the boxes of ``g`` and ``h`` are taken out of the loop, i.e. the
        caps moved after ``g`` and the cups before ``h``.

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
        if self.is_dagger:
            return self.dagger().frame(1 - t)
        loose, tight = self.dom.to_drawing(), self.cod.to_drawing()
        if t in (0, 1):
            return tight if t else loose
        a, b, c = (len(d.to_drawing().boxes) for d in (self.g, self.f, self.h))
        k = (len(loose.boxes) - a - b - c) // 2
        order = [*range(a, a + k), *range(a), *range(a + k, a + k + b),
                 *range(a + 2 * k + b, a + 2 * k + b + c),
                 *range(a + k + b, a + 2 * k + b)]
        tight = tight.relabel_nodes({
            node: node.shift_j(j - node.j) for node in tight.nodes
            if "j" in node.data for j in [order.index(node.j)]})
        return loose.relabel_nodes(positions={
            node: between(loose.positions[node], tight.positions[node], t)
            for node in loose.nodes})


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
