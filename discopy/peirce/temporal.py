"""
Temporal graphs: the gamma graphs of :mod:`~discopy.peirce.gamma` read over
time rather than over worlds, with the bubble :class:`Next`, a cut that
commutes with negation. ``Next(d)`` holds at a time point when ``d`` holds at
the next one.

A :class:`Model` is a lasso, an ultimately periodic stream of truth values:
a prefix of time points then a cycle, the successor of the last time point
the first of the cycle, so that laws are decided on finite data. Its
:meth:`Diagram.to_beta` threads a line of identity for the current time
point, the wire ``T``, through every box, and sends ``Next(d)`` to the beta
diagram ``~(Next @ x >> ~d)``, the box ``Next`` from ``T`` to ``T`` the
successor, see :func:`lasso`. As the successor is a function, ``Next`` is
both ``Necessary`` and ``Possible`` over it: it commutes with the cut and
distributes over ``&`` and ``|``, each a law of :class:`Model`.

The loops :class:`Least` and :class:`Greatest` bind a variable, a name for
boxes inside them, and are its least (μ) and greatest (ν) fixed points, read
by iteration on a lasso. Strong and weak until are the two loops of one
body, which differ when ``p`` holds forever and ``q`` never does:

>>> p, q, Z = (Box(name, Ty(), Ty()) for name in "pqZ")
>>> M = Model(ob={"T": 3}, ar={
...     "p": [1, 1, 1], "q": [0, 0, 0], "Next": lasso(1, 2)})
>>> for loop in (Least, Greatest):
...     print(M(loop(q | (p & Next(Z)))).array.astype(int).tolist())
[0, 0, 0]
[1, 1, 1]

Their laws, unfolding, rolling and μ ≤ ν, are those of the trace a loop
draws, stated on :class:`Model`.

:func:`Forever`, :func:`Eventually`, :func:`Until` and :func:`WeakUntil`
are loops, not cuts of their own: ``Until(p, q)`` is ``Least(q | (p &
Next(Z)))``, its two arguments two regions of one loop. Each agrees with
its beta formula over the order of the time points, see :func:`standard`,
and one colour of loop is enough with cuts, ``Greatest(d)`` meaning
``~Least(~d[~Z / Z])``, see :meth:`Loop.dual`:

>>> print(Forever(p).dual())
~(Least(~(p >> Next(~Z))))

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Diagram
    Box
    Next
    Loop
    Least
    Greatest
    Necessary
    Possible
    Model
    Branching

.. autosummary::
    :template: function.rst
    :nosignatures:
    :toctree:

    lasso
    occurrences
    substitute
    loop_variable
    Forever
    Eventually
    Until
    WeakUntil
    SomeNext
    standard
    closure

Example
-------
It rains at the second time point and every other one after it, a prefix of
one time point then a cycle of two. It will rain next at the first time point
and every other one after it:

>>> rain = Box("rain", Ty(), Ty())
>>> M = Model(ob={"T": 3}, ar={"rain": [0, 1, 0], "Next": lasso(1, 2)})
>>> for d in (rain, Next(rain), Next(Next(rain)), ~Next(rain)):
...     print(M(d).array.astype(int).tolist())
[0, 1, 0]
[1, 0, 1]
[0, 1, 0]
[0, 1, 0]
>>> print(Next(rain).to_beta())
~(Next >> ~rain)
"""

from __future__ import annotations

from collections.abc import Callable
from typing import Self

import numpy

from discopy.peirce import alpha, beta, gamma
# pylint: disable-next=unused-import  # the region a string names
from discopy.peirce.alpha import black, white  # noqa: F401
from discopy.tensor import Tensor
from discopy.testable import Equation, Inequation, axiom, factories
from discopy.utils import AxiomError, category, classproperty, export

TIME = "T"
""" The name of the wire of the time points in the beta diagram of a
temporal one, see :meth:`Diagram.to_beta`. """


@category
class Diagram(gamma.Diagram):
    """
    A temporal diagram is a gamma diagram read over time points, with the
    bubble :class:`Next`.

    >>> p = Box("p", Ty(), Ty())
    >>> assert Next(p).negative() == Next(p.negative())
    """
    @classmethod
    def generator_strategy(cls, *, dom=None, cod=None, **params):
        """
        Generate the boxes of a region, their cuts and their :class:`Next`,
        nested at most twice.

        >>> from hypothesis import find
        >>> bubble = find(Assertion.generator_strategy(),
        ...               lambda f: isinstance(f.boxes[0], Next))
        >>> assert bubble.colour == bubble.boxes[0].arg.colour
        """
        from hypothesis import strategies as st
        return st.recursive(
            super(gamma.Diagram, cls).generator_strategy(
                dom=dom, cod=cod, **params),
            lambda inner: st.builds(Next, inner), max_leaves=2)

    def to_beta(self: alpha.Diagram, world: str = TIME,
                **params) -> beta.Diagram:
        """
        The standard translation of a diagram into beta, as that of
        :meth:`gamma.Diagram.to_beta <discopy.peirce.gamma.Diagram.to_beta>`
        with the wire ``T`` of the time points for that of the worlds, the
        ``params`` passed to the translation of each bubble.

        >>> x = Ty("x")
        >>> print((Box("R", x, x) >> Next(Box("S", x, x))).to_beta())
        Spider(1, 2, T) @ x >> T @ R >> ~(Next @ x >> ~S)
        """
        return gamma.Diagram.to_beta(self, world, **params)


@Diagram.extend
class Box(gamma.Diagram.Box, Diagram):
    """
    A temporal box is a relation symbol, whose relation depends on the time
    point.

    >>> x = Ty("x")
    >>> assert Box("R", x, x).to_beta().dom == beta.Ty(TIME, "x")
    """


@category
class Assertion(gamma.Assertion, Diagram):
    """
    The sheet of assertion of temporal graphs, see :class:`gamma.Assertion
    <discopy.peirce.gamma.Assertion>`.

    >>> assert Next(Box("p", Ty(), Ty())).region is Assertion
    """
    @category
    class Ty(Diagram.ob):
        """
        The types of the sheet of assertion, their wires white.

        >>> assert Assertion.Ty("x").inside[0].dom == white
        """
        colour = white
        Nat = Diagram.ob.Nat  # pylint: disable=no-member  # @category sets it

    ob = Ty


@category
class Denial(gamma.Denial, Diagram):
    """
    The region inside an odd number of cuts of temporal graphs, see
    :class:`gamma.Denial <discopy.peirce.gamma.Denial>`.

    >>> p = Box("p", Ty(), Ty())
    >>> assert Next(p).negative() == Denial.Next(p.negative())
    """
    @category
    class Ty(Diagram.ob):
        """
        The types of the region inside an odd number of cuts, their wires
        black.

        >>> assert Denial.Ty("x").inside[0].dom == black
        """
        colour, region = black, alpha.BlackRegion

    ob = Ty


Diagram.Assertion, Diagram.Denial = Assertion, Denial
Assertion.Ty.opposite, Denial.Ty.opposite = Denial.Ty, Assertion.Ty


@Diagram.factory
# pylint: disable-next=too-few-public-methods  # a bubble, as gamma's
class Next(Diagram.Modality):
    """
    Next, a bubble of no agent: ``Next(d)`` holds at a time point when ``d``
    holds at the next one, the box ``Next`` from ``T`` to ``T`` the
    successor, see :func:`lasso`.

    >>> p = Box("p", Ty(), Ty())
    >>> M = Model(ob={"T": 2}, ar={"p": [0, 1], "Next": lasso(0, 2)})
    >>> M(Next(p)).array.astype(int).tolist()
    [1, 0]
    """
    mode, agents = "Next", 0


class Necessary(gamma.Necessary, Diagram.Modality):
    """
    :class:`gamma.Necessary <discopy.peirce.gamma.Necessary>` around a
    temporal diagram, ``A G`` on a :class:`Branching` model.

    >>> print(Necessary(Box("p", Ty(), Ty())).to_beta())
    ~(Necessary >> ~p)
    """


class Possible(gamma.Possible, Necessary):
    """
    :class:`gamma.Possible <discopy.peirce.gamma.Possible>` around a
    temporal diagram, ``E F`` on a :class:`Branching` model.

    >>> print(Possible(Box("p", Ty(), Ty())).to_beta())
    Necessary >> p
    """


class Loop(Diagram.Modality):
    """
    A loop is a bubble that binds a :attr:`variable`, the name of the boxes
    inside it that stand for the loop itself: ``Least(d)`` is the least
    fixed point ``μZ. d`` and ``Greatest(d)`` the greatest ``νZ. d``, where
    ``d`` is a diagram with boxes named ``Z`` of its own boundary.

    The variable is guarded, under a :class:`Next`, and positive, under an
    even number of cuts, so that ``d`` is monotone in ``Z`` and the fixed
    points exist; a loop inside of the same variable binds its own. A model
    reads a loop by fixed-point iteration, from the empty relation for
    :class:`Least` and from the full one for :class:`Greatest`, see
    :meth:`Model.fixed_point`.

    Parameters:
        arg : The diagram inside the bubble, its body.
        variable : The name of the boxes the loop binds, ``"Z"`` by default.

    >>> p, q, Z = (Box(name, Ty(), Ty()) for name in "pqZ")
    >>> print(Least(q | (p & Next(Z))))
    Least(~(~q >> ~(p >> Next(Z))))
    >>> Least(p | Z)
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: The variable Z of a loop is under a Next, \
got Least(~(~p >> ~Z)).
    >>> Least(~Next(Z))
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: The variable Z of a loop is under an even \
number of cuts, got Least(~Next(Z)).
    >>> x = Ty("x")
    >>> Least(Next(Box("Z", x, x)) >> Box("g", x, Ty()))
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: The variable Z of a loop has its boundary \
x -> Assertion.Ty.id(white), got x -> x.
    """
    agents = 0
    variable: str
    """ The name of the boxes the loop binds. """

    serialised_attrs = classproperty(lambda cls: (
        "arg", "variable") + tuple(
            attr for attr in cls.ar.Box.serialised_attrs
            if attr not in ("name", "*", "args", "method")))

    def __init__(self, arg: alpha.Diagram, variable: str = "Z", **params):
        self.variable = variable
        super().__init__(arg, **params)
        if variable == Next.mode:
            raise AxiomError(
                f"The variable of a loop is not {Next.mode}, the successor.")
        for cuts, guarded, box in occurrences(arg, variable):
            if (gamma.names(box.dom), gamma.names(box.cod)) != (
                    gamma.names(arg.dom), gamma.names(arg.cod)):
                raise AxiomError(
                    f"The variable {variable} of a loop has its boundary "
                    f"{arg.dom} -> {arg.cod}, got {box.dom} -> {box.cod}.")
            if not guarded:
                raise AxiomError(
                    f"The variable {variable} of a loop is under a Next, "
                    f"got {self.mode}({arg}).")
            if cuts % 2:
                raise AxiomError(
                    f"The variable {variable} of a loop is under an even "
                    f"number of cuts, got {self.mode}({arg}).")

    def setoid(self):
        """
        That of a modality, with the :attr:`variable`: two loops that bind
        different names are different loops.

        >>> Z = Box("Z", Ty(), Ty())
        >>> assert Least(Next(Z)) != Least(Next(Z), variable="Y")
        """
        return super().setoid() + (self.variable, )

    def keywords(self) -> dict:
        """
        The fields of the loop that differ from those of the loop around its
        arg by default, its variable when that is not ``"Z"``.

        >>> Z, Y = Box("Z", Ty(), Ty()), Box("Y", Ty(), Ty())
        >>> assert Least(Next(Y), variable="Y").keywords() == {"variable": "Y"}
        >>> assert Least(Next(Z)).keywords() == {}
        """
        default = type(self)(
            self.arg, variable=self.variable, is_dagger=self.is_dagger)
        variable = {} if self.variable == "Z" else {"variable": self.variable}
        return variable | {
            key: value for key, value in self.fields().items()
            if key != "variable" and default.fields().get(key) != value}

    def __str__(self):
        keywords = "".join(
            f", {key}={value!r}" for key, value in self.keywords().items())
        dagger = "[::-1]" if self.is_dagger else ""
        return f"{self.mode}({self.arg}{keywords}){dagger}"

    def unfold(self) -> Diagram:
        """
        The body of the loop with each box of its variable replaced by the
        loop, ``d[μZ. d / Z]``, which has the same meaning in every model.

        >>> p, Z = Box("p", Ty(), Ty()), Box("Z", Ty(), Ty())
        >>> print(Greatest(p & Next(Z)).unfold())
        p >> Next(Greatest(p >> Next(Z)))
        """
        return substitute(self.arg, self.variable, self)

    def dual(self) -> Diagram:
        """
        The loop of the other colour that means the same, by De Morgan:
        ``νZ. d == ~μZ. ~d[~Z / Z]`` and ``μZ. d == ~νZ. ~d[~Z / Z]``, one
        colour of loop and cuts for the other, as a universal is a cut
        around an existential and a cut, see :meth:`Model.greatest_duality`.

        >>> p, Z = Box("p", Ty(), Ty()), Box("Z", Ty(), Ty())
        >>> print(Greatest(p & Next(Z)).dual())
        ~(Least(~(p >> Next(~Z))))
        """
        other = Least if isinstance(self, Greatest) else Greatest
        cut = ~Box(self.variable, self.arg.dom, self.arg.cod)
        body = substitute(self.arg, self.variable, cut)
        return ~other(
            ~body, variable=self.variable, is_dagger=self.is_dagger)

    # pylint: disable-next=unused-argument  # the model reads the body
    def translate(self, world: beta.Ty, **params) -> beta.Diagram:
        """
        The box of the loop in a beta diagram, from the wire of the time
        points ``world`` and the domain of the loop to its codomain, which
        carries the loop as its ``data`` for :meth:`Model.fixed_point` to
        read.

        >>> Z = Box("Z", Ty(), Ty())
        >>> assert Least(Next(Z)).to_beta().boxes[0].data == Least(Next(Z))
        """
        return gamma.region(world.dom).Box(
            self.mode, world @ gamma.cast(self.dom), gamma.cast(self.cod),
            data=self)


@Diagram.factory
# pylint: disable-next=too-few-public-methods  # a loop, as Next
class Least(Loop):
    """
    The least fixed point ``μZ. d``, a loop that holds only where unfolding
    it finitely many times shows it does: ``Least(q | (p & Next(Z)))`` is
    ``p`` until ``q``, which needs ``q`` to come.

    >>> p, q, Z = (Box(name, Ty(), Ty()) for name in "pqZ")
    >>> M = Model(ob={"T": 2}, ar={
    ...     "p": [1, 1], "q": [0, 0], "Next": lasso(0, 2)})
    >>> M(Least(q | (p & Next(Z)))).array.astype(int).tolist()
    [0, 0]
    """
    mode = "Least"


@Diagram.factory
# pylint: disable-next=too-few-public-methods  # a loop, as Next
class Greatest(Loop):
    """
    The greatest fixed point ``νZ. d``, a loop that holds wherever no finite
    unfolding shows it fails: ``Greatest(q | (p & Next(Z)))`` is ``p`` weak
    until ``q``, which also holds when ``p`` holds forever.

    >>> p, q, Z = (Box(name, Ty(), Ty()) for name in "pqZ")
    >>> M = Model(ob={"T": 2}, ar={
    ...     "p": [1, 1], "q": [0, 0], "Next": lasso(0, 2)})
    >>> M(Greatest(q | (p & Next(Z)))).array.astype(int).tolist()
    [1, 1]
    """
    mode = "Greatest"


def occurrences(diagram: alpha.Diagram, variable: str, cuts: int = 0,
                guarded: bool = False):
    """
    The boxes named ``variable`` in a diagram, free in it, each with the
    number of cuts around it and whether a :class:`Next` is.

    >>> Z = Box("Z", Ty(), Ty())
    >>> found = occurrences(Z & ~Next(Z), "Z")
    >>> [(cuts, guarded) for cuts, guarded, _ in found]
    [(0, False), (1, True)]
    >>> list(occurrences(Least(Next(Z)), "Z"))
    []
    """
    for box in diagram.boxes:
        if isinstance(box, Loop) and box.variable == variable:
            continue
        if isinstance(box, (alpha.Diagram.Cut, gamma.Modality)):
            yield from occurrences(
                box.arg, variable, cuts + isinstance(box, alpha.Diagram.Cut),
                guarded or isinstance(box, Next))
        elif box.name == variable:
            yield cuts, guarded, box


def substitute(diagram: alpha.Diagram, variable: str,
               value: Diagram) -> Diagram:
    """
    The diagram with each box named ``variable`` free in it replaced by
    ``value``, or by its :meth:`~discopy.peirce.alpha.Diagram.negative` in
    the other region.

    >>> p, q, Z = (Box(name, Ty(), Ty()) for name in "pqZ")
    >>> print(substitute(p | Next(Z), "Z", q))
    ~(~p >> ~Next(q))
    """
    def replace(box):
        if isinstance(box, Loop) and box.variable == variable:
            return box
        if isinstance(box, (alpha.Diagram.Cut, gamma.Modality)):
            return box.rebuild(arg=substitute(box.arg, variable, value))
        if box.name == variable:
            return value if box.colour == value.colour else value.negative()
        return box
    result, typ = diagram.id(diagram.dom), diagram.dom
    for box, offset in zip(diagram.boxes, diagram.offsets):
        left, right = typ[:offset], typ[offset + len(box.dom):]
        result = result >> left @ replace(box) @ right
        typ = left @ box.cod @ right
    return result


def loop_variable(diagram: Diagram, *others: Diagram) -> Box:
    """
    The variable of the loops of :func:`Forever`, :func:`Eventually`,
    :func:`Until` and :func:`WeakUntil` around some diagrams, a box of the
    boundary of the first: ``Z``, or ``Z1``, ``Z2``... when that name is
    free in one of them, so that the loop captures none of their boxes.

    >>> x = Ty("x")
    >>> assert loop_variable(Box("p", x, x)) == Box("Z", x, x)
    >>> assert loop_variable(Box("Z", x, x)) == Box("Z1", x, x)
    """
    names = ("Z", *(f"Z{i}" for i in range(1, len(others) + 2)))
    name = next(name for name in names if not any(
        any(True for _ in occurrences(d, name)) for d in (diagram, *others)))
    return Box(name, diagram.dom, diagram.cod)


def Forever(  # pylint: disable=invalid-name
        diagram: Diagram, step: Callable = Next) -> Greatest:
    """
    ``G d``, that ``d`` holds now and at every time point after:
    ``νZ. d & Next(Z)``, or ``νZ. d & step(Z)``, e.g. ``E G d`` on a
    :class:`Branching` model with ``step=SomeNext``.

    >>> p = Box("p", Ty(), Ty())
    >>> M = Model(ob={"T": 3}, ar={"p": [0, 1, 1], "Next": lasso(1, 2)})
    >>> M(Forever(p)).array.astype(int).tolist()
    [0, 1, 1]
    """
    bound = loop_variable(diagram)
    return Greatest(diagram & step(bound), variable=bound.name)


def Eventually(  # pylint: disable=invalid-name
        diagram: Diagram, step: Callable = Next) -> Least:
    """
    ``F d``, that ``d`` holds now or at some time point after:
    ``μZ. d | Next(Z)``, or ``μZ. d | step(Z)``, e.g. ``E F d`` on a
    :class:`Branching` model with ``step=SomeNext``.

    >>> p = Box("p", Ty(), Ty())
    >>> M = Model(ob={"T": 3}, ar={"p": [1, 0, 0], "Next": lasso(1, 2)})
    >>> M(Eventually(p)).array.astype(int).tolist()
    [1, 0, 0]
    """
    bound = loop_variable(diagram)
    return Least(diagram | step(bound), variable=bound.name)


def Until(diagram: Diagram, other: Diagram,  # noqa: N802
          step: Callable = Next) -> Least:
    """
    ``d U e``, that ``e`` holds at some time point and ``d`` at every one
    before it: ``μZ. e | (d & Next(Z))``, or with ``step`` for ``Next``.
    Its two arguments are two regions of one loop.

    >>> p, q = Box("p", Ty(), Ty()), Box("q", Ty(), Ty())
    >>> print(Until(p, q))
    Least(~(~q >> ~(p >> Next(Z))))
    """
    bound = loop_variable(diagram, other)
    return Least(
        other | (diagram & step(bound)), variable=bound.name)


def WeakUntil(diagram: Diagram, other: Diagram,  # noqa: N802
              step: Callable = Next) -> Greatest:
    """
    ``d W e``, that ``d`` holds until ``e`` does, or forever: ``νZ. e | (d &
    Next(Z))``, the greatest loop of the body of :func:`Until`, or with
    ``step`` for ``Next``.

    >>> p, q = Box("p", Ty(), Ty()), Box("q", Ty(), Ty())
    >>> M = Model(ob={"T": 1}, ar={"p": [1], "q": [0], "Next": lasso(0, 1)})
    >>> [M(f(p, q)).array.tolist() for f in (Until, WeakUntil)]
    [False, True]
    """
    bound = loop_variable(diagram, other)
    return Greatest(
        other | (diagram & step(bound)), variable=bound.name)


def SomeNext(diagram: Diagram) -> Diagram:  # pylint: disable=invalid-name
    """
    ``E X d``, that ``d`` holds at some next time point: ``~Next(~d)``, one
    more cut, ``Next`` on a lasso and not on a :class:`Branching` model.

    >>> p = Box("p", Ty(), Ty())
    >>> M = Branching(ob={"T": 2}, ar={"p": [0, 1], "Next": [[1, 1], [0, 1]]})
    >>> [M(f(p)).array.tolist() for f in (Next, SomeNext)]
    [[False, True], [True, True]]
    """
    return ~Next(~diagram)


def standard(operator: str, left: str = "a", right: str = "b") -> beta.Formula:
    """
    The beta formula of a derived operator on the relations ``left`` and
    ``right`` of the sort ``x`` at each time point, the time point ``t`` and
    two elements of ``x`` as its context: ``G p`` is ``∀s ≥ t. p(s)``, ``F
    p`` is ``∃s ≥ t. p(s)``, ``p U q`` is ``∃s ≥ t. q(s) ∧ ∀u ∈ [t, s).
    p(u)`` and ``p W q`` is ``p U q ∨ G p``. On a lasso, ``Reach(t, s)`` is
    that ``s`` comes at or after ``t`` and ``Between(t, s, u)`` that ``u``
    comes from ``t`` before ``s`` first does, see :meth:`Model.to_beta`.

    >>> print(standard("Eventually"))
    T(lambda t: x(lambda i: x(lambda j: T.exists(lambda s: Reach(t, s) & \
a(s, i, j)))))
    """
    T, X = beta.Sort(TIME), beta.Sort("x")
    relation = T >> (X >> (X >> beta.Prop))
    p, q = relation(left), relation(right)
    reach = (T >> (T >> beta.Prop))("Reach")
    between = (T >> (T >> (T >> beta.Prop)))("Between")

    def body(t, i, j):
        def forever():
            return T.forall(lambda s: reach(t, s) <= p(s, i, j))

        def until():
            return T.exists(lambda s: reach(t, s) & q(s, i, j) & T.forall(
                lambda u: between(t, s, u) <= p(u, i, j)))
        return {
            "Forever": forever,
            "Eventually": lambda: T.exists(
                lambda s: reach(t, s) & p(s, i, j)),
            "Until": until,
            "WeakUntil": lambda: until() | forever()}[operator]()
    return T(lambda t: X(lambda i: X(lambda j: body(t, i, j))))


Ty, Box, Spider, Cut, Swap, Id = (  # ty: ignore[invalid-assignment]
    Assertion.Ty, Assertion.Box, Assertion.Spider, Assertion.Cut,
    Assertion.Swap, Assertion.id)

x = Ty("x")
""" The sort the laws are stated on. """

a, b, z = (Box(name, x, x) for name in "abZ")
""" The boxes the laws are stated on, ``z`` the variable of their loops. """


def lasso(prefix: int, cycle: int) -> list[list[bool]]:
    """
    The successor of a lasso of ``prefix`` time points then a ``cycle`` of
    at least one, as a relation from ``T`` to ``T``: each time point is
    followed by the next, the last by the first of the cycle.

    >>> import numpy
    >>> numpy.array(lasso(1, 2)).astype(int).tolist()
    [[0, 1, 0], [0, 0, 1], [0, 1, 0]]
    """
    if prefix < 0 or cycle < 1:
        raise ValueError(
            "A lasso has a prefix of time points and a cycle of at least "
            f"one, got {prefix} and {cycle}.")
    size = prefix + cycle
    return [[v == (t + 1 if t + 1 < size else prefix) for v in range(size)]
            for t in range(size)]


# pylint: disable-next=too-many-public-methods  # a law is a method
class Model(beta.Model):
    """
    A temporal model is a lasso: a set of time points, the size of the wire
    ``T``, a beta model at each one, each box a relation with the time point
    as its first wire, and the successor ``Next`` from ``T`` to ``T``, a
    prefix then a cycle, see :func:`lasso`. A diagram is read as its beta
    diagram, see :meth:`Diagram.to_beta`, from ``T`` and its domain to its
    codomain.

    >>> M = Model(ob={"T": 1, "x": 1}, ar={
    ...     "a": [1], "b": [0], "Next": lasso(0, 1)})
    >>> assert Model.next_negation(M)
    >>> from discopy import peirce
    >>> assert eval(repr(M)) == M
    """
    # pylint: disable=unused-argument  # a law quantifies over models
    diagram = beta.Diagram
    """ The category the functor of the model reads, the beta diagrams a
    temporal diagram translates to. """

    def __call__(self, diagram: alpha.Diagram) -> Tensor:
        """
        The image of the beta diagram of a diagram, see
        :meth:`Diagram.to_beta`, under :meth:`functor`.

        >>> p = Box("p", Ty(), Ty())
        >>> M = Model(ob={"T": 2}, ar={"p": [0, 1], "Next": lasso(1, 1)})
        >>> assert M(Next(p)) == M.functor()(Next(p).to_beta())
        """
        return super().__call__(Diagram.to_beta(diagram))

    def array(self, box: alpha.Diagram) -> list | numpy.ndarray:
        """
        The truth values of a box, by name, see
        :meth:`beta.Model.array <discopy.peirce.beta.Model.array>`, or the
        :meth:`fixed_point` of the loop it translates.

        >>> Z = Box("Z", Ty(), Ty())
        >>> M = Model(ob={"T": 1}, ar={"Next": lasso(0, 1)})
        >>> M.array(Greatest(Next(Z)).to_beta().boxes[0]).tolist()
        [True]
        """
        if isinstance(box.data, Loop):
            return self.fixed_point(box.data)
        return super().array(box)

    def fixed_point(self, loop: Loop) -> numpy.ndarray:
        """
        The relation of a loop at each time point, by iteration: from the
        empty relation for :class:`Least` and the full one for
        :class:`Greatest`, the body is read with its variable the relation
        so far until the relation stays the same. As the body is monotone
        in its variable, see :class:`Loop`, the iteration is monotone on a
        finite lattice and stops at the fixed point it starts from.

        >>> p, Z = Box("p", Ty(), Ty()), Box("Z", Ty(), Ty())
        >>> M = Model(ob={"T": 3}, ar={"p": [1, 1, 0], "Next": lasso(1, 2)})
        >>> M.fixed_point(Least(p | Next(Z))).astype(int).tolist()
        [1, 1, 1]
        >>> M.fixed_point(Greatest(p & Next(Z))).astype(int).tolist()
        [0, 0, 0]
        >>> q = Box("q", Ty(), Ty())
        >>> M = Model(ob={"T": 2}, ar={"Next": lasso(0, 2)}, seed=0)
        >>> assert M(Least(q | Next(Z))).array.shape == (2, )
        """
        body = loop.arg if loop.colour == white else loop.arg.negative()
        shape = [self.dim(TIME)] + [self.dim(name) for name in gamma.names(
            loop.dom) + gamma.names(loop.cod)]
        relation = numpy.full(shape, isinstance(loop, Greatest))
        while True:
            model = type(self)(
                self.ob, self.ar | {loop.variable: relation}, seed=self.seed)
            update = model(body).array.reshape(shape)
            if (update == relation).all():
                return relation
            relation = update

    def to_beta(self) -> beta.Model:
        """
        The beta model of the lasso, its boxes and the relations of its
        time points: ``Reach`` from ``T @ T``, that the second comes at or
        after the first, and ``Between`` from ``T @ T @ T``, that the third
        comes from the first before the second first does, see
        :func:`standard`.

        >>> M = Model(ob={"T": 3}, ar={"Next": lasso(1, 2)})
        >>> numpy.array(M.to_beta().ar["Reach"]).astype(int).tolist()
        [[1, 1, 1], [0, 1, 1], [0, 1, 1]]
        """
        size = self.dim(TIME)
        successor = [list(row).index(True) for row in numpy.asarray(
            self.ar["Next"], dtype=bool)]
        reach = numpy.zeros((size, size), dtype=bool)
        between = numpy.zeros((size, size, size), dtype=bool)
        for t in range(size):
            path, s = [], t
            while s not in path:
                reach[t, s], between[t, s, path] = True, True
                path.append(s)
                s = successor[s]
        return beta.Model(self.ob, self.ar | {
            "Reach": reach, "Between": between})

    def standard(self, operator: str) -> Tensor:
        """
        The tensor of the beta formula of a derived operator on ``a`` and
        ``b``, see :func:`standard`, from ``T @ x`` to ``x`` as the operator
        itself is.

        >>> M = Model(ob={"T": 1, "x": 1}, ar={
        ...     "a": [1], "b": [0], "Next": lasso(0, 1)})
        >>> assert M.standard("Forever") == M(Forever(a))
        """
        dom, cod = (Diagram.to_beta(a).dom, Diagram.to_beta(a).cod)
        functor = self.functor()
        return Tensor[bool](standard(operator).eval(self.to_beta()).array,
                            functor(dom), functor(cod))

    @classmethod
    def strategy(cls, sizes: tuple[int, ...] = (1, 2),
                 prefixes: tuple[int, ...] = (0, 1, 2),
                 cycles: tuple[int, ...] = (1, 2, 3)):
        """
        Generate a lasso of a prefix in ``prefixes`` and a cycle in
        ``cycles``, with the sort ``x`` of a size in ``sizes``, the boxes
        ``a`` and ``b`` of the laws of temporal relations of ``x`` at each
        time point and those of the laws of beta drawn by a seed.

        >>> from hypothesis import find
        >>> M = find(Model.strategy(sizes=(2, ), prefixes=(1, ), cycles=(2, )),
        ...          lambda _: True)
        >>> assert M.ob == {"T": 3, "x": 2} and M.ar["Next"] == lasso(1, 2)
        >>> assert sorted(M.ar) == ["Next", "a", "b"]
        """
        from hypothesis import strategies as st

        def models(drawn):
            n, prefix, cycle, seed = drawn
            size = (prefix + cycle) * n * n
            relation = st.lists(st.booleans(), min_size=size, max_size=size)
            return st.fixed_dictionaries(dict.fromkeys("ab", relation)).map(
                lambda ar: cls(ob={TIME: prefix + cycle, "x": n},
                               ar=ar | {"Next": lasso(prefix, cycle)},
                               seed=seed))
        return st.tuples(*map(st.sampled_from, (
            sizes, prefixes, cycles)), st.integers(0, 2 ** 32 - 1)
        ).flatmap(models)

    @axiom
    def next_negation(cls, model: Self) -> Equation[Tensor]:
        """
        ``Next`` commutes with the cut, ``Next(~a) == ~Next(a)``, as the
        successor is a function.
        """
        return Equation(model(Next(~a)), model(~Next(a)))

    @axiom
    def next_conjunction(cls, model: Self) -> Equation[Tensor]:
        """
        ``Next`` distributes over conjunction, ``Next(a & b) == Next(a) &
        Next(b)``.
        """
        return Equation(model(Next(a & b)), model(Next(a) & Next(b)))

    @axiom
    def next_disjunction(cls, model: Self) -> Equation[Tensor]:
        """
        ``Next`` distributes over disjunction, ``Next(a | b) == Next(a) |
        Next(b)``, as the successor is total.
        """
        return Equation(model(Next(a | b)), model(Next(a) | Next(b)))

    @axiom
    def least_unfolding(cls, model: Self) -> Equation[Tensor]:
        """
        A least loop is its unfolding, ``μZ. d == d[μZ. d / Z]``, here ``b``
        until ``a``.
        """
        loop = Least(a | (b & Next(z)))
        return Equation(model(loop), model(loop.unfold()))

    @axiom
    def greatest_unfolding(cls, model: Self) -> Equation[Tensor]:
        """
        A greatest loop is its unfolding, ``νZ. d == d[νZ. d / Z]``, here
        ``b`` weak until ``a``.
        """
        loop = Greatest(a | (b & Next(z)))
        return Equation(model(loop), model(loop.unfold()))

    @axiom
    def least_rolling(cls, model: Self) -> Equation[Tensor]:
        """
        A box slides around a least loop, ``μZ. φ(ψ(Z)) == φ(μZ. ψ(φ(Z)))``,
        here with ``φ(Y) = a | Y`` and ``ψ(Y) = b & Next(Y)``: the move of a
        trace that slides a box from one end of its loop to the other.
        """
        return Equation(
            model(Least(a | (b & Next(z)))),
            model(a | Least(b & Next(a | z))))

    @axiom
    def greatest_rolling(cls, model: Self) -> Equation[Tensor]:
        """
        A box slides around a greatest loop, ``νZ. φ(ψ(Z)) == φ(νZ.
        ψ(φ(Z)))``, with the ``φ`` and ``ψ`` of :meth:`least_rolling`.
        """
        return Equation(
            model(Greatest(a | (b & Next(z)))),
            model(a | Greatest(b & Next(a | z))))

    @axiom
    def least_below_greatest(cls, model: Self) -> Inequation[Tensor]:
        """
        The least fixed point is below the greatest, ``μZ. d ⊸ νZ. d``, here
        until below weak until.
        """
        return Inequation(
            model(Least(a | (b & Next(z)))),
            model(Greatest(a | (b & Next(z)))))

    # Derived operators against their beta formulas.
    @axiom
    def forever_standard(cls, model: Self) -> Equation[Tensor]:
        """ ``Forever`` is ``∀s ≥ t``, see :func:`standard`. """
        return Equation(model(Forever(a)), model.standard("Forever"))

    @axiom
    def eventually_standard(cls, model: Self) -> Equation[Tensor]:
        """ ``Eventually`` is ``∃s ≥ t``, see :func:`standard`. """
        return Equation(model(Eventually(a)), model.standard("Eventually"))

    @axiom
    def until_standard(cls, model: Self) -> Equation[Tensor]:
        """ ``Until`` is ``∃s ≥ t ∀u ∈ [t, s)``, see :func:`standard`. """
        return Equation(model(Until(a, b)), model.standard("Until"))

    @axiom
    def weak_until_standard(cls, model: Self) -> Equation[Tensor]:
        """
        ``WeakUntil`` is ``Until`` or ``Forever``, see :func:`standard`.
        """
        return Equation(model(WeakUntil(a, b)), model.standard("WeakUntil"))

    # Expansions and how the operators relate.
    @axiom
    def until_expansion(cls, model: Self) -> Equation[Tensor]:
        """ ``p U q == q | (p & Next(p U q))``. """
        return Equation(model(Until(a, b)), model(b | (a & Next(Until(a, b)))))

    @axiom
    def weak_until_expansion(cls, model: Self) -> Equation[Tensor]:
        """ ``p W q == q | (p & Next(p W q))``. """
        return Equation(
            model(WeakUntil(a, b)), model(b | (a & Next(WeakUntil(a, b)))))

    @axiom
    def weak_until_by_until(cls, model: Self) -> Equation[Tensor]:
        """ ``p W q == (p U q) | Forever(p)``. """
        return Equation(
            model(WeakUntil(a, b)), model(Until(a, b) | Forever(a)))

    @axiom
    def until_by_weak_until(cls, model: Self) -> Equation[Tensor]:
        """ ``p U q == (p W q) & Eventually(q)``. """
        return Equation(
            model(Until(a, b)), model(WeakUntil(a, b) & Eventually(b)))

    @axiom
    def until_negation(cls, model: Self) -> Equation[Tensor]:
        """ ``~(p U q) == ~q W (~p & ~q)``. """
        return Equation(
            model(~Until(a, b)), model(WeakUntil(~b, ~a & ~b)))

    # One colour of loop and cuts.
    @axiom
    def greatest_duality(cls, model: Self) -> Equation[Tensor]:
        """ ``νZ. φ(Z) == ~μZ. ~φ(~Z)``, see :meth:`Loop.dual`. """
        loop = Greatest(a | (b & Next(z)))
        return Equation(model(loop), model(loop.dual()))

    @axiom
    def least_duality(cls, model: Self) -> Equation[Tensor]:
        """ ``μZ. φ(Z) == ~νZ. ~φ(~Z)``, see :meth:`Loop.dual`. """
        loop = Least(a | (b & Next(z)))
        return Equation(model(loop), model(loop.dual()))

    @axiom
    def forever_duality(cls, model: Self) -> Equation[Tensor]:
        """
        ``Forever`` is a double cut around a least loop, ``νZ. a & Next(Z)
        == ~μZ. ~(a & Next(~Z))``.
        """
        return Equation(model(Forever(a)), model(Forever(a).dual()))


for law in ("denial_identity", "denial_composition"):
    setattr(Model, law, getattr(beta.Model, law).inapplicable(
        "a law of the relations of x alone: a lasso reads every diagram "
        "from the time point T too"))


globals().update({
    name: getattr(Assertion, name) for name in factories(Assertion)
    if name not in globals() and isinstance(getattr(Assertion, name), type)})


def closure(relation: list[list[bool]]) -> numpy.ndarray:
    """
    The reflexive-transitive closure of a relation from ``T`` to ``T``, the
    time points a path of it reaches from each, ``Necessary`` on a
    :class:`Branching` model.

    >>> closure(lasso(1, 2)).astype(int).tolist()
    [[1, 1, 1], [0, 1, 1], [0, 1, 1]]
    """
    successor = numpy.asarray(relation, dtype=bool)
    reach = numpy.eye(len(successor), dtype=bool) | successor
    while not numpy.array_equal(reach, update := reach | reach @ successor):
        reach = update
    return reach


class Branching(Model):
    """
    A branching model, Prior's Peircean time: the successor ``Next`` is any
    serial relation, each time point with at least one next, and the
    relation ``Necessary`` its reflexive-transitive closure, see
    :func:`closure`. ``Next(d)`` holds when ``d`` holds at every next time
    point, ``A X d``, and :func:`SomeNext` when it holds at some, ``E X d``:
    each derived operator is the ``A`` form of CTL, and its ``E`` form with
    ``step=SomeNext``, both loops.

    >>> p = Box("p", Ty(), Ty())
    >>> successor = [[0, 1, 1], [0, 1, 0], [0, 0, 1]]
    >>> M = Branching(ob={"T": 3}, ar={"p": [0, 1, 0], "Next": successor})
    >>> for d in (Eventually(p), Eventually(p, step=SomeNext), Possible(p)):
    ...     print(M(d).array.astype(int).tolist())
    [0, 1, 0]
    [1, 1, 0]
    [1, 1, 0]
    >>> from discopy import peirce
    >>> assert eval(repr(M)) == M
    """
    next_negation = Model.next_negation.failing(
        "Next is A X and its cut E X, see SomeNext.")
    next_disjunction = Model.next_disjunction.failing(
        "A X does not distribute over |, a in one future, b in another.")
    eventually_standard = Model.eventually_standard.failing(
        "Eventually is A F, the formula over Reach E F.")
    until_standard = Model.until_standard.inapplicable(
        "Between is the order of one path, a branching model has many.")
    weak_until_standard = Model.weak_until_standard.inapplicable(
        "Between is the order of one path, a branching model has many.")
    weak_until_by_until = Model.weak_until_by_until.failing(
        "Each path can take its own disjunct of (p U q) | Forever(p).")

    def __init__(self, ob: dict | None = None, ar: dict | None = None,
                 seed: int | None = None):
        super().__init__(ob, ar, seed)
        if not all(map(any, numpy.asarray(self.ar["Next"]))):
            raise ValueError("A branching model has a next to each point.")
        self.ar["Necessary"] = closure(self.ar["Next"]).tolist()

    def to_beta(self) -> beta.Model:
        """
        The beta model of its boxes with ``Reach`` the closure of ``Next``,
        see :func:`standard`; a branching model has no ``Between``, which
        reads one path.

        >>> M = Branching(ob={"T": 2}, ar={"Next": [[1, 1], [0, 1]]})
        >>> M.to_beta().ar["Reach"].astype(int).tolist()
        [[1, 1], [0, 1]]
        """
        return beta.Model(
            self.ob, self.ar | {"Reach": closure(self.ar["Next"])})

    @classmethod  # pylint: disable-next=arguments-differ  # no lasso
    def strategy(cls, sizes: tuple[int, ...] = (1, 2),
                 times: tuple[int, ...] = (1, 2, 3)):
        """
        Generate a branching model of a number of time points in ``times``,
        a serial successor and its closure, with the sort ``x`` of a size in
        ``sizes``, the boxes of the temporal laws and those of the laws of
        beta drawn by a seed.

        >>> from hypothesis import find
        >>> M = find(Branching.strategy(), lambda M: M.dim("T") == 3)
        >>> assert M.ar["Necessary"] == closure(M.ar["Next"]).tolist()
        """
        from hypothesis import strategies as st

        def models(drawn):
            n, size, seed = drawn
            relation = st.lists(
                st.booleans(), min_size=size * n * n, max_size=size * n * n)
            row = st.lists(
                st.booleans(), min_size=size, max_size=size).filter(any)
            successor = st.lists(row, min_size=size, max_size=size)
            return st.tuples(
                st.fixed_dictionaries(dict.fromkeys("ab", relation)),
                successor).map(lambda drawn: cls(
                    ob={TIME: size, "x": n}, ar=drawn[0] | {"Next": drawn[1]},
                    seed=seed))
        return st.tuples(*map(st.sampled_from, (sizes, times)), st.integers(
            0, 2 ** 32 - 1)).flatmap(models)

    @axiom
    def forever_necessary(cls, model: Self) -> Equation[Tensor]:
        """
        ``A G`` is necessity over the closure of ``Next``, ``Forever(a) ==
        Necessary(a)``.
        """
        return Equation(model(Forever(a)), model(Necessary(a)))

    @axiom
    def eventually_possible(cls, model: Self) -> Equation[Tensor]:
        """
        ``E F`` is possibility over the closure of ``Next``,
        ``Eventually(a, step=SomeNext) == Possible(a)``.
        """
        return Equation(
            model(Eventually(a, step=SomeNext)), model(Possible(a)))

    @axiom
    def until_negation(cls, model: Self) -> Equation[Tensor]:
        """
        The cut of ``A (p U q)`` is ``E (~q W (~p & ~q))``, the negation
        duality of a lasso with ``SomeNext`` for ``Next`` in the weak until.
        """
        return Equation(model(~Until(a, b)), model(
            WeakUntil(~b, ~a & ~b, step=SomeNext)))


export(__name__)
