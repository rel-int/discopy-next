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

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Diagram
    Box
    Next
    Model

.. autosummary::
    :template: function.rst
    :nosignatures:
    :toctree:

    lasso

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

from typing import Self

from discopy.peirce import alpha, beta, gamma
# pylint: disable-next=unused-import  # the region a string names
from discopy.peirce.alpha import black, white  # noqa: F401
from discopy.tensor import Tensor
from discopy.testable import Equation, axiom, factories
from discopy.utils import category, export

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


Ty, Box, Spider, Cut, Swap, Id = (  # ty: ignore[invalid-assignment]
    Assertion.Ty, Assertion.Box, Assertion.Spider, Assertion.Cut,
    Assertion.Swap, Assertion.id)

x = Ty("x")
""" The sort the laws are stated on. """

a, b = (Box(name, x, x) for name in "ab")
""" The boxes the laws are stated on. """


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


for law in ("denial_identity", "denial_composition"):
    setattr(Model, law, getattr(beta.Model, law).inapplicable(
        "a law of the relations of x alone: a lasso reads every diagram "
        "from the time point T too"))


globals().update({
    name: getattr(Assertion, name) for name in factories(Assertion)
    if name not in globals() and isinstance(getattr(Assertion, name), type)})

export(__name__)
