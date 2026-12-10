"""
Peirce's beta graphs: first-order logic as the calculus of neo-Peircean
relations (NPR) of :cite:t:`BonchiEtAl24`, two cartesian bicategories on the
same objects, white and black, as :mod:`~discopy.frobenius` diagrams with
every wire coloured by its region.

Peirce's lines of identity are the white spiders. The black structure is the
white one seen through a cut: the black copy is ``~copy``, the black
composition :meth:`alpha.Diagram.relative_sum` and the black tensor
:meth:`alpha.Diagram.par`. A :class:`Model` is a functor into
:class:`~discopy.tensor.Tensor` of ``bool``.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Wire
    Ty
    Diagram
    Box
    Spider
    Swap
    Cut
    Functor
    Model

The inferences :class:`~discopy.peirce.alpha.DoubleCut`,
:class:`~discopy.peirce.alpha.Erase`, :class:`~discopy.peirce.alpha.Insert`
and :class:`~discopy.peirce.alpha.Iterate` of :mod:`~discopy.peirce.alpha`
are imported here, steps of :data:`Rewrite` on beta diagrams.

The quantifiers :func:`~discopy.peirce.formula.Forall`,
:func:`~discopy.peirce.formula.Exists` and equality
:func:`~discopy.peirce.formula.Eq` of :mod:`~discopy.peirce.formula` are
imported here, with the connectives.

Example
-------
A relation ``R`` on a set of two elements, its complement, union and
intersection with its converse, its relative sum with itself:

>>> x = Ty("x")
>>> R = Box("R", x, x)
>>> M = Model(ob={"x": 2}, ar={"R": [[True, False], [True, True]]})
>>> M(R).array.astype(int).tolist()
[[1, 0], [1, 1]]
>>> M(~R).array.astype(int).tolist()
[[0, 1], [0, 0]]
>>> M(R & R[::-1]).array.astype(int).tolist()
[[1, 0], [0, 1]]
>>> M(R | R[::-1]).array.astype(int).tolist()
[[1, 1], [1, 1]]
>>> M(R.relative_sum(R)).array.astype(int).tolist()
[[1, 1], [1, 1]]

Each dunder is the relation of its definition, in every model of 1 to 3
elements, on all their relations for one and two elements, a sample for
three:

>>> from itertools import product
>>> import numpy as np
>>> S = Box("S", x, x)
>>> for n in (1, 2, 3):
...     relations = list(product((0, 1), repeat=n * n))[::1 if n < 3 else 17]
...     for r, s in zip(relations, reversed(relations)):
...         M = Model(ob={"x": n}, ar={"R": r, "S": s})
...         rel = lambda d: M(d).array.reshape(n, n)
...         r, s = rel(R), rel(S)
...         assert (rel(~R) == ~r).all()
...         assert (rel(R & S) == (r & s)).all()
...         assert (rel(R | S) == (r | s)).all()
...         assert (rel(R >> S) == (r @ s > 0)).all()
...         assert (rel(R.relative_sum(S)) == ~(~r @ ~s > 0)).all()
...         assert (rel(R[::-1]) == r.T).all()

The double cut is the identity in every model of 1 to 3 elements, on every
relation of each:

>>> for n in (1, 2, 3):
...     for r in product((0, 1), repeat=n * n):
...         M = Model(ob={"x": n}, ar={"R": r})
...         assert M(~~R) == M(R)

A formula of first-order logic is compiled to a beta graph, see
:meth:`~discopy.peirce.formula.Formula.to_diagram`: ``Forall(X)(lambda x:
P(x) <= Q(x))``, every ``P`` is ``Q``, is ``~Exists(X)(lambda x: P(x) &
~Q(x))``, a cut around a line of identity out of nothing into ``P`` and the
cut of ``Q``: Peirce's scroll, with no double cut. It reads back as that
formula, see :meth:`~discopy.peirce.alpha.Diagram.to_formula`, equal in
every model of two elements:

>>> X = Sort("X")
>>> P, Q = (X >> Prop)("P"), (X >> Prop)("Q")
>>> formula = Forall(X)(lambda x: P(x) <= Q(x))
>>> diagram = formula.to_diagram()
>>> print(diagram.to_formula())
~X.exists(lambda x0: P(x0) & ~Q(x0))
>>> for p, q in product(product((0, 1), repeat=2), repeat=2):
...     M = Model(ob={"X": 2}, ar={"P": list(p), "Q": list(q)})
...     assert formula.eval(M) == M(diagram) == diagram.to_formula().eval(M)
>>> diagram.draw(
...     figsize=(3.5, 7.5), doctest="docs/_static/peirce/forall.svg")

.. image:: /_static/peirce/forall.svg
    :align: center

Proofs
------
The inferences of :mod:`~discopy.peirce.alpha` are steps of :data:`Rewrite`
on relations too, each line of identity shared by the graphs it joins. Modus
ponens for two relations, ``R & (R <= S)`` entails ``S``: deiterate ``R``
out of the scroll, eliminate the double cut around ``S``, erase ``R``, whose
lines are left loose. Each step is sound in every model of one or two
elements, and the last diagram is ``S`` in each:

>>> R, S = Box("R", x, x), Box("S", x, x)
>>> copy, merge = Spider(1, 2, x), Spider(2, 1, x)
>>> proof = Iterate(R, ~S, is_dagger=True)\\
...     >> DoubleCut(S).whisker(above=copy, left=R, below=merge)\\
...     >> Erase(R).whisker(above=copy, right=S, below=merge)
>>> assert proof.dom == R & ~(R & ~S)
>>> for layer in proof.inside: print(layer)
Iterate(R, ~S)[::-1]
Spider(1, 2, x) >> R @ x >> x @ DoubleCut(S) >> Spider(2, 1, x)
Spider(1, 2, x) >> Erase(R) @ x >> x @ S >> Spider(2, 1, x)
>>> for n in (1, 2):
...     for r, s in product(product((0, 1), repeat=n * n), repeat=2):
...         M = Model(ob={"x": n}, ar={"R": r, "S": s})
...         assert M(proof.cod) == M(S)
...         for layer in proof.inside:
...             assert (M(layer.dom).array <= M(layer.cod).array).all()
>>> _ = proof.to_gif(timestep=800,
...     doctest="docs/_static/peirce/relational-modus-ponens.gif")

.. image:: /_static/peirce/relational-modus-ponens.gif
    :align: center

A double cut is eliminated wherever it is, e.g. inside the cut of a
universal, see :meth:`~discopy.peirce.alpha.Diagram.eliminate_double_cuts`:

>>> twice = Forall(X)(lambda x: ~~(P(x) <= Q(x))).to_diagram()
>>> proof = twice.eliminate_double_cuts()
>>> print(*proof.inside)
~(Spider(0, 1, X) >> DoubleCut(Spider(1, 2, X) >> P @ X >> ~Q))
>>> assert proof.cod == diagram

Axioms
------
The axioms of NPR, Fig. 9 of :cite:t:`BonchiEtAl24`, are stated on
:class:`Model` as inclusions of relations, each one a cell of the property
matrix, checked on the boxes ``a``, ``b``, ``c``, ``d`` of type ``x → x``:
every relation of that type is the image of a box in some model, so
quantifying over models of the boxes is quantifying over the relations the
axioms of the paper quantify over, at the types ``n = m = 1``.
"""

from __future__ import annotations

import operator
from typing import Self, TypeVar, cast

import numpy

from discopy import frobenius, hypergraph, monoidal, rewrite, testable
from discopy.abc import Category
from discopy.peirce import alpha
# pylint: disable-next=unused-import  # re-exported
from discopy.peirce.alpha import (  # noqa: F401
    white, Inference, DoubleCut, Erase, Insert, Iterate)
# pylint: disable-next=unused-import  # re-exported
from discopy.peirce.formula import (  # noqa: F401
    Sort, Formula, Variable, Lambda, Prop, Top, Bottom, Not, And, Or,
    Implies, Iff, Forall, Exists, Eq)
from discopy.tensor import Dim, Tensor
from discopy.testable import Hom, Inequation, Obj, Testable, Unit, axiom
from discopy.utils import category, export


class Wire(frobenius.Wire):
    """
    A beta wire is a frobenius wire on one region, :data:`white` by default.

    >>> assert Wire("x").dom == Wire("x").cod == white
    """
    def __init__(self, name: str, z: int = 0, dom=white, cod=None,
                 **params):
        super().__init__(name, z, dom=dom, cod=dom if cod is None else cod,
                         **params)


@category
class Ty(frobenius.Ty):
    """
    A beta type is a frobenius type of :class:`Wire`, each wire of the
    colour of its region: the types of each region are a class of their
    own, :class:`AssertionTy` and :class:`DenialTy`, see
    :class:`alpha.Ty`.

    >>> assert AssertionTy("x", "y") == AssertionTy(Wire("x"), Wire("y"))
    >>> assert DenialTy("x").inside[0].dom == alpha.black
    >>> assert AssertionTy("x").negative() == DenialTy("x")
    >>> AssertionTy(Wire("x", dom=alpha.black))
    Traceback (most recent call last):
    ...
    TypeError: A type of peirce.beta.AssertionTy is white, got black.
    """
    Atom = Wire
    typeparams = classmethod(alpha.Ty.typeparams.__func__)
    coloured = classmethod(alpha.Ty.coloured.__func__)
    colour, region = None, alpha.Region
    opposite: type[Ty]

    def __init__(self, *inside, dom=None, cod=None, **params):
        if not inside and not params.get("inside"):
            dom, cod = self.coloured(dom, cod)
        super().__init__(*inside, dom=dom, cod=cod, **params)
        for wire in self.inside:
            self.coloured(wire.dom, wire.cod)

    # pylint: disable-next=redefined-outer-name  # x as in monoidal.Ty
    def cast_wire(self, x):
        """
        A wire of the type, a name given as a wire of its colour.

        >>> assert DenialTy().cast_wire("x") == Wire("x", dom=alpha.black)
        """
        if isinstance(x, str) and self.colour is not None:
            return self.Atom(x, dom=self.colour)
        return super().cast_wire(x)

    def negative(self) -> Ty:
        """
        The type of the other region with the same wires.

        >>> assert DenialTy("x").negative() == AssertionTy("x")
        """
        return self.opposite(*map(alpha.negative_wire, self.inside))

    @classmethod
    def strategy(cls, **params):
        """
        Generate the types of a region, see :meth:`alpha.Ty.strategy`.

        >>> from hypothesis import find
        >>> assert find(DenialTy.strategy(), len).colour == alpha.black
        """
        if cls.colour is None:
            raise NotImplementedError
        return super().strategy(**params)

    @classmethod
    def generator_strategy(cls, *, dom=None, cod=None):
        """
        Generate the types of one wire of the colour of the region.

        >>> from hypothesis import find
        >>> x = find(AssertionTy.generator_strategy(), lambda _: True)
        >>> assert len(x) == 1 and x.colour == white
        """
        return super().generator_strategy(dom=dom, cod=cod).map(
            lambda typ: cls(*(wire.name for wire in typ.inside)))


C0, C1 = (cast(TypeVar, param) for param in Category.__type_params__)
""" The objects and arrows of a sequent, as in :mod:`~discopy.abc`. """


@category
class AssertionTy(Ty):
    """
    The types of the sheet of assertion, their wires white.

    >>> assert AssertionTy("x").inside[0].dom == white
    """
    colour = white


@category
class DenialTy(Ty):
    """
    The types of the region inside an odd number of cuts, their wires black.

    >>> assert DenialTy("x").inside[0].dom == alpha.black
    """
    colour, region = alpha.black, alpha.BlackRegion


AssertionTy.opposite, DenialTy.opposite = DenialTy, AssertionTy


@category
class Diagram(alpha.Diagram, frobenius.Diagram):
    """
    A beta diagram is a frobenius diagram with coloured wires, the dunders
    of :class:`alpha.Diagram` lifted from propositions to relations.

    >>> x = Ty("x")
    >>> R, S = Box("R", x, x), Box("S", x, x)
    >>> assert R & S == Spider(1, 2, x) >> R @ S >> Spider(2, 1, x)
    >>> assert R | S == ~(~R & ~S) and R.relative_sum(S) == ~(~R >> ~S)
    """
    ob = Ty
    strategy = classmethod(alpha.Diagram.strategy.__func__)
    Trace = classmethod(frobenius.Diagram.dual_trace.__func__)

    def up_to(self) -> hypergraph.Hypergraph | frozenset:
        """
        The term a law compares a diagram as: the hypergraph of its
        :meth:`uncoloured` diagram, the multiset of them for a sum.

        >>> x = Ty("x")
        >>> R = Box("R", x, x)
        >>> assert (R @ x >> x @ R).up_to() == (x @ R >> R @ x).up_to()
        """
        return frobenius.Equation.up_to(self.uncoloured())

    def unfuse(self) -> Diagram:
        """
        The diagram with its spiders unfused, see
        :meth:`frobenius.Diagram.unfuse`, those inside a cut too, in the
        region of the cut.

        >>> x = Ty("x")
        >>> d = ~Spider(1, 3, x)
        >>> spider = Denial.Spider(1, 3, x.negative())
        >>> assert d.unfuse().boxes[0].arg == spider.unfuse() != spider
        """
        def ar_map(box):
            if isinstance(box, Diagram.Cut):
                return box.arg.unfuse().bubble(dom=box.dom, cod=box.cod)
            return box.unfuse() if isinstance(box, frobenius.Spider) else box
        return self.ar.Functor(
            lambda typ: typ, ar_map, dom=self.ar, cod=self.ar)(self)

    def uncoloured(self) -> frobenius.Diagram:
        """
        The frobenius diagram with the colours forgotten, each cut a bubble.

        >>> x = Ty("x")
        >>> assert Box("R", x, x).uncoloured() == frobenius.Box(
        ...     "R", frobenius.Ty("x"), frobenius.Ty("x"))
        """
        def ob_map(typ):
            return frobenius.Ty(*(
                frobenius.Wire(wire.name, wire.z) for wire in typ.inside))

        def ar_map(box):
            return frobenius.Box(
                box.name, functor(box.dom), functor(box.cod), data=box.data)
        functor = frobenius.Functor(
            ob_map, ar_map, dom=Diagram, cod=frobenius.Diagram,
            colour_map=lambda _: None)
        return functor(self)

    @classmethod
    def blank(cls, dom: Ty, cod: Ty) -> Diagram:
        """
        The blank graph of a region from ``dom`` to ``cod``: its lines of
        identity loose, discarded and started, the full relation in the
        white region and the empty one in the black, see :class:`Erase`.

        Parameters:
            dom : The domain.
            cod : The codomain.

        >>> x = Ty("x")
        >>> M = Model(ob={"x": 2})
        >>> assert M(Assertion.blank(x, x)).array.all()
        >>> assert not M(Denial.blank(x.negative(), x.negative())).array.any()
        """
        return cls.spiders(1, 0, dom) >> cls.spiders(0, 1, cod)

    def conjunction(self, other: Diagram) -> Diagram:
        """
        The juxtaposition of two parallel relations in their region: copy,
        then both, then co-copy, their intersection in the white region and
        their union in the black one.

        >>> x = Ty("x")
        >>> R, S = Box("R", x, x), Box("S", x, x)
        >>> assert R.conjunction(S) == R & S
        """
        return self.spiders(1, 2, self.dom) >> self @ other\
            >> self.spiders(2, 1, self.cod)


for law in ("str_transparency", "yanking", "scalar_sliding"):
    setattr(Diagram, law, getattr(Diagram, law).modulo(Diagram.up_to))


@Diagram.extend
class Equation(frobenius.Equation):
    """
    The equation of beta diagrams, compared up to the hypergraphs of its
    terms with their colours forgotten, see :meth:`Diagram.uncoloured`: a
    hypergraph has no coloured wire, and the colours of a term are those of
    its boundary, each cut swapping them.

    >>> x = Ty("x")
    >>> R = Box("R", x, x)
    >>> assert Equation(R @ x >> x @ R, x @ R >> R @ x)
    >>> assert not Equation(~R, R)
    """
    up_to = staticmethod(Diagram.up_to)


@category
class Assertion(alpha.Assertion, Diagram):
    """
    The sheet of assertion of beta graphs, see :class:`alpha.Assertion`,
    where a line of identity extends into a cut, see :meth:`extension`.

    >>> x = Ty("x")
    >>> assert Box("R", x, x).region is Assertion
    """
    ob = AssertionTy

    @axiom
    def extension[A: Obj[C0]](
            cls, f: Hom[C1, A, Unit[C0]], g: Hom[C1, A, Unit[C0]]
    ) -> Inequation[Hom[C1, Unit[C0], Unit[C0]]]:
        """
        A line of identity extends into a cut beside it: ``∃x f(x)`` and
        ``¬∃y g(y)`` entail ``∃x (f(x) ∧ ¬g(x))``, see :class:`Extend`,
        compared as :meth:`alpha.Assertion.erasure` is.
        """
        line = cls.spiders(0, 1, f.dom)
        return Inequation(
            (line >> f) @ ~(line >> g), line >> f.conjunction(~g),
            up_to=Model.reading)

    extension = extension.weaken(fuel=1)


@category
class Denial(alpha.Denial, Diagram):
    """
    The region inside an odd number of cuts of beta graphs, see
    :class:`alpha.Denial`, its generators those of :class:`Assertion` on
    black wires.

    >>> x = Ty("x")
    >>> assert Box("R", x, x).negative().region is Denial
    >>> assert Denial.Spider(1, 2, DenialTy("x")) == copy.negative()
    """
    ob = DenialTy


Diagram.Assertion, Diagram.Denial = Assertion, Denial


class Extend(Inference):
    """
    The extension of a line of identity into the cut beside it, from
    ``∃x d(x) ∧ ¬∃y h(y)`` to ``∃x (d(x) ∧ ¬h(x))``: the instance of
    :meth:`Assertion.extension`, sound in every model, see :class:`Model`.

    Parameters:
        diagram : The predicate ``d`` on the line, from its wire to nothing.
        target : The predicate ``h`` in the cut, from the same wire.

    >>> from itertools import product
    >>> x = Ty("x")
    >>> D = Box("D", x, Ty())
    >>> step = Extend(Spider(1, 0, x), D)
    >>> print(step.caption, "|", step.dom.to_formula())
    Extend | x.exists(lambda x0: ~x.exists(lambda x1: D(x1)))
    >>> print(step.cod.to_formula())
    x.exists(lambda x0: ~D(x0))
    >>> for n in (1, 2):
    ...     for bits in product((0, 1), repeat=n):
    ...         M = Model(ob={"x": n}, ar={"D": list(bits)})
    ...         assert M(step.dom).array <= M(step.cod).array
    """
    serialised_attrs = ("diagram", "target", "*", "is_dagger")

    def __init__(self, diagram: Diagram, target: Diagram, *,
                 is_dagger=False):
        self.diagram, self.target = diagram, target
        self.instantiate(diagram.ar.Assertion.extension, diagram, target,
                         name=f"Extend({diagram}, {target})",
                         is_dagger=is_dagger)

    def __repr__(self):
        return f"beta.Extend({self.diagram!r}, {self.target!r}"\
            + (", is_dagger=True)" if self.is_dagger else ")")

    def dagger(self) -> Extend:
        return type(self)(
            self.diagram, self.target, is_dagger=not self.is_dagger)


@Diagram.extend
class Box(frobenius.Box, Diagram):
    """
    A beta box is a relation symbol, globular: its colour its region's. A
    relation need be neither total nor a function, so a box is neither
    deterministic nor affine unless it says so.

    >>> x = Ty("x")
    >>> assert not Box("R", x, x).is_deterministic
    >>> assert not Box("R", x, x).is_affine
    """
    # pylint: disable-next=too-many-arguments  # declares two flags
    def __init__(self, name: str, dom, cod, *, is_deterministic=False,
                 is_affine=False, **params):
        super().__init__(name, dom, cod, is_deterministic=is_deterministic,
                         is_affine=is_affine, **params)


@Diagram.extend
class Spider(frobenius.Spider, Box):
    """
    A beta spider is a frobenius spider on a coloured wire.

    >>> x = Ty("x")
    >>> assert Spider(1, 2, x).negative().colour == alpha.black
    """


@Diagram.extend
class Cut(alpha.Diagram.Cut, Box):  # ty: ignore[inconsistent-mro]
    """
    A beta cut is an :class:`alpha.Cut` around a frobenius diagram.

    >>> x = Ty("x")
    >>> assert (~Box("R", x, x)).arg == Box("R", x, x).negative()
    >>> assert not (~Box("R", x, x)).is_deterministic
    """
    # pylint: disable-next=too-many-arguments  # declares two flags
    def __init__(self, arg, dom=None, cod=None, *, is_deterministic=False,
                 is_affine=False, **params):
        super().__init__(arg, dom=dom, cod=cod,
                         is_deterministic=is_deterministic,
                         is_affine=is_affine, **params)


Rewrite = rewrite.Rewrite[Assertion]
Ty, Box, Spider, Cut, Swap, Id = (  # ty: ignore[invalid-assignment]
    AssertionTy, Assertion.Box, Assertion.Spider, Assertion.Cut,
    Assertion.Swap, Assertion.id)

x = Ty("x")
""" The sort the axioms are stated on. """

unit = Ty.id(white)
""" The unit type of the white region. """

a, b, c, d = (Box(name, x, x) for name in "abcd")
""" The boxes the axioms are stated on. """

copy, discard = Spider(1, 2, x), Spider(1, 0, x)
merge, start = Spider(2, 1, x), Spider(0, 1, x)
swap = Swap(x, x)


def black_id(typ: monoidal.Ty) -> alpha.Diagram:
    """
    The black identity, the difference relation.

    >>> M = Model(ob={"x": 2})
    >>> M(black_id(x)).array.astype(int).tolist()
    [[0, 1], [1, 0]]
    """
    return ~Id(typ)


def complement(tensor: Tensor) -> Tensor:
    """
    The elementwise negation of a tensor of ``bool``.

    >>> M = Model(ob={"x": 2})
    >>> assert complement(M(Id(x))) == M(black_id(x))
    """
    return tensor.map(operator.not_, dtype=bool)


def linear_adjoint(diagram: alpha.Diagram) -> alpha.Diagram:
    """
    The linear adjoint of a relation, the complement of its converse.

    >>> assert linear_adjoint(a) == ~a[::-1]
    """
    return ~diagram[::-1]


class Model(alpha.Model, Testable):
    """
    A beta model is a model of the sort ``x`` of 1 to 3 elements, each box a
    relation, the axioms of NPR its laws.

    >>> M = Model(ob={"x": 2}, ar=dict.fromkeys("abcd", [1, 0, 1, 1]))
    >>> from discopy import peirce
    >>> assert eval(repr(M)) == M
    >>> assert Model.copy_naturality(M) and Model.linear_distributivity_left(M)
    """
    # pylint: disable=unused-argument  # a law quantifies over models
    diagram = Diagram

    @classmethod
    def strategy(cls, sizes: tuple[int, ...] = (1, 2, 3)):
        """
        Generate a model of the sort ``x`` of a size in ``sizes``, each of
        the boxes ``a``, ``b``, ``c``, ``d`` a relation of ``x``.

        >>> from hypothesis import find
        >>> M = find(Model.strategy(sizes=(2, )), lambda _: True)
        >>> assert M.ob == {"x": 2} and sorted(M.ar) == list("abcd")
        """
        from hypothesis import strategies as st

        def relations(n):
            relation = st.lists(st.booleans(), min_size=n * n, max_size=n * n)
            return st.fixed_dictionaries(
                dict.fromkeys("abcd", relation)).map(
                    lambda ar: cls(ob={"x": n}, ar=ar))
        return st.sampled_from(sizes).flatmap(relations)

    # Cartesian bicategory, white (Fig. 2).
    @axiom
    def copy_associativity(cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(
            model(copy >> x @ copy), model(copy >> copy @ x))

    @axiom
    def copy_unitality(cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(model(copy >> x @ discard), model(Id(x)))

    @axiom
    def copy_commutativity(cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(model(copy >> swap), model(copy))

    @axiom
    def merge_associativity(cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(
            model(x @ merge >> merge), model(merge @ x >> merge))

    @axiom
    def merge_unitality(cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(model(x @ start >> merge), model(Id(x)))

    @axiom
    def merge_commutativity(cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(model(swap >> merge), model(merge))

    @axiom
    def frobenius_law(cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(
            model(copy @ x >> x @ merge),
            model(x @ copy >> merge @ x))

    @axiom
    def speciality(cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(model(copy >> merge), model(Id(x)))

    @axiom
    def discard_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(start >> discard), model(Id(unit)))

    @axiom
    def copy_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(merge >> copy), model(Id(x @ x)))

    @axiom
    def discard_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x)), model(discard >> start))

    @axiom
    def copy_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x)), model(copy >> merge))

    @axiom
    def copy_naturality(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(c >> copy), model(copy >> c @ c))

    @axiom
    def discard_naturality(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(c >> discard), model(discard))

    # Cocartesian bicategory, black (Fig. 3): the white laws through a cut,
    # the order reversed, the adjunctions named after their left adjoints.
    # As in Fig. 2 and 3, redundant on purpose: speciality implies one side
    # of its adjunction, copy_unit in white and black_merge_counit in black.
    @axiom
    def black_copy_associativity(
            cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(
            model((~copy).relative_sum(black_id(x).par(~copy))),
            model((~copy).relative_sum((~copy).par(black_id(x)))))

    @axiom
    def black_copy_unitality(cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(
            model((~copy).relative_sum(black_id(x).par(~discard))),
            model(black_id(x)))

    @axiom
    def black_copy_commutativity(
            cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(
            model((~copy).relative_sum(~swap)), model(~copy))

    @axiom
    def black_merge_associativity(
            cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(
            model(black_id(x).par(~merge).relative_sum(~merge)),
            model((~merge).par(black_id(x)).relative_sum(~merge)))

    @axiom
    def black_merge_unitality(cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(
            model(black_id(x).par(~start).relative_sum(~merge)),
            model(black_id(x)))

    @axiom
    def black_merge_commutativity(
            cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(
            model((~swap).relative_sum(~merge)), model(~merge))

    @axiom
    def black_frobenius_law(cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(
            model((~copy).par(black_id(x)).relative_sum(
                black_id(x).par(~merge))),
            model(black_id(x).par(~copy).relative_sum(
                (~merge).par(black_id(x)))))

    @axiom
    def black_speciality(cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(
            model((~copy).relative_sum(~merge)),
            model(black_id(x)))

    @axiom
    def black_start_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model((~discard).relative_sum(~start)),
            model(black_id(x)))

    @axiom
    def black_merge_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model((~copy).relative_sum(~merge)),
            model(black_id(x)))

    @axiom
    def black_start_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(black_id(unit)),
            model((~start).relative_sum(~discard)))

    @axiom
    def black_merge_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(black_id(x).par(black_id(x))),
            model((~merge).relative_sum(~copy)))

    @axiom
    def black_copy_naturality(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model((~copy).relative_sum(c.par(c))),
            model(c.relative_sum(~copy)))

    @axiom
    def black_discard_naturality(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(~discard), model(c.relative_sum(~discard)))

    # Linear bicategory (Fig. 4).
    @axiom
    def linear_distributivity_left(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(a >> b.relative_sum(c)),
            model((a >> b).relative_sum(c)))

    @axiom
    def linear_distributivity_right(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(a.relative_sum(b) >> c),
            model(a.relative_sum(b >> c)))

    @axiom
    def swap_white_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x @ x)), model(swap.relative_sum(~swap)))

    @axiom
    def swap_white_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(~swap >> swap), model(black_id(x @ x)))

    @axiom
    def swap_black_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x @ x)), model((~swap).relative_sum(swap)))

    @axiom
    def swap_black_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(swap >> ~swap), model(black_id(x @ x)))

    @axiom
    def box_white_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(Id(x)),
            model(c.relative_sum(linear_adjoint(c))))

    @axiom
    def box_white_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(linear_adjoint(c) >> c), model(black_id(x)))

    @axiom
    def box_black_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(Id(x)),
            model((~c).relative_sum(linear_adjoint(~c))))

    @axiom
    def box_black_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(linear_adjoint(~c) >> ~c), model(black_id(x)))

    @axiom
    def white_par_identity(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x @ x)), model(Id(x).par(Id(x))))

    @axiom
    def black_tensor_identity(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(black_id(x) @ black_id(x)),
            model(black_id(x @ x)))

    @axiom
    def white_linear_strength_left(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(a.relative_sum(b) @ c.relative_sum(d)),
            model((a @ c).relative_sum(b.par(d))))

    @axiom
    def black_linear_strength_left(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(a.par(c) >> b @ d),
            model((a >> b).par(c >> d)))

    @axiom
    def white_linear_strength_right(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(a.relative_sum(b) @ c.relative_sum(d)),
            model(a.par(c).relative_sum(b @ d)))

    @axiom
    def black_linear_strength_right(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(a @ c >> b.par(d)),
            model((a >> b).par(c >> d)))

    # First order bicategory: linear adjunctions and Frobenius (Fig. 5).
    @axiom
    def copy_black_merge_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x)), model(copy.relative_sum(~merge)))

    @axiom
    def copy_black_merge_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(~merge >> copy), model(black_id(x @ x)))

    @axiom
    def discard_black_start_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x)), model(discard.relative_sum(~start)))

    @axiom
    def discard_black_start_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(~start >> discard), model(black_id(unit)))

    @axiom
    def black_copy_merge_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x)), model((~copy).relative_sum(merge)))

    @axiom
    def black_copy_merge_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(merge >> ~copy), model(black_id(x @ x)))

    @axiom
    def black_discard_start_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x)), model((~discard).relative_sum(start)))

    @axiom
    def black_discard_start_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(start >> ~discard), model(black_id(unit)))

    @axiom
    def merge_black_copy_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x @ x)), model(merge.relative_sum(~copy)))

    @axiom
    def merge_black_copy_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(~copy >> merge), model(black_id(x)))

    @axiom
    def start_black_discard_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(unit)), model(start.relative_sum(~discard)))

    @axiom
    def start_black_discard_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(~discard >> start), model(black_id(x)))

    @axiom
    def black_merge_copy_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x @ x)), model((~merge).relative_sum(copy)))

    @axiom
    def black_merge_copy_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(copy >> ~merge), model(black_id(x)))

    @axiom
    def black_start_discard_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(Id(unit)),
            model((~start).relative_sum(discard)))

    @axiom
    def black_start_discard_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(discard >> ~start), model(black_id(x)))

    @axiom
    def linear_frobenius_black_white(
            cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(
            model((~copy) @ x >> x @ merge),
            model(x @ copy >> (~merge) @ x))

    @axiom
    def linear_frobenius_white_black(
            cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(
            model(copy @ x >> x @ ~merge),
            model(x @ ~copy >> merge @ x))

    @axiom
    def black_linear_frobenius_white_black(
            cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(
            model(copy.par(black_id(x)).relative_sum(black_id(x).par(~merge))),
            model(black_id(x).par(~copy).relative_sum(merge.par(black_id(x)))))

    @axiom
    def black_linear_frobenius_black_white(
            cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(
            model((~copy).par(black_id(x)).relative_sum(
                black_id(x).par(merge))),
            model(black_id(x).par(copy).relative_sum(
                (~merge).par(black_id(x)))))

    # De Morgan through the cut.
    @axiom
    def double_cut(cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(model(~~c), model(c))

    @axiom
    def de_morgan(cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(model(~(a & b)), model(~a | ~b))

    @axiom
    def cut_complement(cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(model(~c), model(c.negative()))

    # Denial, the De Morgan dual: the negative an isomorphism of models.
    @axiom
    def negative_complement(cls, model: Self) -> testable.Equation[Tensor]:
        return testable.Equation(
            model((a >> b).negative()), complement(model(a >> b)))

    @axiom
    def denial_composition(cls, model: Self) -> testable.Equation[Tensor]:
        """ Black composition is the relative sum ``¬(¬R ; ¬S)``. """
        A, B = (model(box.negative()) for box in (a, b))
        return testable.Equation(
            model(a.negative() >> b.negative()),
            complement(complement(A) >> complement(B)))

    @axiom
    def denial_identity(cls, model: Self) -> testable.Equation[Tensor]:
        """ The black identity is inequality. """
        n = model.dim("x")
        return testable.Equation(
            model(Id(x).negative()),
            Tensor[bool](~numpy.eye(n, dtype=bool), Dim(n), Dim(n)))


globals().update({
    name: getattr(Assertion, name) for name in testable.factories(Assertion)
    if name not in globals() and isinstance(getattr(Assertion, name), type)})

export(__name__)
