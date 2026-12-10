"""
Peirce's alpha graphs: propositions as diagrams on the unit type, with two
colours of region, the page :data:`white` and the inside of an odd number of
cuts :data:`black`, see :cite:t:`BonchiEtAl24`.

A white region is :class:`~discopy.tensor.Tensor` of ``bool`` as it is: a box
is a relation, composition is ∃ over the middle wire and tensor is ∧. A black
region is the same structure conjugated by elementwise negation ¬: a black
box ``R`` is ¬R, black composition is the relative sum and black tensor is
∨. The two regions are two categories, :class:`Assertion` and
:class:`Denial`, each with its own types, :class:`AssertionTy` and
:class:`DenialTy`, so that the colour of a diagram is its type, and
:meth:`Diagram.negative` is the isomorphism between them that swaps the
colours, reversing entailment. A :class:`Cut` is a box of one category
around a diagram of the other, read as the identity on values, so that the
complement ``~d`` is the cut of the negative of ``d``, with the boundary of
``d``. :data:`Ty`, :data:`Box`, :data:`Cut` and :data:`Id` are those of the
sheet of assertion.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ty
    AssertionTy
    DenialTy
    Diagram
    Assertion
    Denial
    Box
    Cut
    Functor
    Model
    Inference
    DoubleCut
    Erase
    Insert
    Iterate

The connectives and :class:`~discopy.peirce.formula.Formula` are those of
:mod:`~discopy.peirce.formula`, imported here.

Example
-------
>>> p, q = Box("p"), Box("q")
>>> M = Model(ar={"p": True, "q": False})
>>> assert M(p & q) == M(p) @ M(q) and not M(p & q).array.any()
>>> assert M(p | q).array.all() and not M(~p).array.any()

The double cut is the identity in every model:

>>> from itertools import product
>>> for P, Q in product((False, True), repeat=2):
...     M = Model(ar={"p": P, "q": Q})
...     assert M(~~(p & ~q)) == M(p & ~q)

A white diagram is one of :class:`Assertion`, a black one of
:class:`Denial`, and they never compose:

>>> assert isinstance(p, Assertion) and isinstance(p.negative(), Denial)
>>> p >> p.negative()
Traceback (most recent call last):
...
TypeError: Expected peirce.alpha.Assertion, got peirce.alpha.Denial.Box \
instead.

An implication is Peirce's scroll: the formula ``p <= q`` is compiled to
``p`` beside the cut of ``q``, all inside a cut, see
:meth:`~discopy.peirce.formula.Formula.to_diagram`, which reads back as the
formula ``~(p & ~q)`` with :meth:`Diagram.to_formula`, equal in every model:

>>> from discopy.peirce.formula import Prop
>>> implication = Prop("p") <= Prop("q")
>>> scroll = implication.to_diagram()
>>> assert scroll == ~(p @ ~q)
>>> print(scroll.to_formula())
~(p & ~q)
>>> for P, Q in product((False, True), repeat=2):
...     M = Model(ar={"p": P, "q": Q})
...     assert implication.eval(M) == M(scroll) == scroll.to_formula().eval(M)
>>> scroll.draw(doctest="docs/_static/peirce/scroll.svg")

.. image:: /_static/peirce/scroll.svg
    :align: center

Proofs
------
Peirce's rules of inference are steps of :data:`Rewrite`, see
:class:`Inference`: the :class:`DoubleCut`, the :class:`Erase` of a graph in
the white region, the :class:`Insert` of one in the black and the
:class:`Iterate` of a graph into a cut beside it. Each step goes from a
diagram to one it entails in every model, its region read as the model reads
it. Modus ponens, ``p & (p <= q)`` entails ``q``, deiterates ``p`` out of the
scroll, eliminates the double cut around ``q`` and erases ``p``:

>>> proof = Iterate(p, ~q, is_dagger=True)\\
...     >> DoubleCut(q).whisker(left=p) >> Erase(p).whisker(right=q)
>>> print(proof.dom.to_formula(), "|", proof.cod.to_formula())
p & ~(p & ~q) | q
>>> for layer in proof.inside: print(layer.dom.to_formula())
p & ~(p & ~q)
p & ~~q
p & q
>>> for P, Q in product((False, True), repeat=2):
...     M = Model(ar={"p": P, "q": Q})
...     for layer in proof.inside:
...         assert M(layer.dom).array <= M(layer.cod).array
>>> _ = proof.to_gif(
...     timestep=800, doctest="docs/_static/peirce/modus-ponens.gif")

.. image:: /_static/peirce/modus-ponens.gif
    :align: center

A step happens inside a cut as it does outside, see
:meth:`~discopy.rewrite.Rewrite.bubble`, and the complement of a step is the
cut of its negative, the other way round:

>>> inside = DoubleCut(q.negative()).whisker(left=p.negative()).bubble()
>>> print(inside.dom.to_formula(), "|", inside.cod.to_formula())
~(p & ~~q) | ~(p & q)
>>> print((~Iterate(p, q)).dom.to_formula())
~(p & ~(p & q))
"""

from __future__ import annotations

import operator
import zlib
from copy import copy
from typing import Callable, Self

import numpy

from discopy import closed, monoidal, rewrite
from discopy.monoidal import Colour
from discopy.tensor import Dim, Tensor
from discopy.testable import Equation, Inequation, axiom, factories
from discopy.utils import (
    export, AxiomError, category, classproperty, factory_name)

white, black = Colour("white"), Colour("black")
""" The colours of the two regions, the page and the inside of a cut. """

NEGATIVE = {white: black, black: white}
""" The other colour of each region, which a cut changes to. """


def negative_wire(wire: monoidal.Wire) -> monoidal.Wire:
    """
    The wire with the colour on each side swapped, all else kept.

    >>> wire = monoidal.Wire("x", dom=white, cod=white)
    >>> assert negative_wire(wire).dom == black == negative_wire(wire).cod
    """
    result = copy(wire)
    dom, cod = wire.dom, wire.cod
    result.dom, result.cod = NEGATIVE[dom], NEGATIVE[cod]  # ty: ignore
    return result


class Region:
    """
    The colour of a region as the sort a law of its types quantifies over,
    the :data:`white` page, :class:`BlackRegion` for the other.

    >>> from hypothesis import find
    >>> assert find(Region.strategy(), lambda _: True) == white
    """
    colour = white

    @classmethod
    def strategy(cls):
        """ Generate the colour of the region. """
        from hypothesis import strategies as st

        return st.just(cls.colour)


class BlackRegion(Region):
    """
    The colour of the region inside an odd number of cuts, as a sort.

    >>> from hypothesis import find
    >>> assert find(BlackRegion.strategy(), lambda _: True) == black
    """
    colour = black


@category
class Ty(monoidal.Ty):
    """
    An alpha type is the empty type of a region: a proposition has no wires.
    The types of each region are a class of their own, :class:`AssertionTy`
    and :class:`DenialTy`, of one :attr:`colour`, which is that of the
    region.

    >>> assert AssertionTy().dom == white and DenialTy().dom == black
    >>> AssertionTy("x")
    Traceback (most recent call last):
    ...
    TypeError: An alpha type is the empty type of a region, got ('x',).
    """
    colour: Colour | None = None
    """ The colour of the region of the types of the class. """
    region = Region
    """ The colour of the region as a sort, see :meth:`typeparams`. """
    opposite: type[Ty]
    """ The types of the other region, see :meth:`negative`. """

    def __init__(self, *inside, dom=None, cod=None, **params):
        inside = tuple(params.pop("inside", inside))
        if inside:
            raise TypeError(
                f"An alpha type is the empty type of a region, got {inside}.")
        dom, cod = self.coloured(dom, cod)
        super().__init__(dom=dom, cod=cod, **params)

    @classmethod
    def coloured(cls, dom, cod) -> tuple[Colour, Colour]:
        """
        The colours of a type of the class, those of its region, else of
        ``dom`` and ``cod``, :data:`white` by default.

        >>> assert DenialTy.coloured(None, None) == (black, black)
        >>> DenialTy.coloured(white, None)
        Traceback (most recent call last):
        ...
        TypeError: A type of peirce.alpha.DenialTy is black, got white.
        """
        if cls.colour is None:
            dom = white if dom is None else dom
            return dom, dom if cod is None else cod
        for given in (dom, cod):
            if given is not None and given != cls.colour:
                raise TypeError(
                    f"A type of {factory_name(cls)} is {cls.colour.name}, "
                    f"got {given.name}.")
        return cls.colour, cls.colour

    def negative(self) -> Ty:
        """
        The type of the other region with the same wires, none for an alpha
        type.

        >>> assert AssertionTy().negative() == DenialTy()
        """
        return self.opposite()

    Box = None
    """ No wire is named, so there is no canonical instance of a law, see
    :meth:`~discopy.testable.Axiom.canonical`. """

    @classmethod
    def typeparams(cls) -> tuple[type, type]:
        """
        The objects of alpha types as a category are the colours of their
        regions, see :class:`Region`, but for its natural numbers, which
        have none.

        >>> assert Ty.typeparams() == (Region, Ty)
        """
        if issubclass(cls, monoidal.Nat):
            return monoidal.Ty.typeparams.__func__(cls)
        return cls.region, cls

    @classmethod
    def strategy(cls, dom=None, cod=None):
        """
        Generate the empty type of the region of the class, the types of a
        region of no colour being no category of their own.

        >>> from hypothesis import find
        >>> assert find(DenialTy.strategy(), lambda _: True) == DenialTy()
        """
        from hypothesis import strategies as st

        if cls.colour is None:
            raise NotImplementedError
        return st.just(cls.id(dom or cod or cls.colour))


@category
class AssertionTy(Ty):
    """
    The types of the sheet of assertion, the :data:`white` region.

    >>> assert AssertionTy() == AssertionTy.id(white)
    """
    colour = white


@category
class DenialTy(Ty):
    """
    The types of the region inside an odd number of cuts, :data:`black`.

    >>> assert DenialTy() == DenialTy.id(black)
    """
    colour, region = black, BlackRegion


AssertionTy.opposite, DenialTy.opposite = DenialTy, AssertionTy


@category
class Diagram(monoidal.Diagram):
    """
    An alpha diagram is a monoidal diagram on a region, :class:`Assertion`
    or :class:`Denial`, the dunders its connectives: ``&`` and ``|`` are ∧
    and ∨ in either region, the tensor ∧ in the white one and ∨ in the
    black. It is the class the two categories share, and no category of its
    own.

    >>> p, q = Box("p"), Box("q")
    >>> assert p & q == p @ q and p | q == ~(~p & ~q)
    >>> assert (~p).colour == p.colour == white and (~p).arg.colour == black
    >>> P, Q = p.negative(), q.negative()
    >>> assert P | Q == P @ Q and P & Q == ~(~P | ~Q)
    """
    ob = Ty

    @classmethod
    def generator_strategy(cls, *, dom=None, cod=None, **params):
        """
        Generate the boxes of a region and their cuts, nested at most twice.

        >>> from hypothesis import find
        >>> cut = find(Assertion.generator_strategy(),
        ...            lambda f: f.boxes[0].args)
        >>> assert cut.colour == white and cut.boxes[0].arg.colour == black
        """
        from hypothesis import strategies as st

        return st.recursive(
            super().generator_strategy(dom=dom, cod=cod, **params),
            lambda inner: inner.map(operator.invert), max_leaves=3)

    @classmethod
    def strategy(cls, **params):
        """
        Generate the diagrams of a region, those of :class:`Diagram` being
        of no region.

        >>> from hypothesis import find
        >>> assert find(Denial.strategy(), lambda d: d.boxes).colour == black
        """
        cls.ob.strategy()
        return super().strategy(**params)

    @classproperty
    # pylint: disable-next=no-self-argument  # a property of the class
    def other(cls) -> type[Diagram]:
        """
        The category of the other region, which :meth:`negative` and a
        :class:`Cut` go to.

        >>> assert Assertion.other is Denial and Denial.other is Assertion
        """
        return cls.Denial if issubclass(cls.ar, cls.Assertion)\
            else cls.Assertion

    @property
    def colour(self) -> Colour:
        """
        The colour of the region around the diagram.

        >>> assert Box("p").colour == white and (~Box("p")).arg.colour == black
        """
        return self.dom.dom

    @classmethod
    def negative_functor(cls) -> Functor:
        """
        The functor that swaps the colours of every region, from the category
        of ``cls`` to the :attr:`other`: an isomorphism, the box of each
        class sent to the box of that class in the other category, the
        negative of a cut the cut of the negative of its arg.

        >>> F = Assertion.negative_functor()
        >>> assert F(Ty()) == DenialTy() and F(Box("p")) == Denial.Box("p")
        >>> assert F(Box("p")).negative() == Box("p")
        """
        source, target = cls.ar, cls.ar.other

        def ar_map(box):
            changes = {"dom": functor(box.dom), "cod": functor(box.cod)}
            if isinstance(box, Diagram.Cut):
                changes["arg"] = box.arg.negative()
            return getattr(target, type(box).__name__).construct(
                box.fields(**changes))
        functor = source.Functor(
            lambda typ: typ.negative(), ar_map, dom=source, cod=target,
            colour_map=NEGATIVE)
        return functor

    def negative(self) -> Diagram:
        """
        The photographic negative: the same diagram with the colour of every
        region swapped, which denotes its complement.

        >>> p = Box("p")
        >>> assert p.negative().colour == black
        >>> assert p.negative().negative() == p
        """
        return self.negative_functor()(self)

    def bubble(self, *args, **params) -> Cut:
        """
        The :class:`Cut` of a diagram, a box of the :attr:`other` category.

        >>> p = Box("p").negative()
        >>> assert p.bubble() == Cut(p) == ~Box("p")
        """
        return self.other.Cut(self, *args, **params)

    def __invert__(self):
        """
        The complement ``~d``, the cut of the :meth:`negative` of ``d`` with
        the boundary of ``d``.

        >>> p = Box("p")
        >>> assert ~p == Cut(p.negative()) and (~p).colour == white
        """
        return self.negative().bubble(dom=self.dom, cod=self.cod)

    def conjunction(self, other: Diagram) -> Diagram:
        """
        The juxtaposition of two diagrams in their region, their tensor: ∧ in
        the white region and ∨ in the black one.

        >>> p, q = Box("p"), Box("q")
        >>> assert p.conjunction(q) == p @ q
        """
        return self @ other

    def __and__(self, other: Diagram) -> Diagram:
        """
        The conjunction, :meth:`conjunction` in the white region and
        ``~(~d | ~e)`` in the black one, so that a model reads it as ∧ in
        either.

        >>> p, q = Box("p").negative(), Box("q").negative()
        >>> M = Model(ar={"p": False, "q": True})
        >>> assert M(p & q) == M(p) @ M(q) and M(p).array.all()
        """
        if self.colour == black:
            return ~(~self | ~other)
        return self.conjunction(other)

    def __or__(self, other: Diagram) -> Diagram:
        """
        The disjunction, :meth:`conjunction` in the black region and
        ``~(~d & ~e)`` in the white one, so that a model reads it as ∨ in
        either.

        >>> p, q = Box("p"), Box("q")
        >>> M = Model(ar={"p": True, "q": True})
        >>> assert M(p | q).array.all()
        >>> assert not M(p.negative() | q.negative()).array.any()
        """
        if self.colour == black:
            return self.conjunction(other)
        return ~(~self & ~other)

    def relative_sum(self, other: Diagram) -> Diagram:
        """
        The relative sum, ∀ over the middle wire: ``~(~d >> ~e)`` in the
        white region, and the composition of the black one.

        >>> P, Q = Box("p").negative(), Box("q").negative()
        >>> assert P.relative_sum(Q) == P >> Q
        """
        if self.colour == black:
            return self >> other
        return ~(~self >> ~other)

    def par(self, other: Diagram) -> Diagram:
        """
        The product ∨ of two relations: ``~(~d @ ~e)`` in the white region,
        and the tensor of the black one.

        >>> P, Q = Box("p").negative(), Box("q").negative()
        >>> assert P.par(Q) == P @ Q
        """
        if self.colour == black:
            return self @ other
        return ~(~self @ ~other)

    @classmethod
    def blank(cls, dom: Ty, cod: Ty) -> Diagram:
        """
        The blank graph of a region from ``dom`` to ``cod``, with no box:
        true in the white region and false in the black, see :class:`Erase`
        and :class:`Insert`. An alpha type has no wire, so it is the
        identity.

        Parameters:
            dom : The domain.
            cod : The codomain, equal to the domain.

        >>> assert Assertion.blank(Ty(), Ty()) == Id(Ty())
        >>> assert not Model()(Denial.blank(DenialTy(), DenialTy())).array
        """
        if dom != cod:
            raise AxiomError(f"An alpha type has no wire, got {dom}, {cod}.")
        return cls.id(dom)

    def double_cut(self) -> rewrite.Rewrite | None:
        """
        The elimination of the first double cut of a diagram, the outermost
        first, as a rewrite of one :class:`DoubleCut`, ``None`` when there
        is none, see :meth:`eliminate_double_cuts`.

        >>> p, q = Box("p"), Box("q")
        >>> print(p.double_cut(), "|", (p @ ~~q).double_cut())
        None | p >> DoubleCut(q)
        """
        for i, layer in enumerate(self.inside):
            for k, box in enumerate(layer.boxes_or_types):
                found = box.double_cut()\
                    if isinstance(box, Diagram.Cut) else None
                if found is None:
                    continue
                hole = found.inside[0].context
                inside = layer.boxes_or_types
                context = self[:i] >> self.ar(
                    (type(layer)(*inside[:k], hole, *inside[k + 1:]), ),
                    layer.dom, layer.cod) >> self[i + 1:]
                result = self.Rewrite.Layer(context)
                return self.Rewrite((result, ), result.dom, result.cod)
        return None

    def eliminate_double_cuts(self) -> rewrite.Rewrite:
        """
        The rewrite that eliminates every double cut of a diagram, the
        outermost first, each with a :class:`DoubleCut`: a proof that it is
        equivalent to its codomain, with no double cut.

        >>> p, q = Box("p"), Box("q")
        >>> proof = (~~(p @ ~~~~q)).eliminate_double_cuts()
        >>> for layer in proof.inside: print(layer)
        DoubleCut(p >> ~~~~q)
        p >> DoubleCut(~~q)
        p >> DoubleCut(q)
        >>> assert proof.cod == p @ q
        """
        result = self.Rewrite.id(self)
        while (step := result.cod.double_cut()) is not None:
            result = result >> step
        return result

    def to_formula(self) -> Formula:
        """
        The formula of a diagram, see :meth:`Formula.from_diagram`, which a
        model reads as the diagram, see :meth:`Formula.to_diagram`.

        >>> p, q = Box("p"), Box("q")
        >>> print((p @ ~q).to_formula(), (~(p @ ~q)).to_formula())
        p & ~q ~(p & ~q)
        """
        return self.formula.from_diagram(self)

    @property
    def region(self) -> type[Assertion] | type[Denial]:
        """
        The category of the region around the diagram, :class:`Assertion`
        for the white sheet, :class:`Denial` inside an odd number of cuts:
        the category of the diagram.

        >>> p = Box("p")
        >>> assert p.region is Assertion and p.negative().region is Denial
        """
        return self.ar

    # Peirce's rules of inference, each the law of an :class:`Inference`.
    @axiom
    def double_negation(cls, d: Self) -> Equation[Self]:
        """ Two cuts with nothing between them vanish, see :class:`DoubleCut`.
        """
        return cls.Equation(~~d, d)

    @axiom
    def iteration(cls, d: Self, e: Self) -> Equation[Self]:
        """ A graph beside a cut may be copied into it, see :class:`Iterate`.
        """
        return cls.Equation(
            d.conjunction(~e), d.conjunction(~d.conjunction(e)))

    @axiom
    def idempotence(cls, d: Self) -> Equation[Self]:
        """ A graph may be copied in its own area, see :class:`Iterate`. """
        return cls.Equation(d, d.conjunction(d))

    # The photographic negative, a functor to the other region.
    @axiom
    def negative_composition(cls, f: Self) -> Equation:
        """ The negative preserves composition, e.g. of ``f`` and its dagger.
        """
        # pylint: disable-next=no-member  # other is a classproperty
        return cls.other.Equation(
            (f >> f[::-1]).negative(), f.negative() >> f[::-1].negative())

    @axiom
    def negative_tensor(cls, f: Self, g: Self) -> Equation:
        """ The negative preserves the tensor. """
        # pylint: disable-next=no-member  # other is a classproperty
        return cls.other.Equation(
            (f @ g).negative(), f.negative() @ g.negative())

    @axiom
    def negative_identity(cls, f: Self) -> Equation:
        """ The negative preserves identities. """
        identity = cls.id(f.dom).negative()
        # pylint: disable-next=no-member  # other is a classproperty
        return cls.other.Equation(identity, cls.other.id(f.dom.negative()))

    @axiom
    def negative_involution(cls, f: Self) -> Equation[Self]:
        """ The negative is its own inverse: an isomorphism. """
        return cls.Equation(f.negative().negative(), f)


for law in ("double_negation", "iteration", "idempotence"):
    setattr(Diagram, law, getattr(Diagram, law).failing(
        "a free diagram is no model: the law holds in every model, "
        "see beta.Model"))

for law in ("hypergraph_identity", "hypergraph_composition",
            "hypergraph_tensor", "hypergraph_section", "map_agreement"):
    setattr(Diagram, law, getattr(Diagram, law).inapplicable(
        "a hypergraph or a map is symmetric, it would lose the colour of "
        "a region"))


@category
class Assertion(Diagram):
    """
    The sheet of assertion, the category of white diagrams, on
    :class:`AssertionTy`, whose laws are read by a :class:`Model` as
    relations: a box ``R`` is ``R``, composition ∃ over the middle wire,
    the identity equality. A diagram there entails another when a model
    reads the first as a subset of the second, so that a graph may be
    erased, see :meth:`erasure`. :meth:`Diagram.negative` sends it to
    :class:`Denial`, the order reversed: the negative of an instance ``d <=
    e`` here is ``e' <= d'`` there, see :meth:`Inference.negative`.

    >>> p = Box("p")
    >>> step = Assertion.erasure.instance(p)
    >>> print(step.name, "|", step.dom, "|", step.cod.to_formula())
    erasure | p | Top
    >>> assert isinstance(step, Assertion.Inequation)
    """
    ob = AssertionTy

    @axiom
    def erasure(cls, d: Self) -> Inequation[Self]:
        """
        A graph entails the blank graph, see :class:`Erase`, compared in
        :meth:`Model.reading` on terms of little fuel, since a model reads
        a wide permutation as a dense array.
        """
        return Inequation(d, d.blank(d.dom, d.cod), up_to=Model.reading)

    erasure = erasure.weaken(fuel=1)


@category
class Denial(Diagram):
    """
    The region inside an odd number of cuts, the category of black
    diagrams, on :class:`DenialTy`, read by a :class:`Model` as the De Morgan
    dual of relations: a box ``R`` is ¬R, composition the relative sum ⋆,
    ``R ⋆ S = ¬(¬R ; ¬S)``, the identity inequality. The blank graph entails
    any graph there, see :meth:`insertion`, being the negative of an
    :class:`Assertion`, where the blank graph is entailed by any.

    >>> p = Box("p").negative()
    >>> step = Denial.insertion.instance(p)
    >>> print(step.name, "|", step.dom.to_formula(), "|", step.cod)
    insertion | ~Top | p
    """
    ob = DenialTy

    @axiom
    def insertion(cls, d: Self) -> Inequation[Self]:
        """
        The blank graph entails any graph, see :class:`Insert`, compared as
        :meth:`Assertion.erasure` is.
        """
        return Inequation(d.blank(d.dom, d.cod), d, up_to=Model.reading)

    insertion = insertion.weaken(fuel=1)


Diagram.Assertion, Diagram.Denial = Assertion, Denial


@Diagram.extend
class Box(monoidal.Box, Diagram):
    """
    An alpha box is a proposition, a box on the unit type of its region.

    >>> assert Box("p").dom == Box("p").cod == AssertionTy()
    >>> assert Denial.Box("p").dom == DenialTy()
    """
    def __init__(self, name: str, dom=None, cod=None, **params):
        dom = self.ob() if dom is None else dom
        cod = dom if cod is None else cod
        super().__init__(name, dom, cod, **params)


@Diagram.factory
class Cut(Box):
    """
    A cut is a box of a region around a diagram of the :attr:`other`
    region, its boundary the :meth:`Diagram.negative` of that of the diagram
    by default: :data:`Cut` from a diagram of :class:`Denial` to one of
    :class:`Assertion`, ``Denial.Cut`` the other way round. A model reads it
    as the identity, the negation being in how it reads the region inside,
    see :class:`Model`, so that the cut of the negative of a diagram is its
    complement, which commutes with the converse: the dagger of a cut is the
    cut of the dagger. It is no functor box, the negation preserving neither
    identities nor composition.

    >>> p = Box("p").negative()
    >>> assert Cut(p).colour == white and Cut(p).arg.colour == black
    >>> assert Cut(p).dagger() == Cut(p.dagger())
    >>> print(Cut(p), Cut(Cut(p).negative()))
    ~p ~~p
    >>> Cut(Box("p"))
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: A cut of peirce.alpha.Assertion holds a \
diagram of peirce.alpha.Denial, got one of peirce.alpha.Assertion.
    """
    serialised_attrs = classproperty(lambda cls: ("arg", ) + tuple(
        attr for attr in cls.ar.Box.serialised_attrs
        if attr not in ("*", "args", "method", "is_dagger")))

    def __init__(self, arg: Diagram, dom=None, cod=None, name="", **params):
        # pylint: disable-next=isinstance-second-argument-not-valid-type
        if not isinstance(arg, self.other):  # a classproperty
            raise AxiomError(
                f"A cut of {factory_name(self.ar)} holds a diagram of "
                f"{factory_name(self.other)}, got one of "
                f"{factory_name(arg.ar)}.")
        dom = arg.dom.negative() if dom is None else dom
        cod = arg.cod.negative() if cod is None else cod
        if params.pop("method", "bubble") != "bubble":
            raise ValueError("A cut is a bubble, its method is 'bubble'.")
        if params.pop("is_dagger", False):
            raise ValueError(
                "A cut commutes with the dagger: take the cut of the dagger.")
        super().__init__(name, dom, cod, args=(arg, ), **params)

    @property
    def is_complement(self) -> bool:
        """
        Whether the cut is the complement ``~d`` of a diagram ``d``, i.e. it
        has the boundary of ``d``, no name and no data.

        >>> assert (~Box("p")).is_complement
        >>> assert not Cut(Box("p").negative(), name="c").is_complement
        """
        boundary = self.arg.dom.negative(), self.arg.cod.negative()
        return (self.dom, self.cod) == boundary and not self.name\
            and self.data is None and not getattr(self, "z", 0)

    def rebuild(self, **changes) -> Cut:
        """
        The cut with some fields changed, its one arg given as ``arg`` or as
        the ``args`` of a bubble.

        >>> p, q = Box("p").negative(), Box("q").negative()
        >>> assert Cut(p).rebuild(args=(q, )) == Cut(q)
        """
        if "args" in changes:
            changes["arg"], = changes.pop("args")
        return super().rebuild(**changes)

    def double_cut(self) -> rewrite.Rewrite | None:
        """
        The elimination of this double cut, else of the first double cut
        inside it, see :meth:`Diagram.double_cut`, drawn inside this cut.

        >>> p = Box("p")
        >>> print((~p).double_cut(), "|", (~~p).double_cut())
        None | DoubleCut(p)
        >>> print((~~~p).double_cut(), "|", (~(p @ ~~p)).double_cut())
        DoubleCut(~p) | ~(p >> DoubleCut(p))
        >>> named = Cut((p @ ~~p).negative(), name="c")
        >>> assert named.double_cut().cod == Cut((p @ p).negative(), name="c")
        """
        inner = self.arg
        box = inner.boxes[0] if len(inner.boxes) == 1 else None
        if isinstance(box, Diagram.Cut) and box == inner and box.is_complement\
                and DoubleCut(box.arg).dom == self:
            return DoubleCut(box.arg)
        found = inner.double_cut()
        fields = {attr: getattr(self, attr)
                  for attr in ("dom", "cod", "name", "data")}
        return None if found is None else found.bubble(**fields)

    def dagger(self) -> Cut:
        """
        The cut of the dagger of the arg, as complement and converse commute.

        >>> p = Box("p").negative()
        >>> assert Cut(p).dagger() == Cut(p.dagger()) and not Cut(p).is_dagger
        """
        return self.rebuild(
            arg=self.arg.dagger(), dom=self.cod, cod=self.dom)

    def __str__(self):
        if not self.is_complement:
            return super().__str__()
        inside = str(self.arg.negative())
        return "~" + (inside if " " not in inside else f"({inside})")

    def atoms(self) -> list:
        """
        The atoms of the diagram the cut prints the complement of, those of
        its arg in the other colour, when it is a complement.

        >>> p = Box("p")
        >>> assert (~p).atoms() == p.atoms()
        """
        if not self.is_complement:
            return super().atoms()
        return self.arg.negative().atoms()


class Inference[category](rewrite.Inequation):
    """
    An inference of Peirce's, a step of the rewrites of the ``category`` of
    its diagram, an alpha or a beta :class:`Diagram`.

    An inference is sound in the region of its diagrams: ``M(r.dom) <=
    M(r.cod)`` in every :class:`Model` ``M``, which reads a black diagram as
    the complement of its image, e.g. the blank black region as false. Every
    context is monotone in that reading, a cut too, since ``M(Cut(d)) ==
    M(d)``: a rewrite inside a cut, see
    :meth:`~discopy.rewrite.Rewrite.bubble`, is as sound as it is outside.
    Each one is the instance of a law of :class:`Diagram` or of its region,
    :class:`Assertion` or :class:`Denial`, see
    :class:`~discopy.rewrite.Inequation`, which
    :class:`beta.Model <discopy.peirce.beta.Model>`
    checks. It is the :meth:`negative` that reverses an inference, so that the
    complement ``~r`` of an inference ``r`` from ``d`` to ``e`` goes from
    ``~e`` to ``~d``, the cut of its negative.

    >>> p = Box("p")
    >>> step = ~Erase(p)
    >>> print(step, "|", step.dom.to_formula(), "|", step.cod.to_formula())
    ~Insert(p) | ~Top | ~p
    >>> assert not Model(ar={"p": False})(step.dom).array
    """
    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """
        The inequations of the category, of which an inference is one, an
        equivalence being an equation too, e.g. :class:`DoubleCut`.

        >>> assert Inference.levels(Diagram) == (Diagram.Inequation, )
        >>> assert isinstance(DoubleCut(Box("p")), Diagram.Equation)
        """
        return (C.Equation[C], ) if issubclass(cls, Equation)\
            else (C.Inequation, )

    __str__, to_tree = rewrite.Step.__str__, rewrite.Step.to_tree

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ The category of the diagram, the first argument. """
        return (args[0] if args else kwargs["diagram"]).ar

    def negative(self) -> Inference:
        """
        The inference on the negatives of its diagrams, the other way round.

        >>> p = Box("p")
        >>> assert Erase(p).negative() == Insert(p.negative())
        """
        raise NotImplementedError

    def __invert__(self) -> rewrite.Rewrite:
        return self.negative().bubble()


class DoubleCut(Inference, rewrite.Equation):
    """
    The elimination of a double cut, from ``~~d`` to ``d``, or its
    introduction when ``is_dagger``: an equivalence in either region, on a
    diagram with any boundary.

    Parameters:
        diagram : The diagram ``d`` inside the double cut.
        is_dagger : Whether to introduce the double cut instead.

    >>> p = Box("p")
    >>> step = DoubleCut(p)
    >>> print(step, "|", step.dom, "|", step.cod)
    DoubleCut(p) | ~~p | p
    >>> assert step.dagger() == DoubleCut(p, is_dagger=True)
    >>> assert step.negative() == DoubleCut(p.negative()).dagger()
    """
    serialised_attrs = ("diagram", "*", "is_dagger")

    def __init__(self, diagram: Diagram, *, is_dagger=False):
        self.diagram = diagram
        self.instantiate(diagram.ar.double_negation, diagram,
                         name=f"DoubleCut({diagram})", is_dagger=is_dagger)

    def __repr__(self):
        return factory_name(type(self)) + f"({self.diagram!r}"\
            + (", is_dagger=True)" if self.is_dagger else ")")

    def dagger(self) -> DoubleCut:
        return type(self)(self.diagram, is_dagger=not self.is_dagger)

    def negative(self) -> DoubleCut:
        return DoubleCut(
            self.diagram.negative(), is_dagger=not self.is_dagger)


class Erase(Inference):
    """
    The erasure of a diagram on the sheet of assertion, to the blank graph
    with its boundary, see :meth:`Diagram.blank`: the instance of
    :meth:`Assertion.erasure`, and whiskered it erases one of two graphs side
    by side. Its dagger, from the blank graph back to the diagram, is the
    reversed inequation, read with ``>=``.

    Parameters:
        diagram : The diagram to erase, in the white region.
        is_dagger : Whether to read it backwards.

    >>> p, q = Box("p"), Box("q")
    >>> step = Erase(q).whisker(left=p)
    >>> print(step, "|", step.dom.to_formula(), "|", step.cod.to_formula())
    p >> Erase(q) | p & q | p
    >>> print(Erase(p).dagger().symbols, Erase(p).dagger().cod)
    ('>=',) p
    >>> Erase(p.negative())
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: Erase in the white region, insert in the black.
    """
    serialised_attrs = ("diagram", "*", "is_dagger")

    def __init__(self, diagram: Diagram, *, is_dagger=False):
        if diagram.region is not diagram.ar.Assertion:
            raise AxiomError(
                "Erase in the white region, insert in the black.")
        self.diagram = diagram
        self.instantiate(diagram.region.erasure, diagram,
                         name=f"Erase({diagram})", is_dagger=is_dagger)

    def __repr__(self):
        return factory_name(type(self)) + f"({self.diagram!r}"\
            + (", is_dagger=True)" if self.is_dagger else ")")

    def dagger(self) -> Erase:
        return type(self)(self.diagram, is_dagger=not self.is_dagger)

    def negative(self) -> Insert:
        return Insert(self.diagram.negative(), is_dagger=self.is_dagger)


class Insert(Inference):
    """
    The insertion of a diagram in the black region, from the blank graph
    with its boundary, see :meth:`Diagram.blank`: the instance of
    :meth:`Denial.insertion`, the negative of an :class:`Erase`.

    Parameters:
        diagram : The diagram to insert, in the black region.
        is_dagger : Whether to read it backwards.

    >>> p, q = Box("p"), Box("q")
    >>> step = ~Erase(q)
    >>> print(step, "|", step.dom.to_formula(), "|", step.cod.to_formula())
    ~Insert(q) | ~Top | ~q
    >>> Insert(p)
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: Insert in the black region, erase in the white.
    """
    serialised_attrs = ("diagram", "*", "is_dagger")

    def __init__(self, diagram: Diagram, *, is_dagger=False):
        if diagram.region is not diagram.ar.Denial:
            raise AxiomError(
                "Insert in the black region, erase in the white.")
        self.diagram = diagram
        self.instantiate(diagram.region.insertion, diagram,
                         name=f"Insert({diagram.negative()})",
                         is_dagger=is_dagger)

    def __repr__(self):
        return factory_name(type(self)) + f"({self.diagram!r}"\
            + (", is_dagger=True)" if self.is_dagger else ")")

    def dagger(self) -> Insert:
        return type(self)(self.diagram, is_dagger=not self.is_dagger)

    def negative(self) -> Erase:
        return Erase(self.diagram.negative(), is_dagger=self.is_dagger)


class Iterate(Inference, rewrite.Equation):
    """
    The iteration of a diagram ``d`` into the cut ``~e`` beside it, from
    ``d & ~e`` to ``d & ~(d & e)``, or into its own area, from ``d`` to
    ``d & d``, when there is no ``target``, or its deiteration when
    ``is_dagger``: an equivalence in either region, ``&`` being the
    juxtaposition of the region, see :meth:`Diagram.conjunction`. Deeper cuts
    are reached by iterating again from the copy, then deiterating it.

    Parameters:
        diagram : The diagram ``d`` to iterate.
        target : The diagram ``e`` whose complement it is iterated into, if
            any.
        is_dagger : Whether to deiterate instead.

    >>> p, q = Box("p"), Box("q")
    >>> step = Iterate(p, q)
    >>> print(step, "|", step.dom.to_formula(), "|", step.cod.to_formula())
    Iterate(p, q) | p & ~q | p & ~(p & q)
    >>> assert step.negative() == Iterate(
    ...     p.negative(), q.negative(), is_dagger=True)
    >>> print(step.caption, step.dagger().caption)
    Iterate Deiterate
    >>> print(Iterate(~p).cod.to_formula())
    ~p & ~p
    """
    serialised_attrs = ("diagram", "target", "*", "is_dagger")

    def __init__(self, diagram: Diagram, target: Diagram | None = None, *,
                 is_dagger=False):
        self.diagram, self.target = diagram, target
        statement, args = (diagram.ar.idempotence, (diagram, ))\
            if target is None else (diagram.ar.iteration, (diagram, target))
        self.instantiate(
            statement, *args, is_dagger=is_dagger,
            name="Iterate(" + ", ".join(map(str, args)) + ")")

    def __repr__(self):
        target = "" if self.target is None else f", {self.target!r}"
        return factory_name(type(self)) + f"({self.diagram!r}{target}"\
            + (", is_dagger=True)" if self.is_dagger else ")")

    @property
    def caption(self) -> str:
        """
        Deiterate when reversed, else Iterate.

        >>> print(Iterate(Box("p")).dagger().caption)
        Deiterate
        """
        return "Deiterate" if self.is_dagger else "Iterate"

    def dagger(self) -> Iterate:
        return type(self)(
            self.diagram, self.target, is_dagger=not self.is_dagger)

    def negative(self) -> Iterate:
        target = None if self.target is None else self.target.negative()
        return Iterate(
            self.diagram.negative(), target, is_dagger=not self.is_dagger)


@Diagram.extend
class Functor(monoidal.Functor):
    """
    An alpha functor is a monoidal functor on the diagrams of a region,
    which sends a :class:`Cut` where its ``ar_map`` does, the diagram inside
    being of the other region: e.g. :meth:`Diagram.negative`, or a
    :class:`Model`, which negates its image.

    >>> F = Model(ar={"p": True}).functor()
    >>> assert not F(~Box("p")).array.any()
    """
    dom = cod = Diagram

    def __call__(self, other):
        if isinstance(other, Diagram.Cut):
            return self.image(other)
        return super().__call__(other)


class Model:
    """
    A model sends each wire to a finite set, by its name, and each box to a
    relation, its truth values as a Boolean array: a box and its
    :meth:`Diagram.negative` share their name, and so their relation.

    A model reads a diagram of :class:`Assertion` as relations and one of
    :class:`Denial` as their De Morgan dual: a black box ``R`` is ¬R, black
    composition the relative sum and the black identity inequality. A cut
    is the identity on values: the cut of a black diagram is read as the
    black diagram is. It is computed with the functor :meth:`functor`
    gives, which forgets the colours and negates each cut, negated once more
    when the diagram is black.

    Parameters:
        ob : The size of the set of each wire, by name.
        ar : The truth values of each box, by name.

    >>> p = Box("p")
    >>> M = Model(ar={"p": True})
    >>> assert M(p).array.all() and not M(p.negative()).array.any()
    >>> from discopy import peirce
    >>> assert eval(repr(M)) == M
    """
    def __init__(self, ob: dict | None = None, ar: dict | None = None):
        self.ob, self.ar = dict(ob or {}), dict(ar or {})

    def __eq__(self, other):
        """
        Two models are equal when they send each name to the same size and
        the same truth values, in whatever order they were given.

        >>> assert Model(ar={"p": 1, "q": 0}) == Model(ar={"q": 0, "p": 1})
        >>> assert Model(ar={"p": [1]}) == Model(ar={"p": 1})
        """
        def values(mapping):
            return sorted(
                (key, numpy.asarray(value).reshape(-1).tolist())
                for key, value in mapping.items())
        return type(self) is type(other) and all(
            values(getattr(self, attr)) == values(getattr(other, attr))
            for attr in ("ob", "ar"))

    __hash__ = None

    def __repr__(self):
        return f"{factory_name(type(self))}(ob={self.ob!r}, ar={self.ar!r})"

    diagram: type[Diagram]
    """ The category of diagrams the model interprets, by default. """

    def functor(self, dom: type[Diagram] | None = None) -> monoidal.Functor:
        """
        The functor from the diagrams ``dom`` of both regions into
        :class:`~discopy.tensor.Tensor` of ``bool`` this model gives, which
        forgets the colour of the region around a diagram, a cut the
        negation of the image of its arg.

        >>> M = Model(ar={"p": True})
        >>> assert M.functor()(Box("p").negative()).array.all()
        """
        dom = self.diagram if dom is None else dom

        def ob_map(typ):
            return Dim(*(self.dim(wire.name) for wire in typ.inside))

        def ar_map(box):
            if isinstance(box, Diagram.Cut):
                result = self.functor(box.arg.ar)(box.arg).map(
                    operator.not_, dtype=bool)
                for _ in range(abs(getattr(box, "z", 0))):
                    result = result.r if box.z > 0 else result.l
                return result
            return Tensor[bool](self.array(box), *map(
                functor, (box.dom, box.cod)))

        functor = dom.Functor(
            ob_map, ar_map, dom=dom, cod=Tensor[bool],
            colour_map=lambda _: None)
        return functor

    def dim(self, name: str) -> int:
        """
        The size of the set of a wire, by name: 2 for ``"Prop"``, the truth
        values, else the one given in :attr:`ob`, and ``n ** m`` for the
        name ``"(X >> Y)"`` of the functions from a set of size ``m`` to one
        of size ``n``, e.g. the subsets of ``X`` for ``"(X >> Prop)"``, see
        :meth:`Formula.to_diagram`.

        >>> M = Model(ob={"X": 3})
        >>> assert M.dim("X") == 3 and M.dim("((X >> Prop) >> Prop)") == 256
        """
        if name == "Prop":
            return 2
        if name in self.ob:
            return self.ob[name]
        depth = 0
        for i, char in enumerate(name):
            depth += {"(": 1, ")": -1}.get(char, 0)
            if depth == 1 and name.startswith(" >> ", i):
                exponent, base = name[1:i], name[i + 4:-1]
                return self.dim(base) ** self.dim(exponent)
        raise KeyError(name)

    def tabulate(self, typ: closed.markov.Ty, function: Callable) -> int:
        """
        The value of a function of a sort ``typ = T >> U``, given as a
        Python ``function`` on the values of ``T``: the number written
        ``function(0) function(1) ...`` in base the size of ``U``, see
        :meth:`apply`.

        >>> M = Model(ob={"X": 3})
        >>> X = Sort("X")
        >>> assert M.tabulate(X >> Prop, lambda a: a != 1) == 0b101
        """
        size, base = (self.dim(str(t)) for t in (typ.exponent, typ.base))
        return sum(function(a) * base ** (size - 1 - a) for a in range(size))

    def apply(self, value: int, argument: int, typ: closed.markov.Ty) -> int:
        """
        The value of a function of a sort ``typ = T >> U`` on an argument,
        the digit of its value at that argument, see :meth:`tabulate`.

        >>> M = Model(ob={"X": 3})
        >>> X = Sort("X")
        >>> assert [M.apply(5, a, X >> Prop) for a in range(3)] == [1, 0, 1]
        """
        size, base = (self.dim(str(t)) for t in (typ.exponent, typ.base))
        return value // base ** (size - 1 - argument) % base

    def array(self, box: Diagram) -> list | numpy.ndarray:
        """
        The truth values of a box, by name: the one given in :attr:`ar`,
        else that of the box ``Ev`` from ``(X >> Y) @ X`` to ``Y``, which
        evaluates a function, and of ``In`` from ``(X >> Prop) @ X`` to the
        unit, which is membership, see :meth:`Formula.to_diagram`.

        >>> from discopy.peirce import beta
        >>> F, x = beta.Ty("(X >> Prop)"), beta.Ty("X")
        >>> In = beta.Box("In", F @ x, beta.unit)
        >>> M = Model(ob={"X": 2})
        >>> numpy.asarray(M.array(In)).astype(int).tolist()
        [[0, 0], [0, 1], [1, 0], [1, 1]]
        """
        if box.name in self.ar:
            return self.ar[box.name]
        if box.name not in ("Ev", "In"):
            raise KeyError(box.name)
        function, *argument = (self.dim(w.name) for w in box.dom.inside)
        base = self.dim(box.cod.inside[0].name) if box.cod.inside else 2
        size = argument[0] if argument else 1
        digits = numpy.array([[
            f // base ** (size - 1 - a) % base for a in range(size)]
            for f in range(function)])
        if box.name == "In":
            return digits.reshape(function, *argument) == 1
        return digits[:, :, None] == numpy.arange(base)

    @staticmethod
    def reading(diagram: Diagram) -> Tensor:
        """
        The reading of a diagram in a model where every wire has two
        elements and every box, inside a cut or not, truth values drawn
        from a generator seeded by its name: two diagrams with the same
        boxes are read in the same model, so that the entailments of the
        free categories, which have no order of their own, are compared by
        inclusion there, e.g. :meth:`Assertion.erasure`.

        >>> p = Box("p")
        >>> assert Model.reading(p) == Model.reading(~~p)
        >>> assert Model.reading(p & ~p) <= Model.reading(Id())
        """
        def boxes(term):
            for box in term.boxes:
                yield box
                for arg in getattr(box, "args", ()):
                    yield from boxes(arg)
        model = Model()
        for box in boxes(diagram):
            model.ob.update({w.name: 2 for w in (box.dom @ box.cod).inside})
            size = 2 ** len((box.dom @ box.cod).inside)
            model.ar[box.name] = numpy.random.default_rng(
                zlib.crc32(box.name.encode())).integers(2, size=size) == 1
        return model(diagram)

    def __call__(self, diagram: Diagram) -> Tensor:
        if not isinstance(diagram, (Assertion, Denial)):
            raise TypeError(
                "Expected a diagram of a region, "
                f"got {factory_name(diagram.ar)}.")
        result = self.functor(diagram.ar)(diagram)
        return result if isinstance(diagram, Assertion)\
            else result.map(operator.not_, dtype=bool)


Model.diagram = Diagram
Rewrite = rewrite.Rewrite[Assertion]
Ty, Box, Cut, Id = (  # ty: ignore[invalid-assignment]
    AssertionTy, Assertion.Box, Assertion.Cut, Assertion.id)

# pylint: disable-next=wrong-import-position,unused-import  # re-exported
from discopy.peirce.formula import (  # noqa: E402,F401  # re-exported
    Sort, Formula, Prop, Top, Bottom, Not, And, Or, Implies, Iff)

Diagram.formula = Formula

globals().update({
    name: getattr(Assertion, name) for name in factories(Assertion)
    if name not in globals() and isinstance(getattr(Assertion, name), type)})

export(__name__)
