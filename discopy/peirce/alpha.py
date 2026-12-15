"""
Peirce's alpha graphs: propositions as diagrams on the unit type, with two
colours of region, the page :data:`white` and the inside of an odd number of
cuts :data:`black`, see :cite:t:`BonchiEtAl24`.

A white region is :class:`~discopy.tensor.Tensor` of ``bool`` on the unit
type: there are no wires, a box ``p`` is a truth value, and both composition
and tensor are conjunction ∧. A black region is the same structure conjugated
by negation ¬: a black box ``p`` is ¬p, and both black composition and black
tensor are disjunction ∨. A :class:`Cut` is where the colour changes: the
diagram inside it is the :meth:`Diagram.negative` of the one outside, i.e.
the same with its colours swapped, so that the complement ``~d`` is the cut
of the negative of ``d``, with the boundary of ``d``.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ty
    Diagram
    Box
    Cut
    Functor
    Model
    Inference
    DoubleCut
    Erase
    Insert
    Iterate
    Formula
    Prop
    Connective

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        latex_name
        complement

.. autodata:: Top
.. autodata:: Bottom
.. autodata:: Not
.. autodata:: And
.. autodata:: Or
.. autodata:: Implies
.. autodata:: Iff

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

An implication is Peirce's scroll: the formula ``p <= q`` is compiled to
``p`` beside the cut of ``q``, all inside a cut, see
:meth:`Formula.to_diagram`, which reads back as the
formula ``~(p & ~q)`` with :meth:`Diagram.to_formula`, equal in every model:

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
...     >> p @ DoubleCut(q) >> Erase(p) @ q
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

>>> inside = (p.negative() @ DoubleCut(q.negative())).bubble()
>>> print(inside.dom.to_formula(), "|", inside.cod.to_formula())
~(p & ~~q) | ~(p & q)
>>> print((~Iterate(p, q)).dom.to_formula())
~(p & ~(p & q))
"""

from __future__ import annotations

import operator
from copy import copy
from functools import reduce

import numpy

from discopy import monoidal, rewrite
from discopy.matrix import Array
from discopy.monoidal import Colour
from discopy.drawing import Drawing
from discopy.tensor import Dim, Tensor
from discopy.abc import BubbleCategory
from discopy.testable import (
    Constructor, Hom, Homs, Obj, Serialisable, Sortable, Var, rule)
from discopy.utils import (
    export, AxiomError, category, classproperty, factory_key, factory_name,
    from_tree)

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
    The colours of the regions as the sort a law quantifies over, drawn as
    the :data:`white` page, the :data:`black` region being reached through
    cuts: an independent draw of each object of a law would mix colours.

    >>> from hypothesis import find
    >>> assert find(Region.strategy(), lambda _: True) == white
    """
    @staticmethod
    def strategy():
        """ Generate the colour of the page. """
        from hypothesis import strategies as st

        return st.just(white)


class Negative[X](Constructor):
    """
    The negative of a type in a signature, the type with the colour of
    every region swapped: ``Negative[A]`` is a type for a typechecker and
    the type itself once the variables are sampled, see
    :meth:`Diagram.negative_functor`.

    >>> assert Negative[Ty()] == Ty.id(black)
    >>> assert Negative[Negative[Ty()]] == Ty()
    """
    @staticmethod
    def form(x):
        return x.ar(*map(negative_wire, x.inside)) if x.inside\
            else x.id(NEGATIVE[x.dom])


class CutCategory[C0, C1: CutCategory](BubbleCategory[C0, C1]):
    """
    A category with cuts is a :class:`~discopy.abc.BubbleCategory` whose
    bubble changes the colour of its region: a morphism from ``dom`` to
    ``cod`` is the bubble of one from the :class:`Negative` of ``dom`` to
    that of ``cod``.

    >>> p = Box("p")
    >>> cut = Diagram.bubbling(p, dom=Ty.id(black), cod=Ty.id(black))
    >>> assert cut == Cut(p) and Diagram.bubbling.level is BubbleCategory
    """
    @rule
    def bubbling[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, Negative[A], Negative[B]], dom: Var[C0, A],
            cod: Var[C0, B], others: Homs[C1] = (), **label
    ) -> Hom[C1, A, B]:
        """ The cut rule: a bubble around a morphism of the other colour. """
        return f.bubble(*others, dom=dom, cod=cod, **cls.label(**label))


CutCategory.bubbling = CutCategory.bubbling.weaken(
    fuel=0, within=CutCategory)
"""
The cut of a box or of an identity: the variables of the other rules are
drawn in the colour of the page, so a derivation inside a cut would mix the
two colours.
"""


@category
class Ty(monoidal.Ty):
    """
    An alpha type is the empty type of a region, :data:`white` by default: a
    proposition has no wires.

    >>> assert Ty() == Ty.id(white) and Ty.id(black).dom == black
    >>> Ty("x")
    Traceback (most recent call last):
    ...
    TypeError: An alpha type is the empty type of a region, got ('x',).
    """
    def __init__(self, *inside, dom=None, cod=None, **params):
        inside = tuple(params.pop("inside", inside))
        if inside:
            raise TypeError(
                f"An alpha type is the empty type of a region, got {inside}.")
        dom = white if dom is None else dom
        super().__init__(dom=dom, cod=dom if cod is None else cod, **params)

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
        return Region, cls

    @classmethod
    def strategy(cls, dom=None, cod=None):
        """
        Generate the empty type of the page, or of the region ``dom`` or
        ``cod`` when given: one draw of a law shares its objects, so a law
        quantifies over the white region, the black one inside its cuts.

        >>> from hypothesis import find
        >>> assert find(Ty.strategy(dom=black), lambda _: True) == Ty.id(black)
        """
        from hypothesis import strategies as st

        return st.just(cls.id(dom or cod or white))


@category
class Diagram(monoidal.Diagram, CutCategory):
    """
    An alpha diagram is a monoidal diagram on regions coloured :data:`white`
    or :data:`black`, the dunders its connectives: ``&`` and ``|`` are ∧ and
    ∨ in either region, the tensor ∧ in the white one and ∨ in the black.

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
        >>> cut = find(Diagram.generator_strategy(), lambda f: f.boxes[0].args)
        >>> assert cut.colour == white and cut.boxes[0].arg.colour == black
        """
        from hypothesis import strategies as st

        return st.recursive(
            super().generator_strategy(dom=dom, cod=cod, **params),
            lambda inner: inner.map(operator.invert), max_leaves=3)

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
        The functor that swaps the colours of every region, from ``cls`` to
        itself, the category of diagrams ``cls`` is a box of.

        >>> F = Diagram.negative_functor()
        >>> assert F(Ty()) == Ty.id(black) and F(F(Box("p"))) == Box("p")
        """
        diagram = cls.ar

        def ob_map(typ):
            return typ.ar(*map(negative_wire, typ.inside))

        def ar_map(box):
            return box.rebuild(dom=functor(box.dom), cod=functor(box.cod))
        functor = diagram.Functor(
            ob_map, ar_map, dom=diagram, cod=diagram, colour_map=NEGATIVE)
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
        The :class:`Cut` of a diagram, the bubble of this category.

        >>> p = Box("p").negative()
        >>> assert p.bubble() == Cut(p) == ~Box("p")
        """
        return self.Cut(self, *args, **params)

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

        >>> assert Diagram.blank(Ty(), Ty()) == Id(Ty())
        >>> assert not Model()(Diagram.blank(*2 * (Ty.id(black), ))).array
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
                found = box.double_cut() if isinstance(box, Cut) else None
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


for law in ("hypergraph_identity", "hypergraph_composition",
            "hypergraph_tensor", "hypergraph_section", "map_agreement"):
    setattr(Diagram, law, getattr(Diagram, law).inapplicable(
        "a hypergraph or a map is symmetric, it would lose the colour of "
        "a region"))


@Diagram.extend
class Box(monoidal.Box, Diagram):
    """
    An alpha box is a proposition, a box on the unit type of its region,
    :data:`white` by default.

    >>> assert Box("p").dom == Box("p").cod == Diagram.ob.id(white)
    """
    def __init__(self, name: str, dom=None, cod=None, **params):
        dom = self.ob.id(white) if dom is None else dom
        cod = dom if cod is None else cod
        super().__init__(name, dom, cod, **params)


@Diagram.factory
class Cut(Box):
    """
    A cut is a bubble around a diagram of the other colour, its boundary the
    :meth:`Diagram.negative` of that of the diagram by default. The cut of a
    diagram denotes its complement, which commutes with the converse, so the
    dagger of a cut is the cut of the dagger.

    >>> p = Box("p").negative()
    >>> assert Cut(p).colour == white and Cut(p).arg.colour == black
    >>> assert Cut(p).dagger() == Cut(p.dagger())
    >>> print(Cut(p), Cut(Cut(p).negative()))
    ~p ~~p
    >>> Cut(Box("p"), dom=Box("p").dom)
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: A cut changes the colour of its region, \
got white inside white.
    """
    serialised_attrs = classproperty(lambda cls: ("arg", ) + tuple(
        attr for attr in cls.ar.Box.serialised_attrs
        if attr not in ("*", "args", "method", "is_dagger")))

    def __init__(self, arg: Diagram, dom=None, cod=None, name="", **params):
        negative = arg.negative_functor()
        dom = negative(arg.dom) if dom is None else dom
        cod = negative(arg.cod) if cod is None else cod
        if arg.colour in (dom.dom, cod.dom):
            raise AxiomError(
                "A cut changes the colour of its region, "
                f"got {arg.colour.name} inside {dom.dom.name}.")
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
        negative = self.negative_functor()
        return (self.dom, self.cod) == tuple(map(negative, (
            self.arg.dom, self.arg.cod))) and not self.name\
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
        if isinstance(box, Cut) and box == inner and box.is_complement\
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


class Inference[category](rewrite.Step):
    """
    An inference of Peirce's, a step of the rewrites of the ``category`` of
    its diagram, an alpha or a beta :class:`Diagram`.

    An inference is sound in the region of its diagrams: ``M(r.dom) <=
    M(r.cod)`` in every :class:`Model` ``M``, which reads a black diagram as
    the complement of its image, e.g. the blank black region as false. Every
    context is monotone in that reading, a cut too, since ``M(Cut(d)) ==
    M(d)``: a rewrite inside a cut, see
    :meth:`~discopy.rewrite.Rewrite.bubble`, is as sound as it is outside.
    It is the :meth:`negative` that reverses an inference, so that the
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
        The steps of the category, of which an inference is one.

        >>> assert Inference.levels(Diagram) == (rewrite.Step[Diagram], )
        """
        return (rewrite.Step[C], )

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

    def frame(self, t: float) -> Drawing:
        """
        The drawing of the domain for the first half of the way and of the
        codomain for the second, the two graphs being no isotopy apart.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.

        >>> step = DoubleCut(Box("p"))
        >>> assert step.frame(.4) == step.dom.to_drawing()
        >>> assert step.frame(.5) == step.cod.to_drawing()
        """
        return (self.dom if t < .5 else self.cod).to_drawing()


class DoubleCut(Inference):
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
        dom, cod = ~~diagram, diagram
        rewrite.Step.__init__(
            self, f"DoubleCut({diagram})",
            *((cod, dom) if is_dagger else (dom, cod)), is_dagger=is_dagger)

    def __repr__(self):
        return factory_name(type(self)) + f"({self.diagram!r}"\
            + (", is_dagger=True)" if self.is_dagger else ")")

    def dagger(self) -> DoubleCut:
        return type(self)(self.diagram, is_dagger=not self.is_dagger)

    def negative(self) -> DoubleCut:
        return type(self)(
            self.diagram.negative(), is_dagger=not self.is_dagger)


class Erase(Inference):
    """
    The erasure of a diagram in the white region, to the blank graph with
    its boundary, see :meth:`Diagram.blank`: sound since the blank graph is
    true, and whiskered it erases one of two graphs side by side.

    Parameters:
        diagram : The diagram to erase, in the white region.

    >>> p, q = Box("p"), Box("q")
    >>> step = p @ Erase(q)
    >>> print(step, "|", step.dom.to_formula(), "|", step.cod.to_formula())
    p >> Erase(q) | p & q | p
    >>> Erase(p.negative())
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: Erase in the white region, insert in the black.
    """
    serialised_attrs = ("diagram", )

    def __init__(self, diagram: Diagram):
        if diagram.colour != white:
            raise AxiomError(
                "Erase in the white region, insert in the black.")
        self.diagram = diagram
        rewrite.Step.__init__(
            self, f"Erase({diagram})", diagram,
            diagram.blank(diagram.dom, diagram.cod))

    def __repr__(self):
        return factory_name(type(self)) + f"({self.diagram!r})"

    def dagger(self):
        """ None: an erasure has no converse, see :class:`Insert`. """
        raise AxiomError("An erasure has no converse, see Insert.")

    def negative(self) -> Insert:
        return Insert(self.diagram.negative())


class Insert(Inference):
    """
    The insertion of a diagram in the black region, from the blank graph
    with its boundary, see :meth:`Diagram.blank`: sound since the blank
    black graph is false, the negative of an :class:`Erase`.

    Parameters:
        diagram : The diagram to insert, in the black region.

    >>> p, q = Box("p"), Box("q")
    >>> step = ~Erase(q)
    >>> print(step, "|", step.dom.to_formula(), "|", step.cod.to_formula())
    ~Insert(q) | ~Top | ~q
    >>> Insert(p)
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: Insert in the black region, erase in the white.
    """
    serialised_attrs = ("diagram", )

    def __init__(self, diagram: Diagram):
        if diagram.colour != black:
            raise AxiomError(
                "Insert in the black region, erase in the white.")
        self.diagram = diagram
        rewrite.Step.__init__(
            self, f"Insert({diagram.negative()})",
            diagram.blank(diagram.dom, diagram.cod), diagram)

    def __repr__(self):
        return factory_name(type(self)) + f"({self.diagram!r})"

    def dagger(self):
        """ None: an insertion has no converse, see :class:`Erase`. """
        raise AxiomError("An insertion has no converse, see Erase.")

    def negative(self) -> Erase:
        return Erase(self.diagram.negative())


class Iterate(Inference):
    """
    The iteration of a diagram ``d`` into the cut ``~e`` beside it, from
    ``d & ~e`` to ``d & ~(d & e)``, or its deiteration when ``is_dagger``: an
    equivalence in either region, ``&`` being the juxtaposition of the
    region, see :meth:`Diagram.conjunction`. Deeper cuts are reached by
    iterating again from the copy, then deiterating it.

    Parameters:
        diagram : The diagram ``d`` to iterate.
        target : The diagram ``e`` whose complement it is iterated into.
        is_dagger : Whether to deiterate instead.

    >>> p, q = Box("p"), Box("q")
    >>> step = Iterate(p, q)
    >>> print(step, "|", step.dom.to_formula(), "|", step.cod.to_formula())
    Iterate(p, q) | p & ~q | p & ~(p & q)
    >>> assert step.negative() == Iterate(
    ...     p.negative(), q.negative(), is_dagger=True)
    """
    serialised_attrs = ("diagram", "target", "*", "is_dagger")

    def __init__(self, diagram: Diagram, target: Diagram, *, is_dagger=False):
        self.diagram, self.target = diagram, target
        dom = diagram.conjunction(~target)
        cod = diagram.conjunction(~diagram.conjunction(target))
        rewrite.Step.__init__(
            self, f"Iterate({diagram}, {target})",
            *((cod, dom) if is_dagger else (dom, cod)), is_dagger=is_dagger)

    def __repr__(self):
        return factory_name(type(self))\
            + f"({self.diagram!r}, {self.target!r}"\
            + (", is_dagger=True)" if self.is_dagger else ")")

    def dagger(self) -> Iterate:
        return type(self)(
            self.diagram, self.target, is_dagger=not self.is_dagger)

    def negative(self) -> Iterate:
        return type(self)(
            self.diagram.negative(), self.target.negative(),
            is_dagger=not self.is_dagger)


@Diagram.extend
class Functor(monoidal.Functor):
    """
    An alpha functor is a monoidal functor that sends a :class:`Cut` to the
    cut of its image, or to its elementwise negation in a category of
    arrays, e.g. :class:`~discopy.tensor.Tensor` of ``bool``.

    >>> F = Model(ar={"p": True}).functor()
    >>> assert not F(~Box("p")).array.any()
    """
    dom = cod = Diagram

    def __call__(self, other):
        if isinstance(other, Cut) and issubclass(self.cod, Array):
            result = self(other.arg).map(operator.not_, dtype=bool)
            for _ in range(abs(getattr(other, "z", 0))):
                result = result.r if other.z > 0 else result.l
            return result
        return super().__call__(other)


class Model:
    """
    A model sends each wire to a finite set, by its name, and each box to a
    relation, its truth values as a Boolean array: a box and its
    :meth:`Diagram.negative` share their name, and so their relation.

    The image of a diagram is that of the functor :meth:`functor` gives,
    which forgets the colours and negates each cut, negated once more when
    the diagram is in the black region: a black box ``R`` is ¬R.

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
        The functor from a category of diagrams ``dom`` into
        :class:`~discopy.tensor.Tensor` of ``bool`` this model gives, which
        forgets the colour of the region around a diagram.

        >>> M = Model(ar={"p": True})
        >>> assert M.functor()(Box("p").negative()).array.all()
        """
        dom = self.diagram if dom is None else dom

        def ob_map(typ):
            return Dim(*(self.dim(wire.name) for wire in typ.inside))

        def ar_map(box):
            return Tensor[bool](self.array(box), *map(
                functor, (box.dom, box.cod)))

        functor = dom.Functor(
            ob_map, ar_map, dom=dom, cod=Tensor[bool],
            colour_map=lambda _: None)
        return functor

    def dim(self, name: str) -> int:
        """
        The size of the set of a wire, by name: 2 for ``"Prop"``, the truth
        values, else the one given in :attr:`ob`.

        >>> M = Model(ob={"X": 3})
        >>> assert M.dim("X") == 3 and M.dim("Prop") == 2
        """
        return 2 if name == "Prop" else self.ob[name]

    def array(self, box: Diagram) -> list | numpy.ndarray:
        """
        The truth values of a box, by name, as given in :attr:`ar`.

        >>> M = Model(ar={"p": True})
        >>> assert M.array(Box("p")) is True
        """
        return self.ar[box.name]

    def __call__(self, diagram: Diagram) -> Tensor:
        if diagram.colour not in NEGATIVE:
            raise ValueError(
                f"A region is white or black, got {diagram.colour}.")
        result = self.functor(diagram.ar)(diagram)
        return result if diagram.colour == white\
            else result.map(operator.not_, dtype=bool)


CONNECTIVES = {
    "Top": 0, "Bottom": 0, "Not": 1,
    "And": 2, "Or": 2, "Implies": 2, "Iff": 2}
""" The propositional connectives by name, with the number of their
arguments. """

PYTHON = {"Or": (" | ", 2, 2, 3), "And": (" & ", 4, 4, 5),
          "Implies": (" <= ", 1, 2, 2)}
LATEX = {"Iff": (r" \leftrightarrow ", 1, 2, 2),
         "Implies": (r" \to ", 2, 3, 2),
         "Or": (r" \vee ", 3, 3, 4), "And": (r" \wedge ", 4, 4, 5)}
SYMBOLS = {"Top": r"\top", "Bottom": r"\bot"}


def latex_name(name: str) -> str:
    """
    A name as LaTeX: itself when it is one letter, upright otherwise.

    >>> print(latex_name("x"), latex_name("mortal"), latex_name("x_1"))
    x \\mathrm{mortal} \\mathrm{x\\_1}
    """
    escaped = name.replace("_", r"\_")
    return name if len(name) == 1 else rf"\mathrm{{{escaped}}}"


def complement(diagram: Diagram) -> Diagram:
    """
    The complement ``~d`` of a diagram, or ``e`` when it is ``~e``, so that
    the diagram of a formula has no double cut its connectives make, see
    :meth:`Formula.to_diagram`.

    >>> p = Box("p")
    >>> assert complement(p) == ~p and complement(~p) == p
    """
    box = diagram.boxes[0] if len(diagram.boxes) == 1 else None
    if isinstance(box, Cut) and box == diagram and box.is_complement:
        return box.arg.negative()
    return ~diagram


class Formula(Sortable, Serialisable):
    """
    A formula of propositional logic, built from atomic propositions
    :class:`Prop` and the connectives :data:`Top`, :data:`Bottom`, :data:`Not`,
    :data:`And`, :data:`Or`, :data:`Implies` and :data:`Iff`.

    Each dunder is sugar for applying a connective, so that the formula is the
    same either way:

    ==============  ======================  ==============
    Python          formula                 dunder
    ==============  ======================  ==============
    ``~p``          ``Not(p)``              ``__invert__``
    ``p & q``       ``And(p)(q)``           ``__and__``
    ``p | q``       ``Or(p)(q)``            ``__or__``
    ``p ^ q``       ``Not(Iff(p)(q))``      ``__xor__``
    ``p <= q``      ``Implies(p)(q)``       ``__le__``
    ``p >= q``      ``Implies(q)(p)``       ``__ge__``
    ==============  ======================  ==============

    >>> p, q = Prop("p"), Prop("q")
    >>> assert ~p == Not(p) and p & q == And(p)(q) and p | q == Or(p)(q)
    >>> assert p ^ q == Not(Iff(p)(q)) and (p <= q) == Implies(p)(q)
    >>> assert (p >= q) == Implies(q)(p) and Iff(p, q) == Iff(p)(q)

    Note
    ----
    ``==`` is the syntactic equality of formulas, and ``bool`` is not
    overloaded either. ``<=`` and ``>=`` are implication, so Python reads the
    chain ``p <= q <= r`` as ``(p <= q) and (q <= r)``: write ``(p <= q) <= r``
    or ``p <= (q <= r)``. Formulas are still sorted by ``<`` and ``>``, see
    :class:`~discopy.testable.Sortable`.

    The string of a formula reads back in Python, :meth:`to_latex` prints it
    as on the board:

    >>> print(p & ~q, p <= (q | p), p ^ q, (p <= q) <= p)
    p & ~q p <= q | p p ^ q (p <= q) <= p
    >>> print((p & ~q <= Bottom).to_latex())
    p \\wedge \\neg q \\to \\bot

    A formula evaluates in a :class:`Model` to the same truth value as its
    diagram, see :meth:`eval` and :meth:`to_diagram`, and the formula of a
    diagram is read with :meth:`Diagram.to_formula`:

    >>> M = Model(ar={"p": True, "q": False})
    >>> formula = (p | q) & ~q
    >>> assert formula.eval(M) == M(formula.to_diagram())
    >>> assert formula.eval(M).array.all()
    >>> assert M(formula.to_diagram().to_formula().to_diagram()).array.all()
    """
    @classmethod
    def logical(cls, name: str) -> Formula:
        """
        The propositional connective of a name.

        Parameters:
            name : The name of a connective in :data:`CONNECTIVES`.

        >>> assert Formula.logical("Not") == Not
        """
        return Connective(name)

    @property
    def logic(self) -> str | None:
        """
        The name of the logical connective this formula is, if it is one.

        >>> assert And.logic == "And" and Prop("And").logic is None
        """
        return None

    def __call__(self, *args: Formula) -> Formula:
        raise TypeError(f"{self} is not callable.")

    def __invert__(self):
        return self.logical("Not")(self)

    def __and__(self, other):
        return self.logical("And")(self, other)

    def __or__(self, other):
        return self.logical("Or")(self, other)

    def __xor__(self, other):
        return ~self.logical("Iff")(self, other)

    def __le__(self, other):
        return self.logical("Implies")(self, other)

    def __ge__(self, other):
        return self.logical("Implies")(other, self)

    def spine(self) -> tuple[Formula, list[Formula]]:
        """
        The head of a formula and the arguments it is applied to, in order.

        >>> p, q = Prop("p"), Prop("q")
        >>> assert (p & q).spine() == (And, [p, q])
        """
        return self, []

    def __str__(self):
        return self.to_python()

    def to_python(self, level: int = 0) -> str:
        """
        The formula as Python, in parentheses when its precedence is below
        ``level``: 1 for ``<=``, 2 for ``|``, 3 for ``^``, 4 for ``&``, 5 for
        ``~`` and 6 for a call.

        >>> p, q = Prop("p"), Prop("q")
        >>> assert (p | q).to_python(level=4) == "(p | q)"
        """
        text, precedence = self.python_and_precedence()
        return f"({text})" if precedence < level else text

    def to_argument(self) -> str:
        """ The formula as Python in the arguments of a call. """
        return self.to_python()

    def python_and_precedence(self) -> tuple[str, int]:
        """
        The formula as Python with its precedence, see :meth:`to_python`.
        """
        head, args = self.spine()
        name = head.logic
        if name == "Not" and len(args) == 1:
            inner, pair = args[0].spine()
            if inner.logic == "Iff" and len(pair) == 2:
                return f"{pair[0].to_python(3)} ^ {pair[1].to_python(4)}", 3
            return "~" + args[0].to_python(5), 5
        if name in PYTHON and len(args) == 2:
            symbol, level, left, right = PYTHON[name]
            return args[0].to_python(left) + symbol\
                + args[1].to_python(right), level
        text = str(head.name)
        if args:
            text += f"({', '.join(arg.to_argument() for arg in args)})"
        return text, 6

    def to_latex(self, level: int = 0) -> str:
        """
        The formula in the notation of logic as LaTeX, in parentheses when its
        precedence is below ``level``: 0 for a binder, 1 for ↔, 2 for →, 3
        for ∨, 4 for ∧, 5 for =, 6 for ¬ and 7 for an application.

        >>> p, q = Prop("p"), Prop("q")
        >>> print((p | q <= Iff(q, Top)).to_latex())
        p \\vee q \\to (q \\leftrightarrow \\top)
        """
        text, precedence = self.latex_and_precedence()
        return f"({text})" if precedence < level else text

    def _repr_latex_(self) -> str:
        """
        The formula in math mode, which a notebook shows.

        >>> print(Prop("p")._repr_latex_())
        $p$
        """
        return f"${self.to_latex()}$"

    def latex_and_precedence(self) -> tuple[str, int]:
        """ The formula as LaTeX with its precedence, see :meth:`to_latex`. """
        head, args = self.spine()
        name = head.logic
        if name in ("Top", "Bottom"):
            return SYMBOLS[name], 7
        if name == "Not" and len(args) == 1:
            return r"\neg " + args[0].to_latex(6), 6
        if name in LATEX and len(args) == 2:
            symbol, level, left, right = LATEX[name]
            return args[0].to_latex(left) + symbol\
                + args[1].to_latex(right), level
        text = latex_name(name or str(head.name))
        if args:
            text += f"({', '.join(arg.to_latex() for arg in args)})"
        return text, 7

    @staticmethod
    def connective(name: str, values: list[int]) -> int:
        """
        The truth value of a propositional connective on truth values ``0`` or
        ``1``.

        >>> assert Formula.connective("Implies", [1, 0]) == 0
        """
        a, b = (values + [0, 0])[:2]
        return int({
            "Top": True, "Bottom": False, "Not": not a, "And": a and b,
            "Or": a or b, "Implies": not a or b, "Iff": a == b}[name])

    def value(self, model: Model) -> int:
        """ The truth value of a propositional formula in a model, 0 or 1. """
        raise NotImplementedError

    def eval(self, model: Model) -> Tensor:
        """
        The truth value of a propositional formula in a :class:`Model`, as a
        scalar Boolean tensor.

        Parameters:
            model : The model assigning truth values to atomic propositions.

        >>> p, q = Prop("p"), Prop("q")
        >>> M = Model(ar={"p": True, "q": False})
        >>> assert (p & ~q).eval(M).array.all()
        >>> assert not (p <= q).eval(M).array.any()
        """
        return Tensor[bool](
            numpy.array([bool(self.value(model))], dtype=bool), Dim(), Dim(1))

    def to_diagram(self) -> Diagram:
        """
        The alpha diagram of a propositional formula: a conjunction is a
        tensor, a negation a :class:`Cut`, a disjunction ``~(~p & ~q)`` and an
        implication Peirce's scroll ``~(p & ~q)``, with no double cut its
        connectives make, see :func:`complement`.

        >>> p, q = Prop("p"), Prop("q")
        >>> assert (p & q).to_diagram() == Box("p") @ Box("q")
        >>> assert (p <= q).to_diagram() == ~(Box("p") @ ~Box("q"))
        """
        raise NotImplementedError

    @classmethod
    def read(cls, diagram: Diagram) -> Formula:
        """
        The propositional formula of an alpha diagram in one region, see
        :meth:`from_diagram`.
        """
        formulas = [
            ~cls.read(box.arg) if isinstance(box, Cut) else Prop(box.name)
            for box in diagram.boxes]
        return reduce(operator.and_, formulas) if formulas\
            else cls.logical("Top")

    @classmethod
    def from_diagram(cls, diagram: Diagram) -> Formula:
        """
        The propositional formula of an alpha diagram: a box is a
        :class:`Prop`, boxes side by side are a conjunction, a cut is a
        negation and a diagram in the black region is the negation of the one
        in white.

        >>> p, q = Box("p"), Box("q")
        >>> print(Formula.from_diagram(p @ ~q))
        p & ~q
        >>> print((p | q).negative().to_formula())
        ~~(~p & ~q)
        """
        result = cls.read(diagram)
        return ~result if diagram.colour == black else result

    @classmethod
    def strategy(cls):
        """
        Generate propositional formulas on ``p``, ``q``, ``r``, :data:`Top`
        and :data:`Bottom`.

        >>> from hypothesis import find
        >>> assert isinstance(find(Formula.strategy(), lambda _: True),
        ...                   Formula)
        """
        from hypothesis import strategies as st

        leaves = st.sampled_from([
            Prop("p"), Prop("q"), Prop("r"), Top, Bottom])
        return st.recursive(
            leaves, lambda inner: st.one_of(
                inner.map(operator.invert),
                *(st.builds(op, inner, inner) for op in (
                    operator.and_, operator.or_, operator.xor,
                    operator.le, operator.ge, Iff))),
            max_leaves=5)


class Prop(Formula):
    """
    An atomic proposition of propositional logic.

    Parameters:
        name : The name of the proposition.

    >>> p = Prop("p")
    >>> assert isinstance(p, Formula) and p.to_diagram() == Box("p")
    """
    serialised_attrs = ("name", )

    def __init__(self, name: str):
        if not isinstance(name, str):
            raise TypeError(f"Expected a proposition name, got {name!r}.")
        self.name = name

    def __eq__(self, other):
        return type(self) is type(other) and self.name == other.name

    def __hash__(self):
        return hash((factory_key(type(self)), self.name))

    def __repr__(self):
        return f"{factory_name(type(self))}({self.name!r})"

    def to_tree(self) -> dict:
        return {"factory": factory_name(type(self)), "name": self.name}

    @classmethod
    def from_tree(cls, tree: dict) -> Prop:
        return cls(tree["name"])

    def atoms(self) -> list:
        """ The atomic proposition itself. """
        return [self]

    def value(self, model: Model) -> int:
        return int(bool(numpy.asarray(model.array(Box(self.name)),
                                      dtype=bool).item()))

    def to_diagram(self) -> Diagram:
        return Box(self.name)


class Connective(Formula):
    """
    A propositional connective, applied to zero or more formulas up to its
    arity in :data:`CONNECTIVES`.

    Parameters:
        name : The name of the connective.
        args : The formulas it is applied to.

    >>> p, q = Prop("p"), Prop("q")
    >>> assert Connective("And", p, q) == And(p)(q) == p & q
    """
    serialised_attrs = ("name", "args")

    def __init__(self, name: str, *args: Formula, **params):
        if name not in CONNECTIVES:
            raise ValueError(
                f"Unknown connective {name!r}, "
                f"use Prop({name!r}) for an atom.")
        args = tuple(params.pop("args", args))
        if len(args) > CONNECTIVES[name]:
            raise TypeError(
                f"{name} takes at most {CONNECTIVES[name]} arguments, "
                f"got {len(args)}.")
        for arg in args:
            if not isinstance(arg, (Prop, Connective))\
                    or (isinstance(arg, Connective)
                        and len(arg.args) != arg.arity):
                raise TypeError(
                    f"Expected a propositional formula, got {arg}.")
        self.name, self.args = name, args

    @property
    def logic(self) -> str:
        return self.name

    @property
    def arity(self) -> int:
        """ The number of propositional arguments this connective takes. """
        return CONNECTIVES[self.name]

    def __call__(self, *args: Formula) -> Connective:
        return Connective(self.name, *self.args, *args)

    def spine(self) -> tuple[Formula, list[Formula]]:
        return (Connective(self.name), list(self.args)) if self.args\
            else (self, [])

    def __eq__(self, other):
        return type(self) is type(other)\
            and (self.name, self.args) == (other.name, other.args)

    def __hash__(self):
        return hash((factory_key(type(self)), self.name, self.args))

    def __repr__(self):
        args = "".join(f", {arg!r}" for arg in self.args)
        return f"{factory_name(type(self))}({self.name!r}{args})"

    def to_tree(self) -> dict:
        return {"factory": factory_name(type(self)), "name": self.name,
                "args": [arg.to_tree() for arg in self.args]}

    @classmethod
    def from_tree(cls, tree: dict) -> Connective:
        return cls(tree["name"], *(from_tree(arg)
                                   for arg in tree.get("args", ())))

    def atoms(self) -> list:
        """ The atomic propositions occurring in this formula. """
        return list(dict.fromkeys(
            atom for arg in self.args for atom in arg.atoms()))

    def value(self, model: Model) -> int:
        if len(self.args) != self.arity:
            raise TypeError(
                f"Expected a propositional formula, got {self}.")
        return self.connective(
            self.name, [arg.value(model) for arg in self.args])

    def to_diagram(self) -> Diagram:
        if len(self.args) != self.arity:
            raise TypeError(
                f"Expected a propositional formula, got {self}.")
        if self.name == "Top":
            return Id(Ty())
        if self.name == "Bottom":
            return ~Id(Ty())
        if self.name == "Not":
            return ~self.args[0].to_diagram()
        p, q = self.args
        if self.name == "And":
            return p.to_diagram() @ q.to_diagram()
        if self.name == "Or":
            return ~(complement(p.to_diagram()) @ complement(q.to_diagram()))
        if self.name == "Implies":
            return ~(p.to_diagram() @ complement(q.to_diagram()))
        return ((p <= q) & (q <= p)).to_diagram()


Top, Bottom, Not, And, Or, Implies, Iff = map(Formula.logical, CONNECTIVES)

Model.diagram = Diagram
Id = Diagram.id
Rewrite = rewrite.Rewrite[Diagram]
Diagram.formula = Formula

export(__name__)
