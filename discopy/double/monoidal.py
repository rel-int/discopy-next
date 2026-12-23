# -*- coding: utf-8 -*-

"""
The free double category, with ``>>`` as its vertical composition and ``@``
as its horizontal one.

A double category has objects, two kinds of arrows and squares, with wires
on all four sides of a box: a vertical :class:`Wire` runs from top to
bottom and a horizontal one, a proarrow, from left to right, see
:cite:t:`Myers16`. A :class:`Box` has vertical wires ``dom`` on the north
and ``cod`` on the south, and horizontal wires ``left`` on the west and
``right`` on the east.

A :class:`Diagram` is always a square. It is stored as its turn by an
eighth of a turn, see :cite:t:`Delpeuch19`: the coloured monoidal diagram
``inside``, a :class:`Staircase` whose colours are the objects of the
double category, made of :class:`Layer` slices. Its :class:`Diagonal` is
the line its staircases run along, which is not where its inputs come
from:

* ``Diagonal.NE_SW``, the *up* 2-category, turned anticlockwise, with
  inputs north and west: its staircases step right on a vertical wire and
  up on a horizontal one, from the south-west corner to the north-east one,
  and a square is ``left @ dom -> cod @ right``;
* ``Diagonal.NW_SE``, the *down* 2-category, turned clockwise, with inputs
  north and east: its staircases step down on a horizontal wire, daggered,
  from the north-west corner to the south-east one, and a square is
  ``dom @ right.dagger() -> left.dagger() @ cod``.

The two are mirror images: :meth:`Diagram.flip` reflects a diagram in the
vertical axis, which takes one diagonal to the other.

``>>`` and ``@`` whisker one square past the other in the 2-category of
its diagonal, so that the interchange law of double categories is that of
monoidal categories: equality up to interchange is the
:meth:`~Diagram.normal_form` of the inside. A pinwheel of squares, which no
sequence of ``>>`` and ``@`` composes, still has the boundary of a square,
so it is a diagram too, built from its staircases: free 2-categories are
the free double categories with pinwheel composites
(:cite:t:`Delpeuch19`, §6).

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Diagonal
    Wire
    Ty
    Layer
    Staircase
    Side
    Equation
    Partial
    Diagram
    Box

Example
-------
A 2×2 grid of squares, read by rows or by columns, gives the same diagram
up to interchange, along either diagonal.

>>> a, b, c, d, e, f, g, h, i = map(Colour, "abcdefghi")
>>> X1, X2 = Ty(Wire("X1", a, b)), Ty(Wire("X2", b, c))
>>> Y1, Y2 = Ty(Wire("Y1", d, e)), Ty(Wire("Y2", e, f))
>>> Z1, Z2 = Ty(Wire("Z1", g, h)), Ty(Wire("Z2", h, i))
>>> L1, M1, R1 = (Ty(Wire(n, x, y, is_horizontal=True)) for n, x, y in [
...     ("L1", d, a), ("M1", e, b), ("R1", f, c)])
>>> L2, M2, R2 = (Ty(Wire(n, x, y, is_horizontal=True)) for n, x, y in [
...     ("L2", g, d), ("M2", h, e), ("R2", i, f)])
>>> for diagonal in Diagonal:
...     alpha, beta, gamma, delta = (
...         Box(n, *boundary, diagonal=diagonal) for n, boundary in [
...             ("alpha", (X1, Y1, L1, M1)), ("beta", (X2, Y2, M1, R1)),
...             ("gamma", (Y1, Z1, L2, M2)), ("delta", (Y2, Z2, M2, R2))])
...     rows = (alpha @ beta) >> (gamma @ delta)
...     columns = (alpha >> gamma) @ (beta >> delta)
...     assert rows != columns
...     assert rows.normal_form() == columns.normal_form()
...     assert rows.sides() == (X1 @ X2, R2 @ R1, Z1 @ Z2, L2 @ L1)
"""

from __future__ import annotations

from enum import Enum

from typing import TYPE_CHECKING

from discopy import abc, messages, monoidal, testable
from discopy.monoidal import Colour, InterchangeEquation
from discopy.utils import (
    AxiomError, NamedGeneric, category, export, factory_name, unbiased)

if TYPE_CHECKING:
    from collections.abc import Iterator

    from hypothesis import strategies as st


class Diagonal(Enum):
    """
    The diagonal a staircase runs along: ``NE_SW`` for the up 2-category,
    with inputs north and west, ``NW_SE`` for the down one, with inputs
    north and east.

    >>> assert Diagonal("NE-SW") is Diagonal.NE_SW
    >>> assert Diagonal.NE_SW.flip() is Diagonal.NW_SE
    """
    NE_SW = "NE-SW"
    NW_SE = "NW-SE"

    def flip(self) -> Diagonal:
        """ The other diagonal, the mirror image of this one. """
        return Diagonal.NW_SE if self is Diagonal.NE_SW else Diagonal.NE_SW

    def __repr__(self):
        return f"Diagonal.{self.name}"


class Wire(monoidal.Wire):
    """
    A wire of a double category: vertical by default, i.e. an arrow drawn
    from top to bottom whose colours are those of the regions on its left
    and its right, or horizontal, i.e. a proarrow drawn from left to right
    whose colours are those of the regions below and above it.

    Parameters:
        name : The name of the wire.
        dom : The colour on its left, or below it when horizontal.
        cod : The colour on its right, or above it when horizontal.
        is_dagger : Whether the wire is daggered.
        is_horizontal : Whether the wire is horizontal.

    Example
    -------
    >>> red, blue = Colour("red"), Colour("blue")
    >>> L = Wire("L", red, blue, is_horizontal=True)
    >>> assert L != Wire("L", red, blue) != monoidal.Wire("L", red, blue)
    >>> assert L.dagger().is_horizontal and L.dagger().dagger() == L
    >>> from discopy import double
    >>> assert eval(repr(L)) == L and repr(L).endswith("is_horizontal=True)")
    """
    serialised_attrs = (
        "name", "dom", "cod", "is_dagger", "is_horizontal")

    def __init__(self, name: str, dom: Colour | None = None,
                 cod: Colour | None = None, is_dagger: bool = False,
                 is_horizontal: bool = False):
        self.is_horizontal = is_horizontal
        super().__init__(name, dom, cod, is_dagger)

    def __setstate__(self, state):
        state.setdefault("is_horizontal", False)
        super().__setstate__(state)

    def dagger(self) -> Wire:
        return type(self)(self.name, self.cod, self.dom, not self.is_dagger,
                          self.is_horizontal)

    def __eq__(self, other):
        return super().__eq__(other)\
            and self.is_horizontal == other.is_horizontal

    def __hash__(self):
        return hash((super().__hash__(), self.is_horizontal))

    def __repr__(self):
        horizontal = ", is_horizontal=True" if self.is_horizontal else ""
        return super().__repr__()[:-1] + horizontal + ")"

    def to_tree(self):
        tree = super().to_tree()
        if self.is_horizontal:
            tree["is_horizontal"] = True
        return tree

    @classmethod
    def from_tree(cls, tree):
        wire = super().from_tree(tree)
        wire.is_horizontal = tree.get("is_horizontal", False)
        return wire


@category
class Ty(monoidal.Ty):
    """
    A type of a double category, whose wires are all :class:`Wire`: one
    built from a name is vertical, and a wire of another class, e.g. a
    plain :class:`monoidal.Wire <discopy.monoidal.Wire>`, is refused.

    Parameters:
        inside : The wires inside the type, or their names.

    Example
    -------
    >>> assert Ty("x").inside == (Wire("x"), )
    >>> assert not Ty("x").inside[0].is_horizontal
    >>> Ty(monoidal.Wire("x"))
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: Expected a double.monoidal.Wire, \
got monoidal.Wire('x').
    """
    Atom = Wire

    def cast_wire(self, x: str | monoidal.Wire):
        if isinstance(x, monoidal.Wire) and not isinstance(x, Wire):
            raise AxiomError(messages.NOT_A_DOUBLE_WIRE.format(
                factory_name(Wire), x))
        return super().cast_wire(x)

    @classmethod
    def typeparams(cls) -> tuple[type, type]:
        """
        The objects of double types as a category are their colours, since
        every type :meth:`strategy` generates is coloured, but for its
        natural numbers, which have none.

        >>> assert Ty.typeparams() == (Colour, Ty)
        >>> assert Ty.Nat.typeparams() == (type(None), Ty.Nat)
        """
        if issubclass(cls, monoidal.Nat):
            return monoidal.Ty.typeparams.__func__(cls)
        return Colour, cls

    @classmethod
    def strategy(
            cls, *, dom=None, cod=None, is_horizontal: bool | None = None
    ) -> st.SearchStrategy[Ty]:
        """
        Generate the staircases along ``Diagonal.NE_SW`` from a colour to
        another, with at most two regions strictly between them.

        Parameters:
            dom : The colour they start from, the page ``None`` by default.
            cod : The colour they end on, the page ``None`` by default.
            is_horizontal : Whether their wires are all horizontal, or all
                vertical when ``False``, either by default.

        Example
        -------
        >>> from hypothesis import find
        >>> red, blue = Colour("red"), Colour("blue")
        >>> L = find(Ty.strategy(dom=red, cod=blue, is_horizontal=True),
        ...          lambda ty: len(ty) == 2)
        >>> assert (L.dom, L.cod) == (red, blue) and L.inside[0].cod
        >>> assert all(x.is_horizontal for x in L.inside)
        """
        from hypothesis import strategies as st

        flags = st.booleans() if is_horizontal is None\
            else st.just(is_horizontal)

        @st.composite
        def path(draw):
            if dom == cod and draw(st.booleans(), label="empty"):
                return cls.id(dom)
            colours = (dom, *draw(st.lists(
                Colour.strategy(), max_size=2)), cod)
            wires = []
            for left, right in zip(colours, colours[1:]):
                name = draw(st.sampled_from(testable.GENERATORS))
                horizontal = draw(flags)
                dagger = not horizontal and draw(st.booleans())
                wires.append(Wire(name, left, right, dagger, horizontal))
            return cls(*wires)
        return path()

    @classmethod
    def canonical(cls, name: str, dom: Colour, cod: Colour) -> Ty:
        """
        The staircase of one vertical wire named after a variable of a law,
        see :meth:`~discopy.testable.Axiom.canonical`.

        >>> X = Ty.canonical("X", Colour("red"), Colour("blue"))
        >>> assert X == Ty(Wire("X", Colour("red"), Colour("blue")))
        """
        return cls(Wire(name, dom, cod))

    @classmethod
    def generator_strategy(cls, *, dom=None, cod=None):
        """
        Generate the types of one wire, see :meth:`strategy`.

        >>> from hypothesis import find
        >>> red, blue = Colour("red"), Colour("blue")
        >>> X = find(Ty.generator_strategy(dom=red, cod=blue), bool)
        >>> assert len(X) == 1 and (X.dom, X.cod) == (red, blue)
        """
        return cls.strategy(dom=dom, cod=cod).filter(
            lambda ty: len(ty) == 1)


def glue(left, right):
    """
    The tensor of two types or diagrams, either of which may be the empty
    uncoloured ``Ty()``, which tensors with no coloured type.

    >>> X = Ty(Wire("X", Colour("red"), Colour("red")))
    >>> assert glue(Ty(), X) == X == glue(X, Ty())
    """
    return right if left == Ty() else left if right == Ty() else left @ right


def diagonal_of(ty: Ty) -> Diagonal | None:
    """
    The diagonal of a staircase type, ``None`` when it has no horizontal
    wire and so runs along both.

    Raises:
        AxiomError : When the type has a wire that is not a :class:`Wire`,
            or zigzags, i.e. mixes horizontal wires of the two diagonals.

    >>> red = Colour("red")
    >>> X = Ty(Wire("X", red, red))
    >>> L = Ty(Wire("L", red, red, is_horizontal=True))
    >>> assert diagonal_of(X) is None and diagonal_of(L @ X) is Diagonal.NE_SW
    >>> diagonal_of(L @ L.dagger())
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: Expected a staircase of vertical and \
horizontal wires along one diagonal, got L @ L[::-1].
    """
    for x in ty.inside:
        if not isinstance(x, Wire):
            raise AxiomError(messages.NOT_A_DOUBLE_WIRE.format(
                factory_name(Wire), x))
    daggers = {x.is_dagger for x in ty.inside if x.is_horizontal}
    if len(daggers) > 1:
        raise AxiomError(messages.NOT_A_STAIRCASE.format(ty))
    return None if not daggers\
        else Diagonal.NW_SE if daggers == {True} else Diagonal.NE_SW


class Layer(monoidal.Layer):
    """
    A layer of a :class:`Staircase`, whose domain and codomain are
    staircases of one diagonal, i.e. a slice of a double diagram: a box
    between two staircases is a parallelogram polyomino, whether or not it
    has the boundary of a square.

    Parameters:
        inside : Boxes and plumbing, with at least one box.
        normalise : Whether to type check and normalise them, as for
            :class:`~discopy.monoidal.Layer`.

    Example
    -------
    >>> red = Colour("red")
    >>> X = Ty(Wire("X", red, red))
    >>> L = Ty(Wire("L", red, red, is_horizontal=True))
    >>> f = Layer(Staircase.Box("f", L @ X, L @ X))
    >>> assert f.diagonal is Diagonal.NE_SW
    >>> assert f.flip().diagonal is Diagonal.NW_SE and f.flip().flip() == f
    """
    def __init__(self, *inside, normalise: bool = True):
        super().__init__(*inside, normalise=normalise)
        diagonals = {diagonal_of(self.dom), diagonal_of(self.cod)} - {None}
        if len(diagonals) > 1:
            raise AxiomError(messages.NOT_A_STAIRCASE.format(
                f"{self.dom} -> {self.cod}"))

    @property
    def diagonal(self) -> Diagonal | None:
        """ The diagonal of the layer, ``None`` when it runs along
        both, i.e. has no horizontal wire. """
        return diagonal_of(self.dom) or diagonal_of(self.cod)

    def flip(self) -> Layer:
        """
        The mirror image of the layer in the vertical axis, along the
        other diagonal: its boxes and plumbing in the reverse order, each
        wire daggered and each box mirrored.
        """
        return Layer(*(
            x.dagger() if isinstance(x, Ty)
            else Staircase.Box(x.name, x.dom.dagger(), x.cod.dagger())
            for x in reversed(self.boxes_or_types)))

    def draw(self, sawtooth: bool = False, **params):
        """
        Draw the layer as a monoidal diagram of one layer, its horizontal
        wires drawn vertically.

        Parameters:
            sawtooth : Whether to draw it as a sawtooth, with horizontal
                wires entering from the sides, which is not implemented.
            params : Passed to :meth:`~discopy.monoidal.Diagram.draw`.

        Example
        -------
        >>> red = Colour("red")
        >>> X = Ty(Wire("X", red, red))
        >>> L = Ty(Wire("L", red, red, is_horizontal=True))
        >>> Layer(Staircase.Box("f", L @ X, L @ X)).draw(sawtooth=True)
        Traceback (most recent call last):
        ...
        NotImplementedError: The sawtooth drawing of a staircase is not \
implemented, see rel-int/discopy-next#1297.
        """
        if sawtooth:
            raise NotImplementedError(messages.NO_SAWTOOTH)
        return Staircase((self, ), self.dom, self.cod).draw(**params)


@category
class Staircase(monoidal.Diagram):
    """
    A monoidal diagram whose types are double :class:`Ty` and whose layers
    are :class:`Layer`, between two staircases that need not be the
    boundary of a square, e.g. an L-shaped polyomino. It is the ``inside``
    of a :class:`Diagram`, which is the boundary of a square.

    Example
    -------
    >>> X = Ty("X")
    >>> L = Ty(Wire("L", is_horizontal=True))
    >>> f = Staircase.Box("f", L @ X, L @ X)
    >>> assert (f >> f).dom == L @ X and isinstance(f.dom, Ty)
    """
    ob = Ty
    Layer = Layer
    str_transparency = monoidal.Diagram.str_transparency.failing(
        "The string of a staircase has neither its colours nor its level.")
    (hypergraph_identity, hypergraph_composition, hypergraph_tensor,
     hypergraph_section, map_agreement) = (
        law.failing(messages.COLOURED_STAIRCASE) for law in (
            monoidal.Diagram.hypergraph_identity,
            monoidal.Diagram.hypergraph_composition,
            monoidal.Diagram.hypergraph_tensor,
            monoidal.Diagram.hypergraph_section,
            monoidal.Diagram.map_agreement))


class Side[is_horizontal](NamedGeneric):
    """
    The types on one pair of opposite sides of a square, vertical for
    ``Side[False]`` and horizontal for ``Side[True]``, as the sort a law of
    double categories quantifies over: both are a :class:`Ty`.

    >>> red = Colour("red")
    >>> assert Side[True].id(red) == Ty.id(red) == Side[False].id(red)
    """
    @staticmethod
    def id(colour: Colour) -> monoidal.Ty:
        """ The empty type on a colour. """
        return Ty.id(colour)

    @classmethod
    def strategy(cls, *, dom=None, cod=None) -> st.SearchStrategy[Ty]:
        """
        Generate the types of the side, see :meth:`Ty.strategy`, between any
        two colours unless given.

        >>> from hypothesis import find
        >>> L = find(Side[True].strategy(), lambda ty: ty.dom != ty.cod)
        >>> assert L.inside[0].is_horizontal
        """
        from hypothesis import strategies as st

        colours = (Colour.strategy() if x is None else st.just(x)
                   for x in (dom, cod))
        return st.tuples(*colours).flatmap(lambda ends: Ty.strategy(
            dom=ends[0], cod=ends[1], is_horizontal=cls.is_horizontal))

    @classmethod
    def canonical(cls, name: str, dom: Colour, cod: Colour) -> Ty:
        """
        The type of one wire named after a variable of a law, see
        :meth:`~discopy.testable.Axiom.canonical`.

        >>> rows, columns = Diagram.interchanging.canonical().terms
        >>> print(*rows.sides(), sep=", ")
        X1 @ X2, R2 @ R1, Z1 @ Z2, L2 @ L1
        >>> assert rows != columns and Equation(rows, columns)
        """
        return Ty(Wire(name, dom, cod, is_horizontal=cls.is_horizontal))


class Equation(testable.Equation):
    """
    An equation of double diagrams, that of their insides in the 2-category:
    the :class:`~discopy.monoidal.InterchangeEquation` of the staircases
    they are stored as, which raises an :class:`AxiomError` when these are
    not parallel.

    >>> red = Colour("red")
    >>> s = Box("s", *2 * [Ty.id(red)], *2 * [Ty.id(red)])
    >>> t = Box("t", *2 * [Ty.id(red)], *2 * [Ty.id(red)])
    >>> assert s >> t != t >> s and Equation(s >> t, s @ t, t >> s)
    >>> assert not Equation(s >> t, s)
    """
    def __bool__(self):
        return bool(InterchangeEquation(*(
            square.inside for square in self.terms)))


def whisker(left: Ty, inside: Staircase, right: Ty) -> Staircase:
    """
    A staircase with wires on either side, where no wire adds nothing,
    whatever its colour.

    >>> f = Staircase.Box("f", Ty("X"), Ty("X"))
    >>> assert whisker(Ty.id(Colour("red")), f, Ty()) == f
    >>> assert whisker(Ty("Y"), f, Ty()) == Ty("Y") @ f
    """
    inside = left @ inside if len(left) else inside
    return inside @ right if len(right) else inside


def fit(first: Staircase, second: Staircase, start: int) -> Staircase:
    """
    The staircase ``first`` then ``second``, whose domain starts ``start``
    wires along the codomain of ``first``, or ``-start`` wires before it.
    They need only agree on the wires they share: those that one of the two
    has on either side of the other are whiskered.

    Parameters:
        first : The staircase whose codomain is the seam.
        second : The staircase whose domain is laid along it.
        start : Where the second starts, from ``-len(second.dom)`` to
            ``len(first.cod)``.

    Raises:
        AxiomError : When the two are apart, or disagree on the seam.

    >>> X, Y, Z = map(Ty, "XYZ")
    >>> f, g = Staircase.Box("f", X, X @ Y), Staircase.Box("g", Y @ Z, Z)
    >>> assert fit(f, g, 1) == f @ Z >> X @ g
    >>> fit(f, g, 3)
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: Expected an offset between -2 and 2, got 3.
    """
    above, below = first.cod, second.dom
    if not -len(below) <= start <= len(above):
        raise AxiomError(messages.OFFSET_OUT_OF_RANGE.format(
            -len(below), len(above), start))
    i, j = max(-start, 0), max(start, 0)
    n = min(len(below) - i, len(above) - j)
    return whisker(below[:i], first, below[i + n:])\
        >> whisker(above[:j], second, above[j + n:])


def margins(inside: Staircase) -> tuple[int, int]:
    """
    How many wires on the left and on the right of a staircase no layer
    touches, all of them for an identity.

    >>> f = Staircase.Box("f", Ty("X"), Ty("X"))
    >>> assert margins(Ty("Y") @ f) == (1, 0)
    >>> assert margins(Staircase.id(Ty("X", "Y"))) == (2, 2)
    """
    left, right = ([
        len(x) if isinstance(x, monoidal.Ty) else 0
        for x in (layer.boxes_or_types[i] for layer in inside.inside)]
        for i in (0, -1))
    size = len(inside.dom)
    return min(left, default=size), min(right, default=size)


def strip(inside: Staircase, left: int, right: int) -> Staircase:
    """
    A staircase without its first ``left`` and last ``right`` wires, which
    no layer touches, see :func:`margins`: the inverse of :func:`whisker`.

    >>> f = Staircase.Box("f", Ty("X"), Ty("X"))
    >>> assert strip(Ty("Y") @ f @ Ty("Z"), 1, 1) == f
    """
    def cut(ty):
        return ty[left:len(ty) - right]

    layers = []
    for layer in inside.inside:
        first, *rest = layer.boxes_or_types
        parts = [first[left:] if left else first, *rest]
        if right:
            parts[-1] = parts[-1][:len(parts[-1]) - right]
        layers.append(Layer(*(
            x for x in parts if not isinstance(x, monoidal.Ty) or len(x))))
    return Staircase(tuple(layers), cut(inside.dom), cut(inside.cod))


class Partial(testable.Serialisable, abc.StaircaseCategory[
        Colour, Ty, "Partial"]):
    """
    A partial double diagram: the coloured monoidal diagram ``inside``, a
    :class:`Staircase` between any two staircases along one ``diagonal``,
    e.g. an L-shaped polyomino. When its boundary is that of a square it is
    a :class:`Diagram`, which every composition returns if it can.

    ``f.then(g, offset=n)`` and ``f.tensor(g, offset=n)`` fit ``g`` below
    ``f`` and on its right, starting ``n`` wires along the staircase of
    ``f`` that faces it. Without ``offset``, i.e. for ``>>`` and ``@``, both
    are squares that share a full side.

    Parameters:
        inside : The eighth turn of the diagram.
        diagonal : Its :class:`Diagonal`, see :class:`Diagram`.

    Example
    -------
    An L-shaped box and the square that fits in its notch.

    >>> Y, R = Ty("Y"), Ty(Wire("R", is_horizontal=True))
    >>> b = Box("b", Ty(), Y, Ty(), R)
    >>> ell = Partial(Staircase.Box("ell", Y @ R, Ty()))
    >>> f = b.then(ell, offset=0)
    >>> assert isinstance(f, Diagram) and not isinstance(ell, Diagram)
    >>> print(f)
    b.then(ell, offset=0)
    >>> assert eval(str(f)) == f

    Note
    ----
    The string of a diagram whose layers hold several boxes, such as a
    ``foliation``, reads back with one box in each, as for
    :class:`~discopy.monoidal.Diagram`.
    """
    ob = Ty
    Equation = Equation
    serialisation = testable.Serialisable.serialisation.inapplicable(
        "Double diagrams have no tree yet.")

    @property
    def source(self) -> Ty:
        """ The staircase on the upper side, ``inside.dom``. """
        return self.inside.dom

    @property
    def target(self) -> Ty:
        """ The staircase on the lower side, ``inside.cod``. """
        return self.inside.cod

    def __init__(self, inside: monoidal.Diagram,
                 diagonal: Diagonal | str = Diagonal.NE_SW):
        diagonal = Diagonal(diagonal)
        layers = tuple(Layer(*layer.boxes_or_types, normalise=False)
                       for layer in inside.inside)
        for found in [diagonal_of(inside.dom), diagonal_of(inside.cod)]\
                + [layer.diagonal for layer in layers]:
            if found not in (None, diagonal):
                raise AxiomError(messages.NOT_ONE_DIAGONAL.format(
                    diagonal.value, inside.dom, inside.cod))
        self.inside = Staircase(layers, inside.dom, inside.cod)
        self.diagonal = diagonal

    @staticmethod
    def of(inside: monoidal.Diagram,
           diagonal: Diagonal | str = Diagonal.NE_SW) -> Partial:
        """
        The :class:`Diagram` of a staircase with the boundary of a square,
        its partial diagram otherwise.

        >>> L = Ty(Wire("L", is_horizontal=True))
        >>> assert isinstance(Partial.of(Staircase.id(L)), Diagram)
        >>> assert not isinstance(Partial.of(Staircase.id(L @ Ty("X"))),
        ...                       Diagram)
        """
        try:
            return Diagram(inside, diagonal)
        except AxiomError:
            return Partial(inside, diagonal)

    @classmethod
    def strategy(cls, *, source: Ty | None = None, target: Ty | None = None,
                 max_size: int = 2) -> st.SearchStrategy[Partial]:
        """
        Generate partial diagrams along ``Diagonal.NE_SW``: boxes of any
        shape, fitted one after another along the staircase so far, then one
        more to reach ``target`` if it is given.

        Parameters:
            source : The staircase on their upper left, if any.
            target : The staircase on their lower right, if any.
            max_size : The number of boxes before the last.

        >>> from hypothesis import find
        >>> f = find(Partial.strategy(), lambda f: len(f.inside) == 2)
        >>> assert eval(str(f), Partial.str_environment(f)) == f
        """
        from hypothesis import strategies as st

        @st.composite
        def cells(draw):
            given = target if source is None else source
            ends = (given.dom, given.cod) if given is not None\
                else (draw(Colour.strategy()), draw(Colour.strategy()))
            dom = draw(Ty.strategy(dom=ends[0], cod=ends[1]))\
                if source is None else source
            inside = Staircase.id(dom)

            def add(i, j, cod):
                nonlocal inside
                seam = inside.cod
                box = Staircase.Box(
                    f"f_{draw(st.uuids()).hex}", seam[i:j], cod)
                inside >>= whisker(seam[:i], box, seam[j:])

            for _ in range(draw(st.integers(0, max_size))):
                i = draw(st.integers(0, len(inside.cod)))
                j = draw(st.integers(i, len(inside.cod)))
                seam = inside.cod[i:j]
                add(i, j, draw(Ty.strategy(dom=seam.dom, cod=seam.cod)))
            if target is not None and inside.cod != target:
                add(0, len(inside.cod), target)
            return Partial.of(inside)
        return cells()

    @classmethod
    def canonical(cls, name: str, source: Ty, target: Ty) -> Partial:
        """
        The box between two staircases named after a variable of a law, see
        :meth:`~discopy.testable.Axiom.canonical`.

        >>> print(Partial.tensor_fit.canonical().terms[0])
        f >> Diagram.id(U) @ (g @ Diagram.id(V))
        """
        return Partial.of(Staircase.Box(name, source, target))

    @classmethod
    def id(cls, dom: Ty | None = None,
           diagonal: Diagonal | str = Diagonal.NE_SW) -> Partial:
        """
        The identity on a staircase, its horizontal wires daggered along
        ``Diagonal.NW_SE``, as they are ``inside``.

        >>> L, X = Ty(Wire("L", is_horizontal=True)), Ty("X")
        >>> print(Partial.id(L @ X))
        Partial.id(L @ X)
        """
        return Partial.of(Staircase.id(Ty() if dom is None else dom), diagonal)

    def assert_composable(self, other: Partial) -> None:
        """
        Raise :class:`AxiomError` unless both diagrams have the same
        diagonal.

        >>> red = Colour("red")
        >>> X = Ty(Wire("X", red, red))
        >>> Diagram.id(X).assert_composable(Diagram.id(X, "NW-SE"))
        Traceback (most recent call last):
        ...
        discopy.utils.AxiomError: Expected horizontal wires along the \
NE-SW diagonal, got X -> X.
        """
        if self.diagonal is not other.diagonal:
            raise AxiomError(messages.NOT_ONE_DIAGONAL.format(
                self.diagonal.value, other.inside.dom, other.inside.cod))

    def full_side(self, other: Partial, method: str) -> int:
        """
        The ``offset`` at which two squares share a full side, that of
        ``self >> other`` for ``"then"`` and ``self @ other`` for
        ``"tensor"``.

        Raises:
            AxiomError : When either is not a square, or the sides differ.

        >>> X, L = Ty("X"), Ty(Wire("L", is_horizontal=True))
        >>> f = Box("f", X, X, L, L)
        >>> assert f.full_side(f, "then") == -1
        >>> assert f.full_side(f, "tensor") == 1
        """
        for square in (self, other):
            if not isinstance(square, Diagram):
                raise AxiomError(messages.NOT_A_SQUARE.format(
                    square.inside.dom, square.inside.cod))
        ours, theirs = (self.cod, other.dom) if method == "then"\
            else (self.right, other.left)
        if ours != theirs:
            raise AxiomError(messages.NOT_COMPOSABLE.format(
                self, other, ours, theirs))
        if self.diagonal is Diagonal.NE_SW:
            return -len(other.left) if method == "then" else len(self.cod)
        return len(self.left if method == "then" else self.dom)

    @unbiased
    def then(self, other: Partial, offset: int | None = None) -> Partial:
        """
        The vertical composition of ``self`` above ``other``, i.e.
        ``self >> other``, whose ``dom`` is the ``cod`` of ``self``, or with
        an ``offset`` the partial diagram where ``other`` fits below
        ``self``.

        Parameters:
            other : The diagram below.
            offset : How many wires of ``self.inside.cod`` come before
                ``other``, negative when ``other`` starts first. The two
                need only agree on the wires they share.

        Example
        -------
        >>> X, Y = Ty("X"), Ty("Y")
        >>> f, g = Box("f", X, Y @ Y), Box("g", Y, X)
        >>> print(f.then(g, offset=1).sides()[2])
        Y @ X
        """
        self.assert_composable(other)
        if offset is None:
            offset = self.full_side(other, "then")
        return Partial.of(
            fit(self.inside, other.inside, offset), self.diagonal)

    @unbiased
    def tensor(self, other: Partial, offset: int | None = None) -> Partial:
        """
        The horizontal composition of ``self`` left of ``other``, i.e.
        ``self @ other``, whose ``left`` is the ``right`` of ``self``, or
        with an ``offset`` the partial diagram where ``other`` fits on the
        right of ``self``.

        Parameters:
            other : The diagram on the right.
            offset : How many wires come before ``other`` on the staircase
                of ``self`` that faces right: ``self.inside.cod`` along
                ``Diagonal.NE_SW``, where this is :meth:`then` with the same
                offset, and ``self.inside.dom`` along ``Diagonal.NW_SE``,
                where ``other`` comes first.

        Example
        -------
        >>> L = Ty(Wire("L", is_horizontal=True))
        >>> f = Box("f", Ty(), Ty(), L, L @ L)
        >>> g = Box("g", Ty(), Ty(), L, L)
        >>> assert f.tensor(g, offset=1).right == L @ L
        """
        self.assert_composable(other)
        if offset is None:
            offset = self.full_side(other, "tensor")
        inside = fit(self.inside, other.inside, offset)\
            if self.diagonal is Diagonal.NE_SW\
            else fit(other.inside, self.inside, -offset)
        return Partial.of(inside, self.diagonal)

    __rshift__ = __llshift__ = lambda self, other: self.then(other)
    __lshift__ = __lrshift__ = lambda self, other: other.then(self)
    __matmul__ = lambda self, other: self.tensor(other)  # noqa: E731

    def cuts(self) -> Iterator[tuple[Staircase, Staircase, int]]:
        """
        The ways to cut the layers in two that may give a full side of a
        square, as arguments of :func:`fit`: wires that no layer touches
        first, then after each layer from the last, along the kind of wire
        that ``@`` cuts and then along the one that ``>>`` does.

        >>> f, g = (Box(x, Ty("X"), Ty("X")) for x in "fg")
        >>> first, second, start = next((f @ g).cuts())
        >>> assert (first, second, start) == (f.inside, g.inside, 1)
        """
        inside = self.inside
        left, right = margins(inside)
        if left:
            wires = Staircase.id(inside.dom[:left])
            rest = strip(inside, left, 0)
            yield wires, rest, left
            yield rest, wires, -left
        elif right:
            wires = Staircase.id(inside.dom[len(inside.dom) - right:])
            rest = strip(inside, 0, right)
            yield rest, wires, len(rest.cod)
            yield wires, rest, -len(rest.dom)
        up = self.diagonal is Diagonal.NE_SW
        for horizontal in (False, True):
            for i in reversed(range(1, len(inside))):
                first, second = inside[:i], inside[i:]
                forward = horizontal is not up
                before, after = (second, first) if forward\
                    else (first, second)
                kinds = [x.is_horizontal is horizontal
                         for x in first.cod.inside]
                n = min(margins(before)[0], next(
                    (k for k, kind in enumerate(kinds) if not kind),
                    len(kinds)))
                m = next((k for k in range(n, len(kinds)) if kinds[k]),
                         len(kinds))
                m = len(kinds) - m
                if not all(kinds[len(kinds) - m:])\
                        or m > margins(after)[1]:
                    continue
                yield (strip(first, 0, m), strip(second, n, 0), n)\
                    if forward\
                    else (strip(first, n, 0), strip(second, 0, m), -n)

    def decompose(self) -> tuple[str, Partial, Partial, int | None] | None:
        """
        One step of the decomposition of a diagram into its boxes and
        identities: ``(method, f, g, offset)`` such that the diagram is
        ``getattr(f, method)(g, offset=offset)`` with the same layers, or
        ``None`` for a box or an identity. The ``offset`` is ``None`` when
        ``f >> g`` or ``f @ g`` will do; this is tried first. Otherwise the
        last box is cut off, with those before it that complete a square.

        Example
        -------
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> assert (f >> g).decompose() == ("then", f, g, None)
        >>> assert f.decompose() is None
        """
        inside = self.inside
        if any(len(layer.boxes) != 1 for layer in inside.inside):
            return Partial.of(
                inside.to_staircases(), self.diagonal).decompose()
        left, right = margins(inside)
        if not len(inside) or len(inside) == 1 and not left and not right:
            return None
        candidates = list(self.cuts()) if isinstance(self, Diagram) else []
        for first, second, start in candidates:
            for method in ("tensor", "then"):
                f, g, offset = self.arrange(method, first, second, start)
                try:
                    if f.full_side(g, method) == offset:
                        return method, f, g, None
                except AxiomError:
                    continue
        first, second, start = next(self.cuts()) if left or right\
            else self.last_square()
        n = min(len(second.dom) - max(-start, 0),
                len(first.cod) - max(start, 0))
        seam = first.cod.inside[max(start, 0):][:n]
        method = "tensor" if seam and all(x.is_horizontal for x in seam)\
            else "then"
        return method, *self.arrange(method, first, second, start)

    def arrange(self, method: str, first: Staircase, second: Staircase,
                start: int) -> tuple[Partial, Partial, int]:
        """
        The ``f``, ``g`` and ``offset`` for which a ``method``, ``"then"``
        or ``"tensor"``, gives the :func:`fit` of two staircases: the first
        is on the right for ``tensor`` along ``Diagonal.NW_SE``.

        >>> f = Box("f", Ty("X"), Ty("X"))
        >>> g = Box("g", Ty("X"), Ty("X"))
        >>> assert f.arrange("then", f.inside, g.inside, 0) == (f, g, 0)
        """
        f, g = (Partial.of(x, self.diagonal) for x in (first, second))
        return (f, g, start) if method == "then"\
            or self.diagonal is Diagonal.NE_SW else (g, f, -start)

    def last_square(self) -> tuple[Staircase, Staircase, int]:
        """
        Cut off the longest run of last layers with the boundary of a
        square, or the last layer if there is none, as arguments of
        :func:`fit`. Wires between the two that neither touches go with the
        first.

        >>> Y, R = Ty("Y"), Ty(Wire("R", is_horizontal=True))
        >>> f = Staircase.Box("b", Ty(), Y @ R)
        >>> g = Staircase.Box("ell", Y @ R, Ty())
        >>> assert Partial(f >> g).last_square() == (f, g, 0)
        """
        for i in range(1, len(self.inside)):
            first, second = self.inside[:i], self.inside[i:]
            (a, b), (c, d) = margins(first), margins(second)
            rest = strip(second, c, d)
            if i == len(self.inside) - 1 or isinstance(
                    Partial.of(rest, self.diagonal), Diagram):
                break
        size = len(first.cod)
        a, b = min(a, size - d), min(b, size - c)
        return strip(first, a, b), rest, c - a

    def flip(self) -> Partial:
        """
        The mirror image of a diagram in the vertical axis, along the other
        :class:`Diagonal`: each :meth:`Layer.flip` of its inside. It is
        an involutive isomorphism from the up 2-category to the down one
        with its horizontal composition reversed, i.e. ``(f @ g).flip()``
        is ``g.flip() @ f.flip()`` while ``>>`` is kept. A square's
        ``left`` and ``right`` change places and its vertical wires are
        daggered.

        Example
        -------
        >>> red, blue, green = map(Colour, ("red", "blue", "green"))
        >>> X, L = Ty(Wire("X", blue, blue)), Ty(Wire(
        ...     "L", red, blue, is_horizontal=True))
        >>> Y, R = Ty(Wire("Y", red, green)), Ty(Wire(
        ...     "R", green, blue, is_horizontal=True))
        >>> alpha = Box("alpha", X, Y, L, R)
        >>> assert alpha.flip() == Box("alpha", X.dagger(), Y.dagger(), R, L,
        ...                            diagonal="NW-SE")
        >>> assert alpha.flip().flip() == alpha
        """
        inside = Staircase(
            tuple(layer.flip() for layer in self.inside.inside),
            self.inside.dom.dagger(), self.inside.cod.dagger())
        return Partial.of(inside, self.diagonal.flip())

    def normal_form(self, **params) -> Partial:
        """
        The diagram whose inside is in normal form, which decides equality
        up to the interchange law of double categories.
        """
        return Partial.of(self.inside.normal_form(**params), self.diagonal)

    def __eq__(self, other):
        return isinstance(other, Partial)\
            and (self.inside, self.diagonal) == (other.inside, other.diagonal)

    def __hash__(self):
        return hash((self.inside, self.diagonal))

    def __repr__(self):
        diagonal = "" if self.diagonal is Diagonal.NE_SW\
            else f", diagonal={self.diagonal.value!r}"
        factory = Diagram if isinstance(self, Diagram) else Partial
        return f"{factory_name(factory)}({self.inside!r}{diagonal})"

    def __str__(self):
        """
        The string of a diagram, an expression that evaluates back to it:
        its boxes by name, composed by ``>>``, ``@`` and :meth:`then` and
        :meth:`tensor` with an ``offset``, see :meth:`decompose`.

        >>> X, L = Ty("X"), Ty(Wire("L", is_horizontal=True))
        >>> a, b, c, d = (Box(x, X, X, L, L) for x in "abcd")
        >>> print((a @ b) >> (c @ d), "|", (a >> c) @ (b >> d))
        a @ b >> c @ d | (a >> c) @ (b >> d)
        >>> print(Diagram.id(L), "|", Diagram.id(X, "NW-SE"))
        Diagram.id(L) | Diagram.id(X, 'NW-SE')
        """
        cut = self.decompose()
        if cut is None:
            return self.leaf()[0]
        method, f, g, offset = cut
        if offset is not None:
            return f"{f.bracket(3)}.{method}({g}, offset={offset})"
        symbol, level = ("@", 2) if method == "tensor" else (">>", 1)
        return f"{f.bracket(level)} {symbol} {g.bracket(level + 1)}"

    def bracket(self, level: int) -> str:
        """
        The string of a diagram in brackets if its outermost composition
        binds less than ``level``: 1 for ``>>``, 2 for ``@`` and 3 for a
        call.

        >>> f = Box("f", Ty("X"), Ty("X"))
        >>> print((f >> f).bracket(1), (f >> f).bracket(2))
        f >> f (f >> f)
        """
        method, *_, offset = self.decompose() or ("box", 0)
        binds = 3 if offset is not None else 2 if method == "tensor" else 1
        return str(self) if binds >= level else f"({self})"

    def leaf(self) -> tuple[str, list]:
        """
        The string of a box or an identity and the :meth:`atoms` it names.
        A box that does not print as its name, e.g. a daggered one, is
        written as the :class:`Staircase` it is.

        >>> f = Staircase.Box("f", Ty("X"), Ty("X"))
        >>> print(Diagram(f[::-1]))
        Diagram(f[::-1])
        """
        factory = "Diagram" if isinstance(self, Diagram) else "Partial"
        diagonal = "" if self.diagonal is Diagonal.NE_SW\
            else f", {self.diagonal.value!r}"
        if not len(self.inside):
            dom = self.left if isinstance(self, Diagram) and self.left\
                else self.inside.dom
            colours = [] if dom or dom.dom is None else [dom.dom]
            return f"{factory}.id({dom}{diagonal})", dom.atoms() + colours
        box, = self.inside.boxes
        if str(box) == str(box.name):
            return str(box), [self]
        return f"{factory}({box}{diagonal})", box.atoms()

    def atoms(self) -> list:
        """
        The boxes, and the types and colours of the identities, that the
        string of the diagram names.

        >>> f = Box("f", Ty("X"), Ty("X"))
        >>> assert (f @ Diagram.id(Ty("Y"))).atoms() == [f, Ty("Y")]
        """
        cut = self.decompose()
        if cut is None:
            return self.leaf()[1]
        _, f, g, _ = cut
        return f.atoms() + g.atoms()


@category
class Diagram(  # ty: ignore[invalid-generic-class]  # a partial one too
        Partial, abc.DoubleCategory[Colour, Ty, Ty, "Diagram"]):
    """
    A square diagram in the free double category, stored as the coloured
    monoidal diagram ``inside``, a :class:`Staircase` along one
    ``diagonal``.

    Parameters:
        inside : The eighth turn of the diagram.
        diagonal : :attr:`Diagonal.NE_SW`, with inputs north and west and
            its horizontal wires as they are, or :attr:`Diagonal.NW_SE`,
            with inputs north and east and its horizontal wires daggered.

    Raises:
        AxiomError : When the boundary of ``inside`` is not that of a square
            along ``diagonal``.

    Example
    -------
    The identity on a vertical wire is the unit of ``>>``, and that on a
    horizontal one the unit of ``@``.

    >>> red = Colour("red")
    >>> X = Ty(Wire("X", red, red))
    >>> L = Ty(Wire("L", red, red, is_horizontal=True))
    >>> alpha = Box("alpha", X, X, L, L)
    >>> assert Diagram.id(X) >> alpha == alpha == Diagram.id(L) @ alpha
    >>> print(*Diagram.id(L).sides(), sep=", ")
    Ty.id(red), L, Ty.id(red), L

    A staircase that steps up then right on both sides is a polyomino, but
    not a square.

    >>> Diagram(Staircase.id(L @ X))
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: Expected the boundary of a square, \
got L @ X -> L @ X.
    """
    ob = proarrow = Ty
    (fit_unitality, fit_associativity, fit_exchange, fit_whisker, fit_right,
     fit_left, fit_both, fit_identity, tensor_fit) = (
        law.inapplicable("A law of partial diagrams, not of squares alone.")
        for law in (
            abc.StaircaseCategory.fit_unitality,
            abc.StaircaseCategory.fit_associativity,
            abc.StaircaseCategory.fit_exchange,
            abc.StaircaseCategory.fit_whisker,
            abc.StaircaseCategory.fit_right,
            abc.StaircaseCategory.fit_left,
            abc.StaircaseCategory.fit_both,
            abc.StaircaseCategory.fit_identity,
            abc.StaircaseCategory.tensor_fit))

    @classmethod
    def typeparams(cls) -> tuple[type, ...]:
        """
        The arrows and proarrows of a double diagram are types of one class
        :class:`Ty`, told apart by the sorts of :class:`Side`.

        >>> assert Diagram.typeparams()\\
        ...     == (Colour, Side[False], Side[True], Diagram)
        """
        vertical = Side[False]  # ty: ignore[invalid-type-form]
        horizontal = Side[True]  # ty: ignore[invalid-type-form]
        return Colour, vertical, horizontal, cls.ar

    @classmethod
    def strategy(cls, *, dom=None, cod=None, left=None, right=None,
                 fuel: int = 1) -> st.SearchStrategy[Diagram]:
        """
        Generate the squares along ``Diagonal.NE_SW`` with the sides given,
        the others drawn to meet them at the corners: a box, an identity
        when the sides allow it, or while there is ``fuel`` a composite of
        two squares with one less, cut anywhere along its sides.

        Parameters:
            dom : The vertical wires on the north, if any.
            cod : The vertical wires on the south, if any.
            left : The horizontal wires on the west, if any.
            right : The horizontal wires on the east, if any.
            fuel : How deep the composites nest.

        Example
        -------
        >>> from hypothesis import find
        >>> X = Ty(Wire("X", Colour("red"), Colour("blue")))
        >>> f = find(Diagram.strategy(dom=X), lambda f: len(f.inside) == 2)
        >>> assert f.dom == X and f.left.cod == X.dom
        """
        from hypothesis import strategies as st

        @st.composite
        def squares(draw):
            def corner(*ends):
                known = [getattr(ty, end) for ty, end in ends
                         if ty is not None]
                return known[0] if known else draw(Colour.strategy())

            nw = corner((dom, "dom"), (left, "cod"))
            ne = corner((dom, "cod"), (right, "cod"))
            sw = corner((cod, "dom"), (left, "dom"))
            se = corner((cod, "cod"), (right, "dom"))
            north, south, west, east = (
                draw(Ty.strategy(dom=start, cod=end, is_horizontal=flag))
                if side is None else side for side, flag, start, end in (
                    (dom, False, nw, ne), (cod, False, sw, se),
                    (left, True, sw, nw), (right, True, se, ne)))
            shapes = ["box"]
            if north == south and not west and not east:
                shapes.append("id")
            if west == east and not north and not south:
                shapes.append("unit")
            shapes += ["then", "tensor"] if fuel else []
            shape = draw(st.sampled_from(shapes), label="shape")
            if shape == "box":
                return cls.Box(
                    f"f_{draw(st.uuids()).hex}", north, south, west, east)
            if shape in ("id", "unit"):
                return cls.id(north) if shape == "id" else cls.unit(west)
            start, end = (west, east) if shape == "then" else (south, north)
            i, j = (draw(st.integers(0, len(side))) for side in (start, end))
            middle = draw(Ty.strategy(
                dom=start[:i].cod, cod=end[:j].cod,
                is_horizontal=shape == "tensor"))
            if shape == "then":
                above = cls.strategy(dom=north, cod=middle, left=west[i:],
                                     right=east[j:], fuel=fuel - 1)
                below = cls.strategy(dom=middle, cod=south, left=west[:i],
                                     right=east[:j], fuel=fuel - 1)
                return draw(above) >> draw(below)
            before = cls.strategy(dom=north[:j], cod=south[:i], left=west,
                                  right=middle, fuel=fuel - 1)
            after = cls.strategy(dom=north[j:], cod=south[i:], left=middle,
                                 right=east, fuel=fuel - 1)
            return draw(before) @ draw(after)
        return squares()

    def __init__(self, inside: monoidal.Diagram,
                 diagonal: Diagonal | str = Diagonal.NE_SW):
        super().__init__(inside, diagonal)
        self.dom, self.right, self.cod, self.left = self.sides()

    def sides(self) -> tuple[Ty, Ty, Ty, Ty]:
        """
        The four sides clockwise from north, ``(dom, right, cod, left)``,
        read off the boundary of the inside, so that ``sides()[side]`` gives
        the wires on that side, with ``side`` 0 for north up to 3 for west.
        Horizontal wires read from bottom to top, undaggered on either
        diagonal.

        Raises:
            AxiomError : When the boundary is not that of a square.
        """
        def cut(ty: Ty, horizontal_first: bool) -> tuple[Ty, Ty]:
            kinds = [x.is_horizontal for x in ty.inside]
            n = sum(kinds)
            k = n if horizontal_first else len(kinds) - n
            if kinds != sorted(kinds, reverse=horizontal_first):
                raise AxiomError(messages.NOT_A_SQUARE.format(
                    self.inside.dom, self.inside.cod))
            return ty[:k], ty[k:]
        if self.diagonal is Diagonal.NE_SW:
            left, dom = cut(self.inside.dom, True)
            cod, right = cut(self.inside.cod, False)
            return dom, right, cod, left
        dom, right = cut(self.inside.dom, False)
        left, cod = cut(self.inside.cod, True)
        return dom, right.dagger(), cod, left.dagger()

    @classmethod
    def id(cls, dom: Ty | None = None,
           diagonal: Diagonal | str = Diagonal.NE_SW) -> Diagram:
        """
        The identity on vertical wires, the unit of ``>>``, or on
        horizontal wires, the unit of ``@``.

        Parameters:
            dom : A type of vertical wires only or of undaggered horizontal
                wires only.
            diagonal : The diagonal of the identity.
        """
        dom, diagonal = Ty() if dom is None else dom, Diagonal(diagonal)
        if diagonal is Diagonal.NW_SE and any(
                x.is_horizontal for x in dom.inside):
            dom = dom.dagger()
        return cls(Staircase.id(dom), diagonal)

    @classmethod
    def unit(cls, left: Ty | None = None,
             diagonal: Diagonal | str = Diagonal.NE_SW) -> Diagram:
        """
        The identity on horizontal wires, the unit of ``@``, i.e. their
        :meth:`id`, since a type says which of its wires are horizontal.

        Parameters:
            left : A type of undaggered horizontal wires only.
            diagonal : The diagonal of the identity.

        Raises:
            AxiomError : When the type has a vertical wire.

        >>> L = Ty(Wire("L", is_horizontal=True))
        >>> assert Diagram.unit(L).sides() == (Ty(), L, Ty(), L)
        >>> Diagram.unit(Ty("X"))
        Traceback (most recent call last):
        ...
        discopy.utils.AxiomError: Expected horizontal wires only, got X.
        """
        if left is not None and not all(x.is_horizontal for x in left.inside):
            raise AxiomError(messages.NOT_HORIZONTAL.format(left))
        return cls.id(left, diagonal)


@Diagram.factory
class Box(Diagram):
    """
    A square with vertical wires ``dom`` on the north and ``cod`` on the
    south, and horizontal wires ``left`` on the west and ``right`` on the
    east, read from bottom to top. They are identities on the colours of
    the corners by default.

    Parameters:
        name : The name of the square.
        dom : Its vertical wires on the north.
        cod : Its vertical wires on the south.
        left : Its horizontal wires on the west.
        right : Its horizontal wires on the east.
        diagonal : The :class:`Diagonal` of the square, see :class:`Diagram`.

    Example
    -------
    >>> red, blue, green = map(Colour, ("red", "blue", "green"))
    >>> X = Ty(Wire("X", blue, blue))
    >>> L = Ty(Wire("L", red, blue, is_horizontal=True))
    >>> Y, R = Ty(Wire("Y", red, green)), Ty(Wire(
    ...     "R", green, blue, is_horizontal=True))
    >>> alpha = Box("alpha", X, Y, L, R)
    >>> print(alpha.inside.dom, "->", alpha.inside.cod)
    L @ X -> Y @ R
    >>> beta = Box("beta", X, Y, L, R, diagonal="NW-SE")
    >>> print(beta.inside.dom, "->", beta.inside.cod)
    X @ R[::-1] -> L[::-1] @ Y
    >>> assert alpha.sides() == beta.sides() == (X, R, Y, L)
    """
    def __init__(self, name: str, dom: Ty, cod: Ty,
                 left: Ty | None = None, right: Ty | None = None,
                 diagonal: Diagonal | str = Diagonal.NE_SW):
        diagonal = Diagonal(diagonal)
        west = Ty.id(dom.dom) if left is None else left
        east = Ty.id(dom.cod) if right is None else right
        self.name = name
        inside = Staircase.Box(name, glue(west, dom), glue(cod, east))\
            if diagonal is Diagonal.NE_SW else Staircase.Box(
                name, glue(dom, east.dagger()), glue(west.dagger(), cod))
        super().__init__(inside, diagonal)

    def __repr__(self):
        diagonal = "" if self.diagonal is Diagonal.NE_SW\
            else f", diagonal={self.diagonal.value!r}"
        return f"{factory_name(Box)}({self.name!r}, {self.dom!r}, "\
            f"{self.cod!r}, {self.left!r}, {self.right!r}{diagonal})"

    def __str__(self):
        return str(self.name)


export(__name__)
