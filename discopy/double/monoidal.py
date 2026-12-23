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

It is drawn with its horizontal wires from left to right, see
:mod:`~discopy.drawing.double`.

>>> X, L = Ty("X"), Ty(Wire("L", is_horizontal=True))
>>> alpha, beta, gamma, delta = (Box(n, X, X, L, L) for n in "αβγδ")
>>> ((alpha @ beta) >> (gamma @ delta)).draw(
...     doctest="docs/_static/double/grid.svg")

.. image:: /_static/double/grid.svg
    :align: center
"""

from __future__ import annotations

from enum import Enum
from typing import ClassVar, TYPE_CHECKING

from discopy import messages, monoidal
# pylint: disable-next=unused-import
from discopy.monoidal import Colour  # noqa: F401
from discopy.utils import (
    AxiomError, RichDisplay, category, factory_name, unbiased)

if TYPE_CHECKING:
    from discopy.drawing.double import Drawing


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


def glue(left, right):
    """
    The tensor of two types or diagrams, either of which may be the empty
    uncoloured ``Ty()`` of any level, which tensors with no coloured type.

    >>> X = Ty(Wire("X", Colour("red"), Colour("red")))
    >>> assert glue(Ty(), X) == X == glue(X, Ty())
    """
    for unit, other in ((left, right), (right, left)):
        if isinstance(unit, monoidal.Ty) and unit == unit.ar():
            return other
    return left @ right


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
        return type(self)(*map(self.mirror, reversed(self.boxes_or_types)))

    @classmethod
    def mirror(
            cls, x: monoidal.Ty | monoidal.Box) -> monoidal.Ty | monoidal.Box:
        """
        The mirror image of a component of a layer, see :meth:`flip`.

        >>> f = Staircase.Box("f", Ty("X"), Ty("Y", "Z"))
        >>> print(Layer.mirror(f).cod)
        Z[::-1] @ Y[::-1]
        """
        return x.dagger() if isinstance(x, monoidal.Ty)\
            else x.ar.Box(x.name, x.dom.dagger(), x.cod.dagger())

    def draw(self, sawtooth: bool = True, **params):
        """
        Draw the layer as a :class:`Staircase` of one layer, see
        :meth:`Staircase.draw`.
        """
        return self.boxes[0].ar((self, ), self.dom, self.cod).draw(
            sawtooth, **params)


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

    @property
    def diagonal(self) -> Diagonal | None:
        """ The diagonal of the staircase, ``None`` when it runs along both,
        i.e. has no horizontal wire.

        >>> L = Ty(Wire("L", is_horizontal=True))
        >>> assert Staircase.id(L).diagonal is Diagonal.NE_SW
        """
        return diagonal_of(self.dom) or diagonal_of(self.cod) or next(
            filter(None, (layer.diagonal for layer in self.inside)), None)

    def draw(self, sawtooth: bool = True, **params):
        """
        Draw the slice between the two staircases, its horizontal wires
        horizontal, see :mod:`~discopy.drawing.double`.

        Parameters:
            sawtooth : Whether to draw it so, or else as the monoidal diagram
                that encodes it, with its horizontal wires vertical.
            params : Passed to :func:`~discopy.drawing.backend.draw`.

        Example
        -------
        An L-shaped box.

        >>> X1, X2, Y = map(Ty, ("X1", "X2", "Y"))
        >>> L1, L2, R = (
        ...     Ty(Wire(x, is_horizontal=True)) for x in ("L1", "L2", "R"))
        >>> f = Staircase.Box("f", L1 @ X1 @ L2 @ X2, Y @ R)
        >>> f.draw(doctest="docs/_static/double/L-shape.svg")

        .. image:: /_static/double/L-shape.svg
            :align: center
        """
        if not sawtooth:
            return super().draw(**params)
        from discopy.drawing.double import Drawing
        return Drawing(self, self.diagonal or Diagonal.NE_SW).draw(**params)


class Diagram(RichDisplay):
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
    Staircase = Staircase
    ar: ClassVar[type[Diagram]]

    def __init__(self, inside: monoidal.Diagram,
                 diagonal: Diagonal | str = Diagonal.NE_SW):
        diagonal = Diagonal(diagonal)
        layers = tuple(
            self.Staircase.Layer(*layer.boxes_or_types, normalise=False)
            for layer in inside.inside)
        for found in [diagonal_of(inside.dom), diagonal_of(inside.cod)]\
                + [layer.diagonal for layer in layers]:
            if found not in (None, diagonal):
                raise AxiomError(messages.NOT_ONE_DIAGONAL.format(
                    diagonal.value, inside.dom, inside.cod))
        self.inside = self.Staircase(layers, inside.dom, inside.cod)
        self.diagonal = diagonal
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
        dom = cls.Staircase.ob() if dom is None else dom
        diagonal = Diagonal(diagonal)
        if diagonal is Diagonal.NW_SE and any(
                x.is_horizontal for x in dom.inside):
            dom = dom.dagger()
        return cls.ar(cls.Staircase.id(dom), diagonal)

    def assert_composable(self, other: Diagram) -> None:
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

    @unbiased
    def then(self, other: Diagram) -> Diagram:
        """
        The vertical composition of ``self`` above ``other``, i.e.
        ``self >> other``, whose ``dom`` is the ``cod`` of ``self``.

        Parameters:
            other : The square below.
        """
        self.assert_composable(other)
        if self.diagonal is Diagonal.NE_SW:
            inside = glue(other.left, self.inside)\
                >> glue(other.inside, self.right)
        else:
            inside = glue(self.inside, other.right.dagger())\
                >> glue(self.left.dagger(), other.inside)
        return self.ar(inside, self.diagonal)

    @unbiased
    def tensor(self, other: Diagram) -> Diagram:
        """
        The horizontal composition of ``self`` left of ``other``, i.e.
        ``self @ other``, whose ``left`` is the ``right`` of ``self``.

        Parameters:
            other : The square on the right.
        """
        self.assert_composable(other)
        if self.diagonal is Diagonal.NE_SW:
            inside = glue(self.inside, other.dom)\
                >> glue(self.cod, other.inside)
        else:
            inside = glue(self.dom, other.inside)\
                >> glue(self.inside, other.cod)
        return self.ar(inside, self.diagonal)

    __rshift__ = __llshift__ = lambda self, other: self.then(other)
    __lshift__ = __lrshift__ = lambda self, other: other.then(self)
    __matmul__ = lambda self, other: self.tensor(other)  # noqa: E731

    def flip(self) -> Diagram:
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
        inside = self.Staircase(
            tuple(layer.flip() for layer in self.inside.inside),
            self.inside.dom.dagger(), self.inside.cod.dagger())
        return self.ar(inside, self.diagonal.flip())

    def normal_form(self, **params) -> Diagram:
        """
        The diagram whose inside is in normal form, which decides equality
        up to the interchange law of double categories.
        """
        return self.ar(self.inside.normal_form(**params), self.diagonal)

    def to_drawing(self) -> Drawing:
        """ The image of the diagram under the double functor to
        :class:`~discopy.drawing.double.Drawing`.

        >>> f = Box("f", Ty("X"), Ty("X"))
        >>> assert (f >> f).to_drawing().height > f.to_drawing().height
        """
        from discopy.drawing.double import Drawing
        return Drawing(self.inside, self.diagonal)

    def draw(self, **params):
        """
        Draw the diagram with its horizontal wires from left to right.

        Parameters:
            params : Passed to :func:`~discopy.drawing.backend.draw`.

        Example
        -------
        >>> a, b, c, d = map(Colour, ("red", "lightblue", "wheat", "white"))
        >>> alpha = Box("alpha", Ty(Wire("X", a, b)), Ty(Wire("Y", c, d)),
        ...             Ty(Wire("L", c, a, is_horizontal=True)),
        ...             Ty(Wire("R", d, b, is_horizontal=True)))
        >>> alpha.draw(doctest="docs/_static/double/square.svg")

        .. image:: /_static/double/square.svg
            :align: center
        """
        return self.to_drawing().draw(**params)

    def __eq__(self, other):
        return isinstance(other, Diagram)\
            and (self.inside, self.diagonal) == (other.inside, other.diagonal)

    def __hash__(self):
        return hash((self.inside, self.diagonal))

    def __repr__(self):
        diagonal = "" if self.diagonal is Diagonal.NE_SW\
            else f", diagonal={self.diagonal.value!r}"
        return f"{factory_name(self.ar)}({self.inside!r}{diagonal})"


Diagram.ar = Diagram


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
        params : Passed to the box of its inside, e.g. ``color``.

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
                 diagonal: Diagonal | str = Diagonal.NE_SW, **params):
        diagonal = Diagonal(diagonal)
        west = dom.ar.id(dom.dom) if left is None else left
        east = dom.ar.id(dom.cod) if right is None else right
        self.name = name
        inside = self.Staircase.Box(
            name, glue(west, dom), glue(cod, east), **params)\
            if diagonal is Diagonal.NE_SW else self.Staircase.Box(
                name, glue(dom, east.dagger()), glue(west.dagger(), cod),
                **params)
        super().__init__(inside, diagonal)

    def __repr__(self):
        diagonal = "" if self.diagonal is Diagonal.NE_SW\
            else f", diagonal={self.diagonal.value!r}"
        return f"{factory_name(type(self))}({self.name!r}, {self.dom!r}, "\
            f"{self.cod!r}, {self.left!r}, {self.right!r}{diagonal})"

    def __str__(self):
        return str(self.name)
