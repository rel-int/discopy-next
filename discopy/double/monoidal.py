# -*- coding: utf-8 -*-

"""
The free double category with pinwheel composites, with ``>>`` as its
vertical composition and ``@`` as its horizontal one.

A double category has objects, two kinds of arrows and squares, with wires
on all four sides of a box: an arrow is a wire running from top to bottom,
as in :mod:`~discopy.monoidal`, and a proarrow is a :class:`Proarrow`, a
wire running from left to right, see :cite:t:`Myers16`. A :class:`Box` has
arrows ``dom`` on the north and ``cod`` on the south, and proarrows ``left``
on the west and ``right`` on the east.

A :class:`Diagram` is stored as its turn by an eighth of a turn, see
:cite:t:`Delpeuch19`: a coloured monoidal diagram ``inside`` whose colours
are the objects of the double category. Its :class:`Diagonal` is the line
its slice runs along, which is not where its inputs come from:

* ``Diagonal.NE_SW``, the *up* 2-category, turned anticlockwise, with
  inputs north and west: its staircases step right on an arrow and up on
  a proarrow, from the south-west corner to the north-east one, and a
  square is ``left @ dom -> cod @ right``;
* ``Diagonal.NW_SE``, the *down* 2-category, turned clockwise, with inputs
  north and east: its staircases step down on a proarrow, daggered, from
  the north-west corner to the south-east one, and a square is
  ``dom @ right.dagger() -> left.dagger() @ cod``.

The two are mirror images: :meth:`Diagram.flip` reflects a diagram in the
vertical axis, which takes one diagonal to the other.

Any slice between two staircases of one diagonal is a diagram, i.e. a
parallelogram polyomino, whether or not it :attr:`~Diagram.is_square`. So a
pinwheel of squares, which no sequence of ``>>`` and ``@`` composes, is a
diagram too: free 2-categories are the free double categories with
pinwheel composites (:cite:t:`Delpeuch19`, §6). Equality up to the
interchange law is the :meth:`~Diagram.normal_form` of the inside.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Diagonal
    Proarrow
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
>>> L1, M1, R1 = (Ty(Proarrow(n, x, y)) for n, x, y in [
...     ("L1", d, a), ("M1", e, b), ("R1", f, c)])
>>> L2, M2, R2 = (Ty(Proarrow(n, x, y)) for n, x, y in [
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

from discopy import messages, monoidal
# pylint: disable-next=unused-import
from discopy.monoidal import Colour, Ty, Wire  # noqa: F401
from discopy.utils import AxiomError, factory_name, unbiased


class Diagonal(Enum):
    """
    The diagonal a slice runs along: ``NE_SW`` for the up 2-category, with
    inputs north and west, ``NW_SE`` for the down one, with inputs north
    and east.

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


def glue(left, right):
    """
    The tensor of two types or diagrams, either of which may be the empty
    uncoloured ``Ty()``, which tensors with no coloured type.

    >>> X = Ty(Wire("X", Colour("red"), Colour("red")))
    >>> assert glue(Ty(), X) == X == glue(X, Ty())
    """
    return right if left == Ty() else left if right == Ty() else left @ right


class Proarrow(Wire):
    """
    A proarrow, i.e. a side wire, drawn from left to right. Its colours are
    those of the regions below and above it.

    >>> red, blue = Colour("red"), Colour("blue")
    >>> L = Proarrow("L", red, blue)
    >>> assert L != Wire("L", red, blue) and L.dagger().dagger() == L
    """


class Diagram:
    """
    A diagram in the free double category with pinwheel composites, i.e. a
    slice between two staircases of one ``diagonal``, stored as the
    coloured monoidal diagram ``inside``.

    Parameters:
        inside : The eighth turn of the diagram.
        diagonal : :attr:`Diagonal.NE_SW`, with inputs north and west and
            its proarrows as they are, or :attr:`Diagonal.NW_SE`, with
            inputs north and east and its proarrows daggered.

    Example
    -------
    The identity on an arrow is the unit of ``>>``, and that on a proarrow
    the unit of ``@``.

    >>> red = Colour("red")
    >>> X, L = Ty(Wire("X", red, red)), Ty(Proarrow("L", red, red))
    >>> alpha = Box("alpha", X, X, L, L)
    >>> assert Diagram.id(X) >> alpha == alpha == Diagram.id(L) @ alpha
    >>> print(*Diagram.id(L).sides(), sep=", ")
    Ty.id(red), L, Ty.id(red), L

    A slice need not be a square, but its boundary must not zigzag, i.e.
    mix proarrows of the two diagonals.

    >>> assert not Diagram(monoidal.Diagram.id(L @ X)).is_square
    >>> Diagram(monoidal.Diagram.id(L @ L.dagger()))
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: Expected proarrows along the NE-SW \
diagonal, got L @ L[::-1] -> L @ L[::-1].
    """
    def __init__(self, inside: monoidal.Diagram,
                 diagonal: Diagonal | str = Diagonal.NE_SW):
        diagonal = Diagonal(diagonal)
        for x in inside.dom.inside + inside.cod.inside:
            if isinstance(x, Proarrow)\
                    and x.is_dagger != (diagonal is Diagonal.NW_SE):
                raise AxiomError(messages.NOT_ONE_DIAGONAL.format(
                    diagonal.value, inside.dom, inside.cod))
        self.inside, self.diagonal = inside, diagonal

    def sides(self) -> tuple[Ty, Ty, Ty, Ty]:
        """
        The four sides of a square clockwise from north,
        ``(dom, right, cod, left)``, so that ``sides()[side]`` gives the
        wires on that side, with ``side`` 0 for north up to 3 for west.
        Proarrows read from bottom to top, undaggered on either diagonal.

        Raises:
            AxiomError : When the diagram :attr:`is_square` does not hold.
        """
        def split(ty: Ty, proarrows_first: bool) -> tuple[Ty, Ty]:
            kinds = [isinstance(x, Proarrow) for x in ty.inside]
            n = sum(kinds)
            k = n if proarrows_first else len(kinds) - n
            if kinds != sorted(kinds, reverse=proarrows_first):
                raise AxiomError(messages.NOT_A_SQUARE.format(
                    self.inside.dom, self.inside.cod))
            return ty[:k], ty[k:]
        if self.diagonal is Diagonal.NE_SW:
            left, dom = split(self.inside.dom, True)
            cod, right = split(self.inside.cod, False)
            return dom, right, cod, left
        dom, right = split(self.inside.dom, False)
        left, cod = split(self.inside.cod, True)
        return dom, right.dagger(), cod, left.dagger()

    @property
    def is_square(self) -> bool:
        """
        Whether the boundary of the diagram is that of a square, i.e. one
        step west and north on its input and one south and east on its
        output, so that it has :meth:`sides`.

        >>> red = Colour("red")
        >>> X, L = Ty(Wire("X", red, red)), Ty(Proarrow("L", red, red))
        >>> assert Box("f", X, X, L, L).is_square
        >>> assert not Diagram(monoidal.Box("f", L @ X @ L, X)).is_square
        """
        try:
            self.sides()
        except AxiomError:
            return False
        return True

    dom = property(lambda self: self.sides()[0], doc="The north side.")
    right = property(lambda self: self.sides()[1], doc="The east side.")
    cod = property(lambda self: self.sides()[2], doc="The south side.")
    left = property(lambda self: self.sides()[3], doc="The west side.")

    @classmethod
    def id(cls, dom: Ty | None = None,
           diagonal: Diagonal | str = Diagonal.NE_SW) -> Diagram:
        """
        The identity on arrows, the unit of ``>>``, or on proarrows, the
        unit of ``@``.

        Parameters:
            dom : A type of arrows only or of undaggered proarrows only.
            diagonal : The diagonal of the identity.
        """
        dom, diagonal = Ty() if dom is None else dom, Diagonal(diagonal)
        if diagonal is Diagonal.NW_SE and any(
                isinstance(x, Proarrow) for x in dom.inside):
            dom = dom.dagger()
        return cls(monoidal.Diagram.id(dom), diagonal)

    def assert_composable(self, other: Diagram) -> None:
        """
        Raise :class:`AxiomError` unless both diagrams are squares of the
        same diagonal.

        >>> red = Colour("red")
        >>> X = Ty(Wire("X", red, red))
        >>> Diagram.id(X).assert_composable(Diagram.id(X, "NW-SE"))
        Traceback (most recent call last):
        ...
        discopy.utils.AxiomError: Expected proarrows along the NE-SW \
diagonal, got X -> X.
        """
        if self.diagonal is not other.diagonal:
            raise AxiomError(messages.NOT_ONE_DIAGONAL.format(
                self.diagonal.value, other.inside.dom, other.inside.cod))
        self.sides(), other.sides()

    @unbiased
    def then(self, other: Diagram) -> Diagram:
        """
        The vertical composition of the square ``self`` above the square
        ``other``, i.e. ``self >> other``, whose ``dom`` is the ``cod`` of
        ``self``.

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
        return Diagram(inside, self.diagonal)

    @unbiased
    def tensor(self, other: Diagram) -> Diagram:
        """
        The horizontal composition of the square ``self`` left of the
        square ``other``, i.e. ``self @ other``, whose ``left`` is the
        ``right`` of ``self``.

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
        return Diagram(inside, self.diagonal)

    __rshift__ = __llshift__ = lambda self, other: self.then(other)
    __lshift__ = __lrshift__ = lambda self, other: other.then(self)
    __matmul__ = lambda self, other: self.tensor(other)  # noqa: E731

    def flip(self) -> Diagram:
        """
        The mirror image of a diagram in the vertical axis, along the other
        :class:`Diagonal`: each layer of the inside in the reverse order,
        each wire daggered and each box mirrored. It is an involutive
        isomorphism from the up 2-category to the down one with its
        horizontal composition reversed, i.e. ``(f @ g).flip()`` is
        ``g.flip() @ f.flip()`` while ``>>`` is kept. A square's ``left``
        and ``right`` change places and its arrows are daggered.

        Example
        -------
        >>> red, blue, green = map(Colour, ("red", "blue", "green"))
        >>> X, L = Ty(Wire("X", blue, blue)), Ty(Proarrow("L", red, blue))
        >>> Y, R = Ty(Wire("Y", red, green)), Ty(Proarrow("R", green, blue))
        >>> alpha = Box("alpha", X, Y, L, R)
        >>> assert alpha.flip() == Box("alpha", X.dagger(), Y.dagger(), R, L,
        ...                            diagonal="NW-SE")
        >>> assert alpha.flip().flip() == alpha
        """
        def mirror(box: monoidal.Box) -> monoidal.Diagram:
            return monoidal.Box(box.name, box.dom.dagger(), box.cod.dagger())
        inside = monoidal.Diagram.id(self.inside.dom.dagger())
        for layer in self.inside.inside:
            items = [monoidal.Diagram.id(x.dagger()) if isinstance(x, Ty)
                     else mirror(x) for x in reversed(layer.boxes_or_types)
                     if x != Ty()]
            head, *tail = items
            inside = inside >> head.tensor(*tail)
        return Diagram(inside, self.diagonal.flip())

    def normal_form(self, **params) -> Diagram:
        """
        The diagram whose inside is in normal form, which decides equality
        up to the interchange law of double categories.
        """
        return Diagram(self.inside.normal_form(**params), self.diagonal)

    def __eq__(self, other):
        return isinstance(other, Diagram)\
            and (self.inside, self.diagonal) == (other.inside, other.diagonal)

    def __hash__(self):
        return hash((self.inside, self.diagonal))

    def __repr__(self):
        diagonal = "" if self.diagonal is Diagonal.NE_SW\
            else f", diagonal={self.diagonal.value!r}"
        return f"{factory_name(Diagram)}({self.inside!r}{diagonal})"


class Box(Diagram):
    """
    A square with arrows ``dom`` on the north and ``cod`` on the south,
    and proarrows ``left`` on the west and ``right`` on the east, read from
    bottom to top. They are identities on the colours of the corners by
    default.

    Parameters:
        name : The name of the square.
        dom : Its arrows on the north.
        cod : Its arrows on the south.
        left : Its proarrows on the west.
        right : Its proarrows on the east.
        diagonal : The :class:`Diagonal` of the square, see :class:`Diagram`.

    Example
    -------
    >>> red, blue, green = map(Colour, ("red", "blue", "green"))
    >>> X, L = Ty(Wire("X", blue, blue)), Ty(Proarrow("L", red, blue))
    >>> Y, R = Ty(Wire("Y", red, green)), Ty(Proarrow("R", green, blue))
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
        left = Ty.id(dom.dom) if left is None else left
        right = Ty.id(dom.cod) if right is None else right
        self.name = name
        inside = monoidal.Box(name, glue(left, dom), glue(cod, right))\
            if diagonal is Diagonal.NE_SW else monoidal.Box(
                name, glue(dom, right.dagger()), glue(left.dagger(), cod))
        super().__init__(inside, diagonal)

    def __repr__(self):
        diagonal = "" if self.diagonal is Diagonal.NE_SW\
            else f", diagonal={self.diagonal.value!r}"
        return f"{factory_name(Box)}({self.name!r}, {self.dom!r}, "\
            f"{self.cod!r}, {self.left!r}, {self.right!r}{diagonal})"

    def __str__(self):
        return str(self.name)
