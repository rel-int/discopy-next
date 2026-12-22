# -*- coding: utf-8 -*-

"""
The free double category, with ``>>`` as its vertical composition and ``@``
as its horizontal one.

A double category has objects, two kinds of arrows and squares, with wires
on all four sides of a box: an arrow is a wire running from top to bottom,
as in :mod:`discopy.monoidal`, and a proarrow is a :class:`Proarrow`, a
wire running from left to right, see :cite:t:`Myers16`. A :class:`Box` has
arrows ``dom`` on the north and ``cod`` on the south, and proarrows ``left``
on the west and ``right`` on the east.

A :class:`Diagram` is stored as its turn by an eighth of a turn
anticlockwise, see :cite:t:`Delpeuch19`: the coloured monoidal diagram
``inside`` from ``left @ dom`` to ``cod @ right``, whose colours are the
objects of the double category. So equality up to the interchange law is
the :meth:`~discopy.monoidal.Diagram.normal_form` of the inside.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Proarrow
    Diagram
    Box

Example
-------
A 2×2 grid of squares, read by rows or by columns, gives the same diagram
up to interchange.

>>> a, b, c, d, e, f, g, h, i = map(Colour, "abcdefghi")
>>> X1, X2 = Ty(Wire("X1", a, b)), Ty(Wire("X2", b, c))
>>> Y1, Y2 = Ty(Wire("Y1", d, e)), Ty(Wire("Y2", e, f))
>>> Z1, Z2 = Ty(Wire("Z1", g, h)), Ty(Wire("Z2", h, i))
>>> L1, M1, R1 = (Ty(Proarrow(n, x, y)) for n, x, y in [
...     ("L1", d, a), ("M1", e, b), ("R1", f, c)])
>>> L2, M2, R2 = (Ty(Proarrow(n, x, y)) for n, x, y in [
...     ("L2", g, d), ("M2", h, e), ("R2", i, f)])
>>> alpha, beta = Box("alpha", X1, Y1, L1, M1), Box("beta", X2, Y2, M1, R1)
>>> gamma, delta = Box("gamma", Y1, Z1, L2, M2), Box(
...     "delta", Y2, Z2, M2, R2)
>>> rows = (alpha @ beta) >> (gamma @ delta)
>>> columns = (alpha >> gamma) @ (beta >> delta)
>>> print(*rows.sides(), sep=", ")
X1 @ X2, R2 @ R1, Z1 @ Z2, L2 @ L1
>>> assert rows != columns and rows.normal_form() == columns.normal_form()
"""

from __future__ import annotations

from discopy import messages, monoidal
# pylint: disable-next=unused-import
from discopy.monoidal import Colour, Ty, Wire  # noqa: F401
from discopy.utils import AxiomError, factory_name, unbiased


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
    A diagram in the free double category, i.e. the coloured monoidal
    diagram ``inside`` from ``left @ dom`` to ``cod @ right``.

    Parameters:
        inside : A coloured monoidal diagram whose domain has its proarrows
            before its arrows and whose codomain its arrows before its
            proarrows.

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

    A slice whose input steps up after it steps right is not a diagram.

    >>> Diagram(monoidal.Diagram.id(X @ L))
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: Expected the boundary of a square, got \
X @ L -> X @ L.
    """
    def __init__(self, inside: monoidal.Diagram):
        def is_proarrow(x: Wire) -> bool:
            return isinstance(x, Proarrow)
        i = next((k for k, x in enumerate(inside.dom.inside)
                  if not is_proarrow(x)), len(inside.dom))
        j = next((k for k, x in enumerate(inside.cod.inside)
                  if is_proarrow(x)), len(inside.cod))
        self.inside = inside
        self.left, self.dom = inside.dom[:i], inside.dom[i:]
        self.cod, self.right = inside.cod[:j], inside.cod[j:]
        if any(map(is_proarrow, self.dom.inside))\
                or not all(map(is_proarrow, self.right.inside)):
            raise AxiomError(messages.NOT_A_SQUARE.format(
                inside.dom, inside.cod))

    def sides(self) -> tuple[Ty, Ty, Ty, Ty]:
        """
        The four sides clockwise from north, ``(dom, right, cod, left)``,
        so that ``sides()[side]`` gives the wires on that side, with
        ``side`` 0 for north up to 3 for west.
        """
        return self.dom, self.right, self.cod, self.left

    @classmethod
    def id(cls, dom: Ty | None = None) -> Diagram:
        """
        The identity on arrows, the unit of ``>>``, or on proarrows, the
        unit of ``@``.

        Parameters:
            dom : A type of arrows only or of proarrows only.
        """
        return cls(monoidal.Diagram.id(Ty() if dom is None else dom))

    @unbiased
    def then(self, other: Diagram) -> Diagram:
        """
        The vertical composition of ``self`` above ``other``, i.e.
        ``self >> other``, whose ``dom`` is the ``cod`` of ``self``.

        Parameters:
            other : The diagram below.
        """
        return Diagram(other.left @ self.inside >> other.inside @ self.right)

    @unbiased
    def tensor(self, other: Diagram) -> Diagram:
        """
        The horizontal composition of ``self`` left of ``other``, i.e.
        ``self @ other``, whose ``left`` is the ``right`` of ``self``.

        Parameters:
            other : The diagram on the right.
        """
        return Diagram(self.inside @ other.dom >> self.cod @ other.inside)

    __rshift__ = __llshift__ = lambda self, other: self.then(other)
    __lshift__ = __lrshift__ = lambda self, other: other.then(self)
    __matmul__ = lambda self, other: self.tensor(other)  # noqa: E731

    def normal_form(self, **params) -> Diagram:
        """
        The diagram whose inside is in normal form, which decides equality
        up to the interchange law of double categories.
        """
        return Diagram(self.inside.normal_form(**params))

    def __eq__(self, other):
        return isinstance(other, Diagram) and self.inside == other.inside

    def __hash__(self):
        return hash(self.inside)

    def __repr__(self):
        return f"{factory_name(Diagram)}({self.inside!r})"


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

    Example
    -------
    >>> red, blue, green = map(Colour, ("red", "blue", "green"))
    >>> X, L = Ty(Wire("X", blue, blue)), Ty(Proarrow("L", red, blue))
    >>> Y, R = Ty(Wire("Y", red, green)), Ty(Proarrow("R", green, blue))
    >>> alpha = Box("alpha", X, Y, L, R)
    >>> print(alpha.inside.dom, "->", alpha.inside.cod)
    L @ X -> Y @ R
    >>> print(*alpha.sides(), sep=", ")
    X, R, Y, L
    """
    def __init__(self, name: str, dom: Ty, cod: Ty,
                 left: Ty | None = None, right: Ty | None = None):
        left = Ty.id(dom.dom) if left is None else left
        right = Ty.id(dom.cod) if right is None else right
        self.name = name
        dom, cod = (x @ y if x and y else x or y
                    for x, y in [(left, dom), (cod, right)])
        super().__init__(monoidal.Box(name, dom, cod))

    def __repr__(self):
        return f"{factory_name(Box)}({self.name!r}, {self.dom!r}, "\
            f"{self.cod!r}, {self.left!r}, {self.right!r})"

    def __str__(self):
        return str(self.name)
