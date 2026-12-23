# -*- coding: utf-8 -*-

"""
The free rigid double category, i.e. double diagrams whose plumbing can bend
wires back, see :mod:`~discopy.double.monoidal`.

Every wire has a left and a right adjoint, whether it is vertical or
horizontal, and a :class:`Cup` or a :class:`Cap` joins it to one of them. As in
:mod:`~discopy.rigid`, the winding number of a wire counts half turns. A
quarter turn is another matter: it would join a vertical wire to a horizontal
one, a companion or a conjoint in the sense of :cite:t:`Myers16`.

A cup or a cap is drawn as two rounded corners joined by a straight wire, see
:mod:`~discopy.drawing.double`.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Wire
    Ty
    Layer
    Staircase
    Cup
    Cap
    Diagram
    Box

Example
-------
The cup of a vertical wire comes back up and that of a horizontal one comes
back to the left. Both are squares:

>>> X, L = Ty("X"), Ty(Wire("L", is_horizontal=True))
>>> cup, turn = (Diagram(Staircase.cups(x, x.r)) for x in (X, L))
>>> assert cup.sides() == (X @ X.r, Ty(), Ty(), Ty())
>>> assert turn.sides() == (Ty(), Ty(), Ty(), L @ L.r)
>>> cup.draw(doctest="docs/_static/double/cup.svg")

.. image:: /_static/double/cup.svg
    :align: center

>>> turn.draw(doctest="docs/_static/double/horizontal-cup.svg")

.. image:: /_static/double/horizontal-cup.svg
    :align: center

The snake equations hold in both directions:

>>> for x in (X, L):
...     snake = Staircase.caps(x, x.l) @ x >> x @ Staircase.cups(x.l, x)
...     assert snake.normal_form() == Staircase.id(x)
>>> snake.draw(doctest="docs/_static/double/horizontal-snake.svg")

.. image:: /_static/double/horizontal-snake.svg
    :align: center

The cups of a whole staircase are nested, a horizontal one around a vertical
one and so on:

>>> def H(name):
...     return Ty(Wire(name, is_horizontal=True))
>>> stairs = H("L1") @ Ty("X1") @ H("L2")
>>> Staircase.cups(stairs, stairs.r).draw(
...     doctest="docs/_static/double/nested-cups.svg")

.. image:: /_static/double/nested-cups.svg
    :align: center
"""

from __future__ import annotations

from discopy import monoidal as planar, rigid
from discopy.cat import category
from discopy.double import monoidal
# pylint: disable-next=unused-import
from discopy.double.monoidal import Colour, Diagonal  # noqa: F401
from discopy.utils import export


class Wire(monoidal.Wire, rigid.Wire):
    """
    A wire of a double category with adjoints on either side.

    Its :meth:`dagger` is its mirror image, which exchanges left and right
    adjoints, see :meth:`Layer.flip`.

    Parameters:
        name : The name of the wire.
        dom : The colour on its left, or below it when horizontal.
        cod : The colour on its right, or above it when horizontal.
        is_dagger : Whether the wire is daggered.
        is_horizontal : Whether the wire is horizontal.
        z : The winding number, in half turns.

    Example
    -------
    >>> red, blue = Colour("red"), Colour("blue")
    >>> L = Wire("L", red, blue, is_horizontal=True)
    >>> assert L.l.r == L == L.r.l and L.l != L.r and L.r.is_horizontal
    >>> assert L.r.dagger() == L.dagger().l and L.r.dagger().dagger() == L.r
    >>> from discopy import double
    >>> assert eval(repr(L.r)) == L.r and str(L.r.dagger()) == "L[::-1].l"
    """
    serialised_attrs = monoidal.Wire.serialised_attrs + ("z", )

    # pylint: disable-next=super-init-not-called,too-many-arguments
    def __init__(self, name: str, dom: Colour | None = None,
                 cod: Colour | None = None, is_dagger: bool = False,
                 is_horizontal: bool = False, *, z: int = 0):
        self.is_horizontal, self.z = is_horizontal, z
        planar.Wire.__init__(self, name, dom, cod, is_dagger)

    def wind(self, z: int, is_dagger: bool | None = None) -> Wire:
        """
        The wire with another winding number, its colours exchanged for each
        half turn and once more when it is daggered.

        >>> X = Wire("X", Colour("red"), Colour("blue"))
        >>> assert X.wind(1) == X.r and X.wind(0, is_dagger=True) == X[::-1]
        """
        is_dagger = self.is_dagger if is_dagger is None else is_dagger
        is_odd = (z - self.z + is_dagger - self.is_dagger) % 2
        dom, cod = (self.cod, self.dom) if is_odd else (self.dom, self.cod)
        return type(self)(
            self.name, dom, cod, is_dagger, self.is_horizontal, z=z)

    l = property(lambda self: self.wind(self.z - 1))
    r = property(lambda self: self.wind(self.z + 1))

    def dagger(self) -> Wire:
        """ The mirror image of the wire. """
        result = self.wind(self.z, not self.is_dagger)
        result.z = -self.z
        return result

    def atoms(self) -> list[Wire]:
        """
        The wire that its string winds and daggers.

        >>> X = Wire("X")
        >>> assert X.r.dagger().atoms() == [X]
        """
        return [self.wind(0, is_dagger=False)]

    def __eq__(self, other):
        return monoidal.Wire.__eq__(self, other) and self.z == other.z

    def __hash__(self):
        return hash((monoidal.Wire.__hash__(self), self.z))

    def __repr__(self):
        z = f", z={self.z}" if self.z else ""
        horizontal = ", is_horizontal=True" if self.is_horizontal else ""
        return planar.Wire.__repr__(self)[:-1] + horizontal + z + ")"

    def __str__(self):
        return planar.Wire.__str__(self) + (
            -self.z * ".l" if self.z < 0 else self.z * ".r")

    def to_tree(self):
        tree = planar.Wire.to_tree(self)
        return tree | {key: value for key, value in [
            ("is_horizontal", self.is_horizontal), ("z", self.z)] if value}

    @classmethod
    def from_tree(cls, tree):
        wire = planar.Wire.from_tree.__func__(cls, tree)
        wire.is_horizontal = tree.get("is_horizontal", False)
        wire.z = tree.get("z", 0)
        return wire


@category
class Ty(monoidal.Ty, rigid.Ty):
    """
    A type of a rigid double category. The adjoint of a staircase is a
    staircase along the same diagonal.

    Example
    -------
    >>> X, L = Ty("X"), Ty(Wire("L", is_horizontal=True))
    >>> assert (L @ X).r == X.r @ L.r and (L @ X).r.l == L @ X
    >>> assert monoidal.diagonal_of((L @ X).r) is Diagonal.NE_SW
    """
    Atom = Wire


class Layer(rigid.Layer, monoidal.Layer):
    """
    A layer of a :class:`Staircase` that can be rotated by a half turn.

    Example
    -------
    >>> X, L = Ty("X"), Ty(Wire("L", is_horizontal=True))
    >>> layer = Layer(Cup(L, L.r), X)
    >>> print(layer.flip().dom, "->", layer.flip().cod)
    X[::-1] @ L[::-1].l @ L[::-1] -> X[::-1]
    >>> assert layer.flip().flip() == layer == layer.r.l
    """
    @classmethod
    def mirror(cls, x):
        """ The mirror image of a component, a cup for a cup and a cap for a
        cap, see :meth:`flip`. """
        for factory in (rigid.Cup, rigid.Cap):
            if isinstance(x, factory):
                return getattr(x.ar, factory.__name__)(
                    x.right.dagger(), x.left.dagger())
        return super().mirror(x)


@category
class Staircase(monoidal.Staircase, rigid.Diagram):
    """
    A rigid diagram between two staircases.

    Example
    -------
    >>> X, L = Ty("X"), Ty(Wire("L", is_horizontal=True))
    >>> f = Staircase.Box("f", L @ X, X)
    >>> assert f.r.dom == X.r and f.r.cod == X.r @ L.r and f.r.l == f
    """
    ob = Ty
    Layer = Layer


Cup, Cap = Staircase.Cup, Staircase.Cap


class Diagram(monoidal.Diagram):
    """
    A square diagram in the free rigid double category, whose inside is a
    :class:`Staircase` with cups and caps.

    Example
    -------
    Two squares whose horizontal wires meet through a cup.

    >>> X, L = Ty("X"), Ty(Wire("L", is_horizontal=True))
    >>> f, g = Box("f", X, X, right=L), Box("g", X, X, right=L.r)
    >>> back = (g >> f) @ Diagram(Staircase.cups(L, L.r))
    >>> assert back.sides() == (X, Ty(), X, Ty())
    >>> back.draw(doctest="docs/_static/double/back.svg")

    .. image:: /_static/double/back.svg
        :align: center
    """
    Staircase = Staircase


Diagram.ar = Diagram


class Box(monoidal.Box, Diagram):
    """
    A square of a rigid double category, see
    :class:`double.monoidal.Box <discopy.double.monoidal.Box>`.

    >>> f = Box("f", Ty("X"), Ty("Y"))
    >>> assert isinstance(f >> Box("g", Ty("Y"), Ty("X")), Diagram)
    """


export(__name__)
