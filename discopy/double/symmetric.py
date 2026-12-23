# -*- coding: utf-8 -*-

"""
The free symmetric double category, i.e. double diagrams whose plumbing can
permute wires, see :mod:`~discopy.double.monoidal`.

A :class:`Permutation` goes from a staircase to another with the same wires,
vertical and horizontal, in any order. It is drawn with its horizontal wires
from left to right, as every wire around it. As in
:mod:`~discopy.symmetric`, the wires of a swap have the same colour on both
sides, so that they cross inside one region.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Layer
    Staircase
    Permutation
    Swap
    Diagram
    Box

Example
-------
A horizontal wire crosses a vertical one in a square, the crossing cell of
:cite:t:`Nester20`:

>>> X, L = Ty("X"), Ty(Wire("L", is_horizontal=True))
>>> crossing = Diagram(Staircase.swap(L, X))
>>> assert crossing.sides() == (X, L, X, L)
>>> crossing.draw(doctest="docs/_static/double/crossing.svg")

.. image:: /_static/double/crossing.svg
    :align: center

Its inverse goes between two staircases that are not the sides of a square:

>>> Staircase.swap(X, L).draw(doctest="docs/_static/double/uncrossing.svg")

.. image:: /_static/double/uncrossing.svg
    :align: center

A permutation of the wires of a staircase:

>>> def H(name):
...     return Ty(Wire(name, is_horizontal=True))
>>> stairs = H("L1") @ Ty("X1") @ H("L2") @ Ty("X2")
>>> perm = Permutation(stairs, [2, 3, 0, 1])
>>> print(perm.cod)
L2 @ X2 @ L1 @ X1
>>> perm.draw(doctest="docs/_static/double/permutation.svg")

.. image:: /_static/double/permutation.svg
    :align: center

It is plumbing, so boxes compose with it as they do with an identity:

>>> f = Staircase.Box("f", H("L"), stairs)
>>> g = Staircase.Box("g", H("L2") @ Ty("X2") @ H("L1"), Ty("Y") @ H("R"))
>>> (f >> perm >> g @ Ty("X1")).draw(
...     doctest="docs/_static/double/boxes-and-permutation.svg")

.. image:: /_static/double/boxes-and-permutation.svg
    :align: center
"""

from __future__ import annotations

from discopy import symmetric
from discopy.cat import category
from discopy.double import monoidal
# pylint: disable-next=unused-import
from discopy.double.monoidal import (  # noqa: F401
    Colour, Diagonal, Ty, Wire)
from discopy.utils import export


class Layer(symmetric.Layer, monoidal.Layer):
    """
    A layer of a :class:`Staircase`, whose plumbing can permute wires.

    Example
    -------
    >>> X, L, M = Ty("X"), *(
    ...     Ty(Wire(x, is_horizontal=True)) for x in ("L", "M"))
    >>> layer = Layer(Permutation(L @ X @ M, [1, 2, 0]))
    >>> print(layer.flip().dom, "->", layer.flip().cod)
    M[::-1] @ X[::-1] @ L[::-1] -> L[::-1] @ M[::-1] @ X[::-1]
    >>> assert layer.flip().flip() == layer
    """
    @classmethod
    def mirror(cls, x):
        """ The mirror image of a component, which reverses the wires of a
        permutation, see :meth:`flip`. """
        if not isinstance(x, symmetric.Permutation):
            return super().mirror(x)
        last = len(x.perm) - 1
        return x.ar.Permutation(
            x.dom.dagger(), [last - i for i in reversed(x.perm)])


@category
class Staircase(monoidal.Staircase, symmetric.Diagram):
    """
    A symmetric diagram between two staircases.

    Example
    -------
    >>> X, L = Ty("X"), Ty(Wire("L", is_horizontal=True))
    >>> assert Staircase.swap(L, X)[::-1] == Staircase.swap(X, L)
    >>> assert isinstance(Staircase.swap(L, X), Swap)
    """
    ob = Ty
    Layer = Layer


class Diagram(monoidal.Diagram):
    """
    A square diagram in the free symmetric double category, whose inside is
    a :class:`Staircase` with permutations.

    Example
    -------
    A crossing composes with the squares beside and below it.

    >>> X, L = Ty("X"), Ty(Wire("L", is_horizontal=True))
    >>> crossing, f = Diagram(Staircase.swap(L, X)), Box("f", X, X, L, L)
    >>> grid = (crossing @ f) >> (f @ crossing)
    >>> assert grid.sides() == (X @ X, L @ L, X @ X, L @ L)
    >>> grid.draw(doctest="docs/_static/double/crossing-grid.svg")

    .. image:: /_static/double/crossing-grid.svg
        :align: center
    """
    Staircase = Staircase


Diagram.ar = Diagram


class Box(monoidal.Box, Diagram):
    """
    A square of a symmetric double category, see
    :class:`double.monoidal.Box <discopy.double.monoidal.Box>`.

    >>> f = Box("f", Ty("X"), Ty("Y"))
    >>> assert isinstance(f >> Box("g", Ty("Y"), Ty("X")), Diagram)
    """


export(__name__)
