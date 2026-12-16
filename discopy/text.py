"""
:meth:`~discopy.cat.Arrow.__str__` prints the image of an arrow under the
functor :data:`TEXT` into :class:`Text`. Like :data:`~discopy.tree.TREE`,
it acts on layers, whereas :func:`~discopy.lean.to_lean` acts on boxes.

A layer is a generator rather than the tensor of its boxes, so that a layer
of several boxes, e.g. one made by
:meth:`~discopy.monoidal.Diagram.foliation`, prints as one. The tensor of
:class:`Text` is that of diagrams, so on the layers of one box the functor
is a monoidal one:

>>> from discopy.monoidal import Box, Ty
>>> X, Y, Z = map(Ty, "XYZ")
>>> f, g = Box("f", X, Y), Box("g", Z, X)
>>> assert TEXT(f @ g) == TEXT(f) @ TEXT(g)
>>> print(TEXT(f @ g))
f @ Z >> Y @ g

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Label
    Text

"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from discopy import abc, cat
from discopy.cat import _LayerFunctor
from discopy.utils import assert_iscomposable


@dataclass(frozen=True)
class Label:
    """
    An object of :class:`Text`: the string of a type, and whether it is the
    unit, which whiskering leaves out.

    Parameters:
        text : The string of the type.
        is_unit : Whether it is the unit.

    >>> print(Label("X") @ Label("Ty()", True) @ Label("Y"))
    X @ Y
    """
    text: str
    is_unit: bool = False

    @classmethod
    def of(cls, x) -> Label:
        """
        The label of an object, the unit when it is a type with no wire.

        >>> from discopy.monoidal import Ty
        >>> assert Label.of(Ty()) == Label("Ty()", True)
        """
        return cls(str(x), isinstance(x, cat.Ob) and not getattr(
            x, "inside", True))

    def tensor(self, *others: Label) -> Label:
        """ The tensor of labels, their strings joined by ``@``. """
        labels = (self, *others)
        parts = [x.text for x in labels if not x.is_unit]
        if parts:
            return Label(" @ ".join(parts))
        return next((x for x in labels if x.text), self)

    __matmul__ = tensor

    def __str__(self):
        return self.text


@dataclass(frozen=True)
class Text(abc.MonoidalCategory[Any, "Text"]):
    """
    A morphism of the category of printed arrows: the string of each layer,
    from a :class:`Label` to a :class:`Label`. Composition concatenates the
    layers and the tensor is that of diagrams, the first whiskered by the
    domain of the second, then the second by the codomain of the first.

    Parameters:
        inside : The string of each layer.
        dom : The domain.
        cod : The codomain.

    >>> X, Y = Label("X"), Label("Y")
    >>> f = Text(("f", ), X, Y)
    >>> print(f @ f, "|", Text.id(X))
    f @ X >> Y @ f | Id(X)
    """
    inside: tuple[str, ...]
    dom: Label
    cod: Label

    ob = Label

    @classmethod
    def id(cls, dom: Label) -> Text:
        return cls((), dom, dom)

    def then(self, *others: Text) -> Text:
        if not others:
            return self
        for left, right in zip((self, *others), others):
            assert_iscomposable(left, right)
        layers = tuple(x for other in others for x in other.inside)
        return Text(self.inside + layers, self.dom, others[-1].cod)

    def whisker(self, *, left: Label | None = None,
                right: Label | None = None) -> Text:
        """ Each layer with ``left`` and ``right`` on either side. """
        left, right = left or Label("", True), right or Label("", True)
        return Text(tuple(
            str(left @ Label(layer) @ right) for layer in self.inside),
            left @ self.dom @ right, left @ self.cod @ right)

    def tensor(self, *others: Text) -> Text:
        result = self
        for other in others:
            result = result.whisker(right=other.dom).then(
                other.whisker(left=result.cod))
        return result

    def __str__(self):
        return " >> ".join(self.inside) or f"Id({self.dom})"


TEXT = _LayerFunctor(Label.of, str, cod=Text)
""" The functor printing an arrow, which :meth:`~discopy.cat.Arrow.__str__`
applies. """
