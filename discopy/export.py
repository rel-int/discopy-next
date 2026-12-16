"""
The exports of an arrow as the images of functors out of the free category
whose boxes are its layers: :meth:`~discopy.cat.Arrow.__str__` is the image
of :data:`TEXT` in :class:`Text` and :meth:`~discopy.cat.Arrow.to_tree` that
of :data:`TREE` in :class:`Tree`, its ``factory`` added, so that an arrow
prints and serialises as it always did and :func:`~discopy.utils.loads`
reads every dump as before. The Lean export,
:func:`~discopy.lean.to_lean`, is a functor too, on the boxes of a diagram
rather than its layers.

A layer is a generator rather than the tensor of its boxes, so that a layer
of several boxes, e.g. one made by
:meth:`~discopy.monoidal.Diagram.foliation`, prints as one. The tensor of
:class:`Text` is that of diagrams, so on the layers of one box the functor
is a monoidal one:

>>> from discopy.monoidal import Box, Ty
>>> X, Y, Z = map(Ty, "XYZ")
>>> f, g = Box("f", X, Y), Box("g", Z, X)
>>> assert TEXT(f @ g) == TEXT(f) @ TEXT(g)
>>> assert TREE(f @ g) == TREE(f) @ TREE(g)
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
    Tree
    Export

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        merge

"""

from __future__ import annotations

from dataclasses import dataclass, replace
from typing import Any

from discopy import abc, cat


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


def merge(left: dict, right: dict) -> dict:
    """
    The tensor of the trees of two types, the unit being one with no wire.

    >>> from discopy.monoidal import Ty
    >>> X, Y = Ty("X"), Ty("Y")
    >>> assert merge(X.to_tree(), Y.to_tree()) == (X @ Y).to_tree()
    >>> assert merge(Ty().to_tree(), X.to_tree()) == X.to_tree()
    """
    if not left.get("inside"):
        return right
    if not right.get("inside"):
        return left
    return {"factory": left["factory"],
            "inside": left["inside"] + right["inside"]}


@dataclass(frozen=True)
class Tree(abc.MonoidalCategory[Any, "Tree"]):
    """
    A morphism of the category of serialised arrows: the tree of each layer,
    from the tree of a type to that of a type, i.e. the tree of an arrow
    without its ``factory``, which names the class of the arrow rather than
    anything the functor sees. Composition concatenates the layers and the
    tensor is that of diagrams, the first whiskered by the domain of the
    second, then the second by the codomain of the first, a type whiskered
    beside a type merged with it as :meth:`~discopy.monoidal.Layer.normalise`
    does. Plumbing that merges with a type, e.g. a
    :class:`~discopy.symmetric.Permutation`, is whiskered beside it, so the
    tensor is that of diagrams where types are the only plumbing. Plain
    arrows of :mod:`~discopy.cat` compose but have no tensor.

    Parameters:
        inside : The tree of each layer.
        dom : The tree of the domain.
        cod : The tree of the codomain.

    >>> from discopy.monoidal import Box, Ty
    >>> X, Y = Ty("X"), Ty("Y")
    >>> f, g = Box("f", X, Y), Box("g", Y, X)
    >>> assert TREE(f) @ TREE(g) == TREE(f @ g)
    >>> assert TREE(f) >> TREE(g) == TREE(f >> g)
    """
    inside: tuple[dict, ...]
    dom: dict
    cod: dict

    ob = dict

    @classmethod
    def id(cls, dom: dict) -> Tree:
        return cls((), dom, dom)

    def then(self, *others: Tree) -> Tree:
        if not others:
            return self
        layers = tuple(x for other in others for x in other.inside)
        return Tree(self.inside + layers, self.dom, others[-1].cod)

    def whisker(self, *, left: dict | None = None,
                right: dict | None = None) -> Tree:
        """ Each layer with the type ``left`` and ``right`` on either side. """
        left, right = left or {}, right or {}

        def whiskered(layer):
            if "inside" not in layer:
                raise TypeError("Only layer trees can be whiskered.")
            inside = list(layer["inside"])
            for side, index in ((left, 0), (right, -1)):
                if not side.get("inside"):
                    continue
                if inside[index].get("factory") == side["factory"]:
                    inside[index] = merge(side, inside[index]) if index == 0\
                        else merge(inside[index], side)
                else:
                    inside.insert(len(inside) if index else 0, side)
            return {**layer, "inside": inside}
        return Tree(tuple(map(whiskered, self.inside)),
                    merge(merge(left, self.dom), right),
                    merge(merge(left, self.cod), right))

    def tensor(self, *others: Tree) -> Tree:
        result = self
        for other in others:
            result = result.whisker(right=other.dom).then(
                other.whisker(left=result.cod))
        return result


class Export(cat.Functor):
    """
    A functor out of the free category whose boxes are the layers of an
    arrow, or its boxes when it has no layers: an arrow is sent to the
    identity on the image of its domain by ``ob_map``, composed with the
    image of each layer by ``ar_map``, its codomain the image of that of
    the arrow. Each boundary goes through ``ob_map`` even when it is itself
    an arrow, e.g. the rewrite a rewrite of rewrites starts from, whose
    tree need not be that of the layer next to it: equal rewrites have
    several trees, e.g. a step and the rewrite of its one layer.

    Parameters:
        ob_map : The image of an object.
        ar_map : The image of a layer.
        cod : The category of the images.

    The boxes of each layer, e.g. counted:

    >>> from discopy.monoidal import Box, Ty
    >>> count = Export(Label.of, lambda layer: Text(
    ...     (str(len(layer.boxes)), ), *map(Label.of, (layer.dom, layer.cod))),
    ...     Text)
    >>> X = Ty("X")
    >>> f = Box("f", X, X)
    >>> print(count(f @ f >> f @ X), "|", count((f @ f).foliation()))
    1 >> 1 >> 1 | 2
    """
    def __init__(self, ob_map, ar_map, cod):
        super().__init__(ob_map, ar_map, dom=cat.Arrow, cod=cod)

    def __call__(self, other):
        if not isinstance(other, cat.Arrow):
            return self.ob_map[other]
        return replace(self.cod.id(self.ob_map[other.dom]).then(
            *(self.ar_map[layer] for layer in other.inside)),
            cod=self.ob_map[other.cod])


TEXT = Export(
    Label.of, lambda layer: Text((str(layer), ), *map(
        Label.of, (layer.dom, layer.cod))), Text)
""" The functor printing an arrow, which :meth:`~discopy.cat.Arrow.__str__`
applies. """


TREE = Export(
    lambda x: x.to_tree(), lambda layer: Tree((layer.to_tree(), ), *(
        x.to_tree() for x in (layer.dom, layer.cod))), Tree)
""" The functor serialising an arrow, which
:meth:`~discopy.cat.Arrow.to_tree` applies. """
