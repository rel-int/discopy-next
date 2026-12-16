"""
:meth:`~discopy.cat.Arrow.to_tree` adds the arrow's ``factory`` to the
image of :data:`TREE` in :class:`Tree`. Each layer contributes one tree,
even when it contains several boxes. :func:`~discopy.utils.loads` reads
the resulting JSON.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Tree

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        merge
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from discopy import abc
from discopy.cat import _LayerFunctor
from discopy.utils import assert_iscomposable


def merge(left: dict, right: dict) -> dict:
    """
    The tensor of the trees of two types, the unit being one with no wire.

    >>> from discopy.monoidal import Ty
    >>> X, Y = Ty("X"), Ty("Y")
    >>> assert merge(X.to_tree(), Y.to_tree()) == (X @ Y).to_tree()
    >>> assert merge(Ty().to_tree(), X.to_tree()) == X.to_tree()
    """
    if not left:
        return right
    if not right:
        return left
    if not left.get("inside", left.get("n")):
        return right
    if not right.get("inside", right.get("n")):
        return left
    if "n" in left and "n" in right:
        return {"factory": left["factory"], "n": left["n"] + right["n"]}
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
        for left, right in zip((self, *others), others):
            assert_iscomposable(left, right)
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
                if not side.get("inside", side.get("n")):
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


TREE = _LayerFunctor(lambda x: x.to_tree(), lambda f: f.to_tree(), cod=Tree)
""" The functor serialising an arrow, which
:meth:`~discopy.cat.Arrow.to_tree` applies. """
