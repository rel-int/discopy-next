# -*- coding: utf-8 -*-

"""
A pregroup grammar is a free rigid category with words as boxes.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ty
    Diagram
    Box
    Cup
    Cap
    Word
    Functor

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        eager_parse
        brute_force
"""

from discopy import messages, rigid
from discopy.cat import category
from discopy.utils import AxiomError, export, deprecated_alias
from discopy.lambek import thue
from discopy.rigid import Wire  # noqa: F401  pylint: disable=unused-import


@category
class Ty(rigid.Ty):
    """
    A pregroup type is a rigid type.

    Parameters:
        inside (tuple[Wire, ...]) : The objects inside the type.

    Note
    ----
    In order to define more general DisCoCat diagrams, pregroup types accept
    cups and caps with the adjoint on the wrong side, but still raise an
    ``AxiomError`` for types that are not adjoints at all.

    Example
    -------
    >>> n = Ty("n")
    >>> n.assert_isadjoint(n.l)
    >>> n.assert_isadjoint(n.r)
    >>> assert Cup(n, n.l).dom == n @ n.l
    >>> Cup(n, n)
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: n and n are not adjoints.
    """
    def assert_isadjoint(self, other):
        """
        Raise ``AxiomError`` if two pregroup types are not adjoints.

        Parameters:
            other : The alleged right adjoint.
        """
        if self.r != other and self != other.r:
            raise AxiomError(messages.NOT_ADJOINT.format(self, other))


@category
class Diagram(rigid.Diagram):
    """
    A pregroup diagram is a rigid diagram with :class:`Word` boxes, planar
    and non-symmetric: a reduction is grammatical only if its cups do not
    cross, and ``n.l`` and ``n.r`` stay distinct, so there is no swap. The
    spiders of DisCoCat come after a functor into a hypergraph or a tensor
    semantics.

    Parameters:
        inside (tuple[rigid.Layer, ...]) : The layers of the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.

    Example
    -------
    >>> s, n = Ty("s"), Ty("n")
    >>> Alice, Bob = Word("Alice", n), Word("Bob", n)
    >>> loves = Word("loves", n.r @ s @ n.l)
    >>> grammar = Cup(n, n.r) @ Id(s) @ Cup(n.l, n)
    >>> sentence = grammar << Alice @ loves @ Bob
    >>> print(sentence[:4])
    Alice >> n @ loves >> n @ n.r @ s @ n.l @ Bob >> Cup(n, n.r) @ s @ n.l @ n
    >>> from discopy import tensor
    >>> ob = {s: 1, n: 2}
    >>> ar = {Alice: [1, 0], loves: [0, 1, 1, 0], Bob: [0, 1]}
    >>> F = tensor.Functor(ob, ar, dom=Diagram, dtype=bool)
    >>> assert F(sentence)
    """
    ob = Ty

    def normal_form(self, **params):
        """
        Applies normal form to a pregroup diagram of the form
        ``word @ ... @ word >> wires`` by normalising words and wires
        seperately before combining them, so it can be drawn with :meth:`draw`.

        A foliated diagram is split into staircases first.

        Example
        -------
        >>> s, n = Ty("s"), Ty("n")
        >>> Alice, Bob = Word("Alice", n), Word("Bob", n)
        >>> loves = Word("loves", n.r @ s @ n.l)
        >>> sentence = Alice @ loves @ Bob >> Cup(n, n.r) @ s @ Cup(n.l, n)
        >>> assert sentence.foliation().normal_form() == sentence.normal_form()
        """
        if any(len(layer.boxes) > 1 for layer in self.inside):
            return self.to_staircases().normal_form(**params)
        words, is_pregroup = self.id(), True
        for layer in self.inside:
            (box, offset), = layer.boxes_and_offsets
            left, right = layer.dom[:offset], layer.dom[offset + len(box.dom):]
            if isinstance(box, Word):
                if left != words.cod or right:
                    is_pregroup = False
                    break
                words = words @ box
            else:
                break

        wires = self[len(words):]
        is_pregroup = is_pregroup and all(
            isinstance(box, (Diagram.Cup, Diagram.Cap))
            for box in wires.boxes)
        if not is_pregroup or not words.cod:
            return super().normal_form(**params)
        return super(Diagram, words).normal_form(**params)\
            >> super(Diagram, wires).normal_form(**params)

    @classmethod
    def fa(cls, left, right):
        return left @ cls.cups(right.l, right)

    @classmethod
    def ba(cls, left, right):
        return cls.cups(left, left.r) @ right

    @classmethod
    def fc(cls, left, middle, right):
        return left @ cls.cups(middle.l, middle) @ right.l

    @classmethod
    def bc(cls, left, middle, right):
        return left.r @ cls.cups(middle, middle.r) @ right


@Diagram.extend
class Box(rigid.Box, Diagram):
    """
    A pregroup box is a rigid box in a pregroup diagram.
    """


class Word(thue.Word, Box):
    """
    A word is a rigid box with a ``name``, a grammatical type as ``cod`` and
    an optional domain ``dom``.
    """
    serialised_attrs = thue.Word.serialised_attrs + ("z", )

    def __init__(self, name: str, cod: rigid.Ty, dom: rigid.Ty = Ty(),
                 **params):
        Box.__init__(self, name, dom, cod, **params)

    dagger = Box.dagger


class Functor(rigid.Functor):
    """
    A pregroup functor is a rigid functor with a pregroup domain.

    Example
    -------
    >>> n, s = Ty("n"), Ty("s")
    >>> F = Functor({n: s, s: n @ n}, {})
    >>> assert F(Cup(n, n.r)) == Diagram.cups(s, s.r)
    """
    dom = cod = Diagram


def eager_parse(*words, target=Ty("s")):
    """
    Tries to parse a given list of words in an eager fashion.
    """
    result = Id(Ty()).tensor(*words)
    scan = result.cod
    while True:
        fail = True
        for i in range(len(scan) - 1):
            if scan[i: i + 1].r != scan[i + 1: i + 2]:
                continue
            cup = Diagram.Cup(scan[i: i + 1], scan[i + 1: i + 2])
            result = result >> Id(scan[: i]) @ cup @ Id(scan[i + 2:])
            scan, fail = result.cod, False
            break
        if result.cod == target:
            return result
        if fail:
            raise NotImplementedError


def brute_force(*vocab, target=Ty("s")):
    """
    Given a vocabulary, search for grammatical sentences.
    """
    test = [()]
    for words in test:
        for word in vocab:
            try:
                yield eager_parse(*(words + (word, )), target=target)
            except NotImplementedError:
                pass
            test.append(words + (word, ))


Id = Diagram.id


__getattr__ = deprecated_alias(__name__, {"Ob": "Wire"})


Bubble = Box.from_args


export(__name__)
