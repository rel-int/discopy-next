# -*- coding: utf-8 -*-

r"""
Standard types for the steps of a :class:`~discopy.lambek.bobcat.Derivation`
that no combinatory rule types, a prototype.

Bobcat joins some neighbours whose categories do not fit, e.g. ``NP`` with a
modifier ``N\N``, and :func:`~discopy.montague.rule` reads such a step as the
constant ``rule``. :func:`retype` gives the step the types that fit, with the
same words in the same order:

- ``N\N`` after a noun phrase attaches to the noun inside, e.g. *several
  (properties that hold)*, and is ``NP\NP`` when there is none
- ``NP\NP`` after a noun is ``N\N``
- ``(S\NP)\(S\NP)`` after a noun attaches to the verb before it when it begins
  with a word of :data:`ADVERBIAL`, e.g. *(obtained from C) by reversing*, and
  is ``N\N`` otherwise, e.g. *maps such that*
- ``(S\NP)\(S\NP)`` after a sentence is ``S\S``
- ``N\N`` or ``NP\NP`` after a verb phrase is ``(S\NP)\(S\NP)``
- ``S/S`` before a subject applies to the whole sentence, and is ``NP/NP``
  before any other noun phrase
- ``N/N`` before a noun phrase attaches to the noun inside, and is ``NP/NP``
  when there is none
- ``(N/N)/(N/N)`` before a noun is ``N/N``

Any other step is left as it is.

Summary
-------

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        retype
        untyped
        recast
"""

from __future__ import annotations

from discopy.lambek import abstract
from discopy.lambek.bobcat import PUNCTUATION, Derivation, render, structure
from discopy.lambek.categorial import cat2ty
from discopy.montague import rule


VP = r"S\NP"
ADVERB = r"(S\NP)\(S\NP)"
NOUNS = ("N", "NP", "PP")
#: The words that begin a phrase modifying a verb rather than a noun.
ADVERBIAL = frozenset({
    "and", "as", "by", "for", "into", "since", "to", "via", "when"})
#: The relations of a formula that states something, e.g. ``a ≤ b``.
RELATIONS = frozenset("=≤≥<>≲⊆⊇⊂⊑≅≡∈≠≝")


def over(cat: str, exponent: str) -> str:
    r"""
    The category ``cat/exponent``.

    >>> print(over(r"S\NP", "NP"))
    (S\NP)/NP
    """
    return render(("/", structure(cat), structure(exponent)))


def under(cat: str, exponent: str) -> str:
    r"""
    The category ``cat\exponent``.

    >>> print(under("NP", "NP"))
    NP\NP
    """
    return render(("\\", structure(cat), structure(exponent)))


def same(cat: str, *others: str) -> bool:
    """
    Whether a category has the type of one of the others.

    >>> assert same("S[dcl]", "NP", "S") and not same("N", "NP")
    """
    return any(cat2ty(cat) == cat2ty(other) for other in others)


def node(cat: str, *children: Derivation) -> Derivation:
    """
    The derivation of a category from its children.

    >>> x, y = Derivation("NP/N", 1., "the"), Derivation("N", 2., "map")
    >>> print(node("NP", x, y).score)
    3.0
    """
    return Derivation(cat, sum(c.score for c in children), None, children)


def leaves(tree: Derivation) -> list[Derivation]:
    """
    The words of a derivation.

    >>> x, y = Derivation("NP/N", word="the"), Derivation("N", word="map")
    >>> print([leaf.word for leaf in leaves(node("NP", x, y))])
    ['the', 'map']
    """
    return [tree] if tree.word is not None else [
        leaf for child in tree.children for leaf in leaves(child)]


def is_punctuation(tree: Derivation) -> bool:
    """
    Whether a derivation is a punctuation mark.

    >>> assert is_punctuation(Derivation(",", word=","))
    >>> assert not is_punctuation(Derivation("N", word="map"))
    """
    return tree.word is not None and tree.cat in PUNCTUATION


def untyped(tree: Derivation) -> bool:
    r"""
    Whether the last step of a derivation is read as the constant ``rule``.

    >>> maps, good = Derivation("NP", word="maps"), Derivation(
    ...     r"N\N", word="that commute")
    >>> untyped(Derivation("NP", children=(maps, good)))
    True
    """
    if len(tree.children) != 2 or tree.rule != "rule":
        return False
    left, right, cod = (abstract.Ty.from_categorial(cat2ty(x.cat))
                        for x in tree.children + (tree, ))
    term = rule(abstract.Box("rule", left @ right, cod),
                [left("x"), right("y")])
    while hasattr(term, "function"):
        term = term.function
    return getattr(term, "name", None) == "rule"


def recast(tree: Derivation, cat: str) -> Derivation | None:
    r"""
    A derivation with another category at its root, down to the word that heads
    it, or ``None`` when that word cannot be found.

    >>> by, lemma = Derivation(r"(NP\NP)/NP", word="by"), Derivation(
    ...     "NP", word="Lemma 1")
    >>> tree = Derivation(r"NP\NP", children=(by, lemma))
    >>> print(recast(tree, r"S\S").children[0].cat)
    (S\S)/NP
    """
    if tree.word is not None:
        return Derivation(cat, tree.score, tree.word)
    if len(tree.children) == 1:
        return node(cat, tree.children[0])
    left, right = tree.children
    modifies = same(left.cat, tree.cat), same(right.cat, tree.cat)
    if is_punctuation(left):
        cats = None, cat
    elif is_punctuation(right):
        cats = cat, None
    elif same(left.cat, over(tree.cat, right.cat)):
        cats = over(cat, right.cat), None
    elif same(right.cat, under(tree.cat, left.cat)) and not modifies[0]:
        cats = None, under(cat, left.cat)
    elif modifies[0] and same(right.cat, under(tree.cat, tree.cat)):
        cats = cat, under(cat, cat)
    elif modifies[1] and same(left.cat, over(tree.cat, tree.cat)):
        cats = over(cat, cat), cat
    else:
        return None
    children = [child if new is None else recast(child, new)
                for child, new in zip(tree.children, cats)]
    return None if None in children else node(cat, *children)


def modify(tree: Derivation, modifier: Derivation) -> Derivation | None:
    r"""
    Attach a modifier ``N\N`` to the last noun of a noun phrase.

    >>> the, noun = Derivation("NP/N", word="the"), Derivation("N", word="map")
    >>> below = Derivation(r"N\N", word="below")
    >>> tree = modify(node("NP", the, noun), below)
    >>> print([leaf.word for leaf in leaves(tree.children[1])])
    ['map', 'below']
    """
    if same(tree.cat, "N"):
        return node(tree.cat, tree, modifier)
    if tree.word is not None or not same(tree.cat, "NP", "PP"):
        return None
    if len(tree.children) == 1:
        child, = tree.children
        inner = modify(child, modifier) if same(child.cat, "N") else None
        return inner and node(tree.cat, inner)
    left, right = tree.children
    if is_punctuation(right):
        return modify(left, node(modifier.cat, right, modifier))
    if same(left.cat, over(tree.cat, right.cat)) and same(
            right.cat, "N", "NP"):
        inner = modify(right, modifier)
        return inner and node(tree.cat, left, inner)
    return None


def after_noun(tree: Derivation, modifier: Derivation | None
               ) -> Derivation | None:
    r"""
    Attach ``N\N`` to a noun phrase, as ``NP\NP`` if it has no noun.

    >>> it = Derivation("NP", word="it")
    >>> below = Derivation(r"N\N", word="below")
    >>> print(after_noun(it, below).children[1].cat)
    NP\NP
    """
    result = modifier and modify(tree, modifier)
    if result is None and modifier and same(tree.cat, "NP"):
        modifier = recast(modifier, r"NP\NP")
        result = modifier and node(tree.cat, tree, modifier)
    return result


def is_adverbial(tree: Derivation) -> bool:
    """
    Whether a step puts on a noun the modifier of the verb before it.

    >>> noun = Derivation("NP", word="C")
    >>> by, such = (Derivation(ADVERB, word=word) for word in ("by", "such"))
    >>> assert is_adverbial(node("NP", noun, by))
    >>> assert not is_adverbial(node("NP", noun, such))
    """
    if len(tree.children) != 2:
        return False
    noun, modifier = tree.children
    if not same(modifier.cat, ADVERB) or not same(tree.cat, noun.cat)\
            or not same(tree.cat, *NOUNS, ADVERB, r"S\S", r"N\N", r"NP\NP"):
        return False
    first = next((leaf.word.lower() for leaf in leaves(modifier)
                  if not is_punctuation(leaf)), "")
    last = leaves(noun)[-1].word or ""
    states = first in ("by", "for") and RELATIONS & set(last)
    return first in ADVERBIAL and not states and untyped(tree)


def is_sentential(tree: Derivation) -> bool:
    """
    Whether a step puts on a noun phrase the modifier of a sentence.

    >>> then, it = Derivation("S/S", word="then"), Derivation("NP", word="it")
    >>> assert is_sentential(node("NP", then, it))
    """
    return len(tree.children) == 2 and same(tree.cat, "NP")\
        and same(tree.children[0].cat, "S/S")\
        and same(tree.children[1].cat, "NP")


def settle(tree: Derivation) -> Derivation:
    """
    Attach a modifier still waiting for its verb or sentence.

    >>> then, it = Derivation("S/S", word="then"), Derivation("NP", word="it")
    >>> print(settle(node("NP", then, it)).children[0].cat)
    NP/NP
    """
    if is_adverbial(tree):
        noun, modifier = tree.children
        result = after_noun(noun, recast(modifier, r"N\N"))
        return tree if result is None or untyped(result) else result
    if is_sentential(tree):
        modifier = recast(tree.children[0], "NP/NP")
        return modifier and node(tree.cat, modifier, tree.children[1]) or tree
    return tree


def lift(tree: Derivation, children: list[Derivation]) -> Derivation | None:
    r"""
    Move an adverbial at the end of the last child up one step.

    >>> verb = Derivation(r"(S\NP)/NP", word="obtain")
    >>> noun, by = Derivation("NP", word="C"), Derivation(ADVERB, word="by")
    >>> children = [verb, node("NP", noun, by)]
    >>> print([leaf.word for leaf in leaves(
    ...     lift(node(VP, *children), children).children[0])])
    ['obtain', 'C']
    """
    if is_punctuation(children[-1]) and is_adverbial(children[0]):
        noun, modifier = children[0].children
        return node(tree.cat, noun, node(modifier.cat, modifier, children[1]))
    if not is_adverbial(children[-1]):
        return None
    noun, modifier = children[-1].children
    result = node(tree.cat, *children[:-1], noun)
    fits = same(tree.cat, *NOUNS, ADVERB, r"S\S", r"N\N", r"NP\NP")\
        or len(children) == 2 and same(tree.cat, VP)
    return node(tree.cat, result, modifier)\
        if fits and not untyped(result) else None


def retype(tree: Derivation) -> Derivation:
    r"""
    The derivation with standard types for the steps that have none.

    Example
    -------
    >>> word = lambda cat, word: Derivation(cat, word=word)
    >>> maps = Derivation("NP", children=(
    ...     word("NP/N", "several"), word("N", "maps")))
    >>> tree = Derivation(
    ...     "NP", children=(maps, word(r"N\N", "that commute")))
    >>> print(tree.rule, retype(tree).rule)
    rule fa
    >>> print(retype(tree).children[1].to_diagram())
    maps >> N @ that commute >> Eval(N >> N)
    """
    return settle(visit(tree))


def visit(tree: Derivation) -> Derivation:
    """
    Retype a derivation but for a modifier waiting at its root.

    >>> then, it = Derivation("S/S", word="then"), Derivation("NP", word="it")
    >>> tree = node("NP", then, it)
    >>> assert visit(tree) == tree != retype(tree)
    """
    if tree.word is not None:
        return tree
    children = [visit(child) for child in tree.children]
    lifted = lift(tree, children)
    if lifted is not None:
        return lifted
    if is_sentential(children[0]) and (
            tree.rule == "tr" or len(children) == 2
            and same(tree.cat, "S") and same(children[1].cat, VP)):
        modifier, noun = children[0].children
        return node(tree.cat, modifier, node(tree.cat, noun, *children[1:]))
    result = node(tree.cat, *map(settle, children))
    if not untyped(result) or is_adverbial(result) or is_sentential(result):
        return result
    fixed = after(result) or before(result)
    return result if fixed is None or untyped(fixed) else fixed


def after(tree: Derivation) -> Derivation | None:
    r"""
    Retype a step whose right child modifies the left.

    >>> claim = Derivation("S", word="a ≤ b")
    >>> by = Derivation(ADVERB, word="by")
    >>> print(after(node("S", claim, by)).children[1].cat)
    S\S
    """
    left, right = tree.children
    if not same(tree.cat, left.cat):
        return None
    if same(right.cat, r"N\N") and same(left.cat, "NP", "PP"):
        return after_noun(left, right)
    if same(right.cat, r"NP\NP") and same(left.cat, "N", "PP")\
            or same(right.cat, ADVERB) and same(left.cat, *NOUNS):
        return after_noun(left, recast(right, r"N\N"))
    cat = under(left.cat, left.cat)
    if same(left.cat, "S") and same(right.cat, ADVERB)\
            or same(left.cat, VP) and same(right.cat, r"N\N", r"NP\NP"):
        modifier = recast(right, cat)
        return modifier and node(tree.cat, left, modifier)
    return None


def before(tree: Derivation) -> Derivation | None:
    """
    Retype a step whose left child modifies the right.

    >>> good, it = Derivation("N/N", word="good"), Derivation("NP", word="it")
    >>> print(before(node("NP", good, it)).children[0].cat)
    NP/NP
    """
    left, right = tree.children
    if not same(tree.cat, right.cat):
        return None
    if same(left.cat, "N/N") and same(right.cat, "NP"):
        if len(right.children) == 1 and same(right.children[0].cat, "N"):
            noun, = right.children
            return node(right.cat, node(noun.cat, left, noun))
        modifier = recast(left, "NP/NP")
    elif same(left.cat, "(N/N)/(N/N)") and same(right.cat, "N"):
        modifier = recast(left, "N/N")
    else:
        return None
    return modifier and node(tree.cat, modifier, right)
