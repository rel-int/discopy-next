import pytest

pytest.importorskip("torch")

from discopy.lambek.bobcat import Derivation
from discopy.lambek.retype import leaves, retype, untyped

VP, ADVERB = r"S\NP", r"(S\NP)\(S\NP)"


def word(cat, name="w"):
    return Derivation(cat, word=name)


def join(cat, *children):
    return Derivation(cat, children=children)


def brackets(tree):
    """ The words of a derivation, bracketed as it joins them. """
    if tree.word is not None:
        return tree.word
    inside = " ".join(map(brackets, tree.children))
    return inside if len(tree.children) == 1 else f"({inside})"


def steps(tree):
    return [tree] + [x for child in tree.children for x in steps(child)]


def check(tree, expected):
    result = retype(tree)
    assert any(map(untyped, steps(tree)))
    assert not any(map(untyped, steps(result)))
    assert [x.word for x in leaves(result)] == [x.word for x in leaves(tree)]
    assert result.cat == tree.cat and brackets(result) == expected
    result.to_diagram()


NOUN = join("NP", word("NP/N", "the"), word("N", "map"))


def test_noun_modifiers():
    check(join("NP", NOUN, word(r"N\N", "below")), "(the (map below))")
    check(join("NP", word("NP", "it"), word(r"N\N", "below")), "(it below)")
    check(join("N", word("N", "map"), word(r"NP\NP", "below")), "(map below)")
    check(join("NP", word("N/N", "good"), join("NP", word("N", "maps"))),
          "(good maps)")


def test_verb_modifier_after_noun():
    def tree(first):
        modifier = join(ADVERB, word(f"({ADVERB})/NP", first), word("NP", "x"))
        return join(VP, word(f"({VP})/NP", "takes"),
                    join("NP", NOUN, modifier))
    check(tree("by"), "((takes (the map)) (by x))")
    check(tree("such"), "(takes (the (map (such x))))")


def test_verb_modifier_after_formula():
    by = join(ADVERB, word(f"({ADVERB})/NP", "by"), word("NP", "Lemma"))
    check(join("S", word("S", "a ≤ b"), by), "(a ≤ b (by Lemma))")
    check(join(VP, word(f"({VP})/NP", "has"), join(
        "NP", word("NP", "a ≤ b"), by)), "(has (a ≤ b (by Lemma)))")


def test_sentence_modifier():
    subject = join("NP", word("S/S", "then"), word("NP", "it"))
    check(join("S", subject, word(VP, "holds")), "(then (it holds))")
    check(join(VP, word(f"({VP})/NP", "see"), subject), "(see (then it))")


def test_unchanged():
    typed = join("S", NOUN, word(VP, "commutes"))
    assert retype(typed) == typed
    unknown = join("NP", word("PP", "of"), word("NP", "it"))
    assert untyped(unknown) and retype(unknown) == unknown
