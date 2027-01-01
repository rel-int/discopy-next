import pytest

pytest.importorskip("torch")

from discopy.lambek.bobcat import Derivation, Parser
from discopy.lambek.latex import (
    OPENERS, PRODUCT, SUM, FormulaError, Grammar, Symbol, brackets, derive,
    expand, macros, meaning, splice)
from discopy.montague import Lexicon

NP, S = "NP", "S[dcl]"
GRAMMAR = Grammar(
    {r"\seq": Symbol("operation", PRODUCT, square=3, signs=1),
     r"\id": Symbol("atom", square=2, signs=1)}, names=("ar", ))


def leaves(tree):
    return [tree] if tree.word is not None else [
        leaf for child in tree.children for leaf in leaves(child)]


def words(formula, cat):
    return [brackets(tree) for tree in GRAMMAR.parse(formula).get(cat, [])]


@pytest.mark.parametrize("formula, expected", [
    (r"a \to b \to c", r"(a (\to (b (\to c))))"),
    (r"a - b - c", "((a (- b)) (- c))"),
    (r"a \cup b \times c", r"(a (\cup (b (\times c))))"),
    (r"a \times b \cup c", r"((a (\times b)) (\cup c))"),
    (r"x_i^n", "((x (_ i)) (^ n))"),
    (r"T'", "T'"),
    (r"x_1'(y)", "((x' (_ 1)) (( (y ))))"),
    (r"\hat\rho'(x)", r"(((\hat \rho) (^ \prime)) (( (x ))))"),
    (r"\text{ar}_X", r"(\text{ar} (_ X))"),
    (r"ar(x)", "(ar (( (x ))))"),
    (r"f_1(x)", "((f (_ 1)) (( (x ))))"),
    (r"\id[-][n]", r"(\id[-] n)"),
    (r"a \seq[+] b", r"(a (\seq[+] b))"),
    (r"\seq[+][a][b]", r"((\seq[+] a) b)"),
    (r"\bigcup_{i \in I} A_i \cup B",
     r"(((\bigcup_ (i (\in I))) (A (_ i))) (\cup B))"),
    (r"\leq", r"\leq"),
    (r"\{x \mid x \in X\}", r"(\{ ((x (| (x (\in X)))) \}))")])
def test_terms(formula, expected):
    assert words(formula, NP) == [expected]
    assert not words(formula, S)


@pytest.mark.parametrize("formula, expected", [
    (r"a \leq b \leq c", r"(a (\leq (b (\leq c))))"),
    (r"i, j \in I", r"((i (, j)) (\in I))"),
    (r"c \colon X \to Y, d \colon Y \to Z",
     r"((c (\colon (X (\to Y)))) (, (d (\colon (Y (\to Z))))))"),
    (r"\exists x. P(x) \wedge Q \Rightarrow R",
     r"(((\exists x) .) (((P (( (x )))) (\wedge Q)) (\Rightarrow R)))"),
    (r"T \vdash a \Rightarrow b", r"(T (\vdash (a (\Rightarrow b))))"),
    (r"\cong_T = r", r"((\cong_ T) (= r))"),
    (r"a \notin b", r"(a (\notin b))"),
    (r"a := b : X", r"(a (:= (b (: X))))"),
    (r"a \not \subseteq b.", r"(a (\not\subseteq b))")])
def test_sentences(formula, expected):
    assert words(formula, S) == [expected]


def test_meet():
    """ A connective joins sentences unless the paper says it is a meet. """
    formula, expected = r"a \wedge b \wedge c", r"((a (\wedge b)) (\wedge c))"
    assert words(formula, S) == [expected] and not words(formula, NP)
    meet = Grammar({r"\wedge": Symbol("operation", SUM)}).parse(formula)
    assert {cat: [*map(brackets, meet[cat])] for cat in meet}\
        == {NP: [expected]}


def test_ambiguity():
    """ Two operations of one level bracket either way, one does not. """
    assert len(words(r"a \times b \otimes c", NP)) == 2
    assert len(words(r"a \times b \times c", NP)) == 1


@pytest.mark.parametrize("formula, expected", [
    ("P v P^T", r"((P (\cdot v)) (\cdot (P (^ T))))"),
    ("k_i v_p", r"((k (_ i)) (\cdot (v (_ p))))"),
    ("s F(v, a)", r"(s (\cdot (F (( ((v (, a)) ))))))"),
    ("f(x) y", r"((f (( (x )))) (\cdot y))"),
    (r"a \times b c", r"(a (\times (b (\cdot c))))"),
    (r"\sum_i W v", r"((\sum_ i) (W (\cdot v)))")])
def test_multiply(formula, expected):
    """ Terms side by side are a product when the paper says so. """
    grammar = Grammar(multiply=True)
    assert [*map(brackets, grammar.parse(formula)[NP])] == [expected]
    with pytest.raises(FormulaError):
        Grammar().parse(formula)
    with pytest.raises(FormulaError):
        grammar.parse("f|_X")


@pytest.mark.parametrize("formula, reason", [
    ("fg", "no reading"), (r"\textup{if}", "English"), ("(a, b", "unbalanced"), ("(a]", "unbalanced"),
    (r"\{x \text{ for all } x\}", "English"), ("ARRAY", "table"),
    (r"\tikzfig{a}", "diagram"), ("", "empty"), ("x_", "script")])
def test_errors(formula, reason):
    with pytest.raises(FormulaError, match=reason):
        GRAMMAR.parse(formula)


def test_macros():
    source = r"""
    \newcommand{\Cat}[1]{\mathbf{#1}} % \newcommand{\no}{no}
    \newcommand{\homs}[3]{\Cat{#1}[#2, #3]}
    """
    assert set(macros(source)) == {r"\Cat", r"\homs"}
    assert expand(r"\homs C{X}Y", macros(source)) == r"\mathbf{C}[{X}, {Y}]"
    with pytest.raises(FormulaError):
        expand(r"\x", {r"\x": (0, r"\x")})


def test_splice():
    """ A formula stands where Bobcat has a noun, its modifier or a clause. """
    tree = Derivation(S, children=(
        Derivation(f"{S}/{S}", children=(
            Derivation(f"({S}/{S})/{S}", word="If"),
            Derivation(S, word="X"))),
        Derivation(S, children=(
            Derivation(NP, children=(
                Derivation("NP/N", word="the"), Derivation("N", children=(
                    Derivation("N", word="map"),
                    Derivation(r"N\N", word="X"))))),
            Derivation(rf"{S}\NP", children=(
                Derivation(rf"({S}\NP)/NP", word="equals"),
                Derivation(NP, children=(Derivation(S, word="X"), ))))))))
    formulae = {i: GRAMMAR.parse(formula) for i, formula in (
        (1, r"a \leq b"), (4, "f"), (6, r"g \leq h"))}
    result = splice(tree, formulae)
    assert brackets(result)\
        == r"((If (a (\leq b))) ((the (map f)) (equals (g (\leq h)))))"
    assert result.cat == tree.cat
    assert splice(tree, {}) == tree
    claim = GRAMMAR.parse(r"a \leq b \Rightarrow c \leq d")
    noun = splice(Derivation(NP, word="X"), {0: claim})
    assert [noun.cat, noun.children] == [NP, tuple(claim[S])]
    assert [x.cat for x in leaves(result) if x.word in ("f", r"\leq")]\
        == [rf"({S}\NP)/NP", NP, r"(NP\NP)/NP"]


def test_openers():
    """ Bobcat prefers a noun after *that*, unless *that* is an opener. """
    parser = Parser.from_json({"binary": [
        [f"{S}/{S}", S, S], [f"{S}/N", "N", S], ["N", rf"{S}\N", S]],
        "root_categories": [S]})
    scores = {"That": [(f"{S}/N", 0.), (f"{S}/{S}", -1.)],
              "X": [("N", 0.)], "holds": [(rf"{S}\N", -1.)]}
    parser.decode = lambda sentences: [
        ([scores[word] for word in words], {}) for words in sentences]
    claim, letter = GRAMMAR.parse(r"a \leq b"), GRAMMAR.parse("a")

    def categories(formula, **params):
        return [x.cat for x in leaves(derive(
            parser, ["That", "X"], {1: formula}, **params))]
    assert categories(claim)[0] == f"{S}/N"
    assert categories(claim, openers=OPENERS)[0] == f"{S}/{S}"
    assert categories(letter, openers=OPENERS)[0] == f"{S}/N"


@pytest.mark.parametrize("formula, expected", [
    (r"a \leq b \leq c", r"\leq(b, c) & \leq(a, b)"),
    (r"a \leq_T f(b)", r"\leq_(a, T, f(b))"),
    (r"a = f_1(x)", r"Eq(a, _(f, 1, x))"),
    (r"a \times b \in X, c \in Y", r"\in(\times(a, b), X) & \in(c, Y)"),
    (r"a \leq b \Rightarrow \neg c \leq d",
     r"\leq(a, b) <= ~\leq(c, d)")])
def test_meaning(formula, expected):
    tree, = GRAMMAR.parse(formula)[S]
    ar_map = {x.word: meaning(x.word, GRAMMAR.symbols) for x in leaves(tree)}
    assert str(Lexicon(ar_map=ar_map)(tree)) == expected
