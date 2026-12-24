from dataclasses import dataclass

import pytest
from matplotlib import pyplot as plt

from discopy.lambek import abstract, categorial
from discopy.montague import (
    E, Lexicon, Quantifier, coordinator, determiner, eta,
    intensional_verb, intransitive_verb, negation, proper_noun,
    surface_order, to_each, to_pairs, transitive_verb)
from discopy.peirce.beta import Formula, Prop


def w(word, cat):
    return {"word": word, "cat": cat}


def t(rule, cat, *children):
    return {"type": rule, "cat": cat, "children": list(children)}


THETIS = t("ba", "S[dcl]", w("Thetis", "NP"), t(
    "fa", r"S[dcl]\NP", w("loves", r"(S[dcl]\NP)/NP"),
    t("fa", "NP", w("a", "NP/N"), w("mortal", "N"))))


@dataclass(frozen=True)
class Derivation:
    """ A stand-in for ``bobcat.Derivation``, which needs torch. """
    cat: str
    word: str | None = None
    children: tuple = ()

    def to_tree(self):
        if self.word is not None:
            return {"word": self.word, "cat": self.cat}
        return {"type": "ba" if len(self.children) == 2 else "u",
                "cat": self.cat,
                "children": [child.to_tree() for child in self.children]}


@pytest.mark.parametrize("tree, expected", [
    (THETIS, "E.exists(lambda y: mortal(y) & loves(Thetis, y))"),
    (t("rule", "S[dcl]", t("ba", "S[dcl]", t("u", "NP", w("Dogs", "N")),
                           w("bark", r"S[dcl]\NP")), w(".", ".")),
     "E.exists(lambda y: Dogs(y) & bark(y))"),
    (t("ba", "S[dcl]", t("rule", "NP", w("Alice", "NP"), t(
        "rule", "NP[conj]", w("and", "conj"), w("Bob", "NP"))),
       w("sleep", r"S[dcl]\NP")), "sleep(Alice) & sleep(Bob)"),
    (t("ba", "S[dcl]", w("Alice", "NP"), t(
        "fa", r"S[dcl]\NP", t("fc", r"(S[dcl]\NP)/NP",
                              w("will", r"(S[dcl]\NP)/(S[b]\NP)"),
                              w("love", r"(S[b]\NP)/NP")),
        w("Bob", "NP"))), "will(lambda y: love(y, Bob), Alice)"),
    (t("ba", "S[dcl]", w("Alice", "NP"), t(
        "fa", r"S[dcl]\NP", w("does", r"(S[dcl]\NP)/(S[b]\NP)"), t(
            "fa", r"S[b]\NP", w("not", r"(S[b]\NP)/(S[b]\NP)"),
            w("sleep", r"S[b]\NP")))), "does(lambda y: ~sleep(y), Alice)"),
    (t("ba", "S[dcl]", w("Alice", "NP"), t(
        "fa", r"S[dcl]\NP", w("will", r"(S[dcl]\NP)/(S[b]\NP)"),
        w("sleep", r"S[b]\NP"))), "will(sleep, Alice)"),
    (t("ba", "S[dcl]", t("fa", "NP", w("every", "NP/N"), t(
        "ba", "N", w("man", "N"), t(
            "fa", r"N\N", w("who", r"(N\N)/(S[dcl]\NP)"),
            w("sleeps", r"S[dcl]\NP")))), w("snores", r"S[dcl]\NP")),
     "E.forall(lambda x: man(x) & sleeps(x) <= snores(x))"),
    (t("ba", "S[dcl]", w("Alice", "NP"), t(
        "fa", r"S[dcl]\NP", w("not", r"(S[dcl]\NP)/(S[b]\NP)"),
        w("sleep", r"S[b]\NP"))), "~sleep(Alice)"),
    (t("ba", "S[dcl]", w("Alice", "NP"), t(
        "fa", r"S[dcl]\NP", w("is", r"(S[dcl]\NP)/(S[adj]\NP)"),
        w("happy", r"S[adj]\NP"))), "happy(Alice)"),
    (t("ba", "S[dcl]", t("fa", "NP", w("the", "NP/N"), t(
        "fa", "N", w("old", "N/N"), w("king", "N"))),
       w("smiles", r"S[dcl]\NP")),
     "E.exists(lambda x: old(x) & king(x) & E.forall(lambda u: "
     "old(u) & king(u) <= Eq(u, x)) & smiles(x))"),
])
def test_bobcat_trees(tree, expected):
    formula = Lexicon()(tree)
    assert isinstance(formula, Formula) and formula.cod == Prop
    assert str(formula) == expected
    diagram = categorial.tree2diagram(tree)
    assert Lexicon()(diagram) == formula


def test_derivation():
    alice, runs = Derivation("NP", "Alice"), Derivation(r"S[dcl]\NP", "runs")
    derivation = Derivation("S[dcl]", children=(alice, runs))
    assert str(Lexicon()(derivation)) == "runs(Alice)"
    assert Lexicon().tree(derivation).children[0].word == "Alice"


def test_bobcat_derivation():
    pytest.importorskip("torch")
    from discopy.lambek import bobcat
    alice = bobcat.Derivation("NP", word="Alice")
    runs = bobcat.Derivation(r"S[dcl]\NP", word="runs")
    assert str(Lexicon()(bobcat.Derivation(
        "S[dcl]", children=(alice, runs)))) == "runs(Alice)"


def test_categorial_term():
    NP, N, S = map(categorial.Ty, ("NP", "N", "S"))
    every, man, sleeps = (NP << N)("every"), N("man"), (NP >> S)("sleeps")
    formula = Lexicon()(every(man)(sleeps, left=True))
    assert str(formula) == "E.forall(lambda x: man(x) <= sleeps(x))"


def test_spindle_terms():
    NP, N, S = map(abstract.Ty, ("NP", "N", "S"))
    gave = (NP >> (NP >> (NP >> S)))("gave")
    a, book, Alice, Bob = (N >> NP)("a"), N("book"), NP("Alice"), NP("Bob")
    formula = Lexicon()(gave(Alice)(Bob)(a(book)))
    assert str(formula) == "E.exists(lambda y: book(y) & gave(Alice, Bob, y))"
    seeks, unicorn, John = (NP >> (NP >> S))("seeks"), N("unicorn"), NP("John")
    assert str(Lexicon()(seeks(John)(a(unicorn)))) ==\
        "E.exists(lambda y: unicorn(y) & wants(John, find(John, y)))"
    ghost = (N >> NP)("N => NP")
    sleeps = (NP >> S)("sleeps")
    formula = Lexicon()(sleeps(ghost(N("dogs"))))
    assert formula.cod == Prop and not formula.freevars


@pytest.mark.parametrize("tree, expected", [
    (t("ba", "S[dcl]", w("Alice", "NP"), t(
        "fa", r"S[dcl]\NP", t("fa", r"(S[dcl]\NP)/NP",
                               w("gave", r"((S[dcl]\NP)/NP)/NP"),
                               w("Bob", "NP")),
        t("fa", "NP", w("a", "NP/N"), w("book", "N")))),
     "E.exists(lambda y: book(y) & gave(Alice, Bob, y))"),
    (t("ba", "S[dcl]", t("fa", "NP", w("the", "NP/N"), t(
        "ba", "N", w("cat", "N"), t("fa", r"N\N", w("on", r"(N\N)/NP"),
                                    w("Felix", "NP")))),
       w("sleeps", r"S[dcl]\NP")),
     "E.exists(lambda x: cat(x) & on(x, Felix) & E.forall(lambda u: "
     "cat(u) & on(u, Felix) <= Eq(u, x)) & sleeps(x))"),
    (t("ba", "S[dcl]", t("ba", "S[dcl]", w("Alice", "NP"),
                         w("sleeps", r"S[dcl]\NP")),
       t("fa", r"S[dcl]\S[dcl]", w("and", r"(S[dcl]\S[dcl])/S[dcl]"),
         t("ba", "S[dcl]", w("Bob", "NP"), w("snores", r"S[dcl]\NP")))),
     "sleeps(Alice) & snores(Bob)"),
    (t("ba", "S[dcl]", w("p", "S[dcl]"),
       t("fa", r"S[dcl]\S[dcl]", w("because", r"(S[dcl]\S[dcl])/S[dcl]"),
         w("q", "S[dcl]"))), "because(p, q)"),
])
def test_surface_order(tree, expected):
    assert str(Lexicon()(tree)) == expected


def test_surface_order_of_words():
    NP, N, S = map(categorial.Ty, ("NP", "N", "S"))
    assert surface_order((NP >> S) << NP) == [1, 0]
    assert surface_order(((NP >> S) << NP) << NP) == [2, 0, 1]
    assert surface_order((N >> N) << NP) == [1, 0]
    assert surface_order((S >> S) << S) == [1, 0]
    assert surface_order(NP >> (NP >> S)) == [1, 0]
    assert surface_order(NP << N) == [0]


def test_ar_map_and_errors():
    NP, S = abstract.Ty("NP"), abstract.Ty("S")
    runs = (NP >> S)("runs")
    L = Lexicon(ar_map={"runs": intransitive_verb("moves"),
                        NP("Alice"): proper_noun("alice")})
    assert str(L(runs(NP("Alice")))) == "moves(alice)"
    partial = Lexicon(ar_map={"runs": lambda typ: None})
    assert str(partial(runs(NP("Alice")))) == "runs(Alice)"
    assert str(Lexicon(ob_map={"NP": E}, closed_class=False)(
        runs(NP("Alice")))) == "runs(Alice)"
    for helper, arg in [(determiner, "most"), (transitive_verb, "loves"),
                        (intensional_verb, "de_facto")]:
        with pytest.raises(ValueError):
            helper(arg, "nope") if helper is transitive_verb\
                else helper(arg)
    with pytest.raises(ValueError):
        coordinator("but")
    assert negation(E) is None and coordinator("and", E) is None


def test_tree_draw(tmp_path):
    tree = Lexicon().tree(THETIS)
    assert [leaf.word for leaf in tree.leaves] == [
        "Thetis", "loves", "a", "mortal"]
    assert tree.formula == Lexicon()(THETIS)
    assert tree.children[1].formula.cod == Quantifier >> Prop
    tree.draw(path=tmp_path / "tree.svg", show=False)
    assert (tmp_path / "tree.svg").exists()
    tree.draw(show=False)


def test_tree_draw_fits_every_label(monkeypatch):
    dogs_bark = t("ba", "S[dcl]", t("u", "NP", w("Dogs", "N")),
                  w("bark", r"S[dcl]\NP"))
    boxes = []

    def show():
        figure = plt.gcf()
        renderer = figure.canvas.get_renderer()
        boxes.extend(text.get_window_extent(renderer)
                     for text in figure.axes[0].texts)
        assert all(figure.bbox.x0 <= box.x0 and box.x1 <= figure.bbox.x1
                   for box in boxes)
        plt.close(figure)
    monkeypatch.setattr(plt, "show", show)
    Lexicon().tree(dogs_bark).draw()
    assert len(boxes) == 4 and not any(
        first.overlaps(second) for i, first in enumerate(boxes)
        for second in boxes[i + 1:])


def test_readings_dedup():
    NP, N, S = map(abstract.Ty, ("NP", "N", "S"))
    loves = (NP >> (NP >> S))("loves")
    every, a = (N >> NP)("every"), (N >> NP)("a")
    assert len(Lexicon().readings(loves(NP("Alice"))(NP("Bob")))) == 1
    assert len(Lexicon().readings(loves(every(N("y")))(a(N("x"))))) == 2
    first, second = Lexicon().readings(loves(a(N("x")))(a(N("y"))))
    assert first.cod == second.cod == Prop and first != second
    assert repr(Lexicon()).startswith("montague.Lexicon(")


def conj(cat, first, word, second):
    """ *first word second*, as Bobcat writes a coordination. """
    return t("rule", cat, first, t("rule", f"{cat}[conj]", w(word, (
        "conj" if word in ("and", "or") else word)), second))


ALICE, BOB, CAROL = (w(name, "NP") for name in ("Alice", "Bob", "Carol"))
AND = conj("NP", ALICE, "and", BOB)


def sleep(subject):
    return t("ba", "S[dcl]", subject, w("sleep", r"S[dcl]\NP"))


def about(noun, preposition, object_):
    """ *Carol likes the ``noun preposition object_``*. """
    modifier = t("fa", r"NP\NP", w(preposition, r"(NP\NP)/NP"), object_)
    return t("ba", "S[dcl]", CAROL, t(
        "fa", r"S[dcl]\NP", w("likes", r"(S[dcl]\NP)/NP"),
        t("ba", "NP", t("fa", "NP", w("the", "NP/N"), w(noun, "N")),
          modifier)))


def be(subject, complement):
    return t("ba", "S[dcl]", subject, t(
        "fa", r"S[dcl]\NP", w("are", r"(S[dcl]\NP)/(S[adj]\NP)"), complement))


def conjoined(tree):
    """ The formula of a tree with its conjunctions made explicit. """
    if "word" in tree:
        return tree
    children = [conjoined(child) for child in tree["children"]]
    cat = tree["cat"]
    if cat.endswith("[conj]"):
        base = cat.removesuffix("[conj]")
        cat = rf"{base}\{base}"
        children[0] = w(children[0]["word"], rf"({cat})/{base}")
    return t(tree["type"], cat, *children)


@pytest.mark.parametrize("tree, pairs", [
    (sleep(AND), []),
    (about("house", "of", AND), []),
    (about("house", "between", AND), ["pair_of(Alice, Bob)"]),
    (about("unity", "of", AND), ["pair_of(Alice, Bob)"]),
    (about("house", "between", conj("NP", ALICE, ",", conj(
        "NP", BOB, "and", CAROL))), ["pair_of(Alice, pair_of(Bob, Carol))"]),
    (about("house", "between", conj("NP", ALICE, ",", conj(
        "NP", BOB, "or", CAROL))), []),
    (be(AND, w("equal", r"S[adj]\NP")), ["pair_of(Alice, Bob)"]),
    (be(AND, t("fa", r"S[adj]\NP", w("equal", r"(S[adj]\NP)/PP"), t(
        "fa", "PP", w("to", "PP/NP"), CAROL))), []),
])
def test_and_is_a_tuple_where_a_word_asks_for_one(tree, pairs):
    formula = str(Lexicon()(conjoined(tree)))
    assert all(pair in formula for pair in pairs)
    assert ("pair_of(" in formula) == bool(pairs)


def test_between_john_and_mary():
    """ The tuple is chosen on the parse, the lexicon is word by word. """
    np, s = abstract.Ty("NP"), abstract.Ty("S")
    between, and_ = (np >> s)("between"), (np >> (np >> np))("and")
    both = and_(np("John"))(np("Mary"))
    lexicon, term = Lexicon(), between(both)
    for read in (term, to_pairs(term)):
        word_by_word = lexicon(read.function)(lexicon(read.argument))
        assert eta(word_by_word.normal_form()).alpha_eq(lexicon(read))
    assert "pair_of(" not in str(lexicon(term))
    assert str(lexicon(to_pairs(term))) == "between(pair_of(John, Mary))"
    parse = t("ba", "S[dcl]", conj(
        "NP", w("John", "NP"), "and", w("Mary", "NP")),
        w("between", r"S[dcl]\NP"))
    assert lexicon(conjoined(parse)).alpha_eq(lexicon(to_pairs(term)))


def test_and_of_two_nouns():
    nouns = conj("N", w("space", "N"), "and", w("time", "N"))
    unity, history = (Lexicon()(conjoined(about(noun, "of", t(
        "u", "NP", nouns)))) for noun in ("unity", "history"))
    assert "space(a) & time(b) & Eq(y, pair_of(a, b))" in str(unity)
    assert "space(y) & u(y)" in str(history)
    assert "time(y) & u(y)" in str(history)
    three = conj("N", w("matter", "N"), ",", nouns)
    unity, history = (str(Lexicon()(conjoined(about(noun, "of", t(
        "u", "NP", three))))) for noun in ("unity", "history"))
    assert unity.count("pair_of(") > history.count("pair_of(") == 0
    assert "matter(a)" in unity and ",(" not in history


def test_semicolon():
    runs = t("ba", "S[dcl]", BOB, w("runs", r"S[dcl]\NP"))
    both = conj("S[dcl]", sleep(ALICE), ";", runs)
    assert str(Lexicon()(conjoined(both))) == "sleep(Alice) & runs(Bob)"


@pytest.mark.parametrize("word, connective", [("and", "&"), ("or", "|")])
def test_verb_phrases_coordinate_under_their_subject(word, connective):
    """ The quantified subject was copied into each conjunct, so that *a man
    sleeps and runs* read as *a man sleeps and a man runs*. """
    n, vp = abstract.Ty("n"), abstract.Ty("np") >> abstract.Ty("s")
    conj = (vp >> (vp >> vp))(word)
    for determined, expected in [
            ("a", "E.exists(lambda y: man(y) & (runs(y) {} sleeps(y)))"),
            ("every",
             "E.forall(lambda x: man(x) <= runs(x) {} sleeps(x))")]:
        subject = (n >> abstract.Ty("np"))(determined)(n("man"))
        reading = Lexicon()(conj(vp("runs"))(vp("sleeps"))(subject))
        assert str(reading) == expected.format(connective)


N, NP, S = map(abstract.Ty, ("N", "NP", "S"))


def nouns(left, right, word="and", typ=N):
    return (typ >> (typ >> typ))(word)(typ(left))(typ(right))


def det(word, noun):
    return (N >> NP)(word)(noun)


def copula(word, subject, complement):
    return (NP >> (complement.cod >> S))(word)(subject)(complement)


@pytest.mark.parametrize("term, expected", [
    (det("every", nouns("map", "comap")),
     "and(every(map))(every(comap))"),
    (det("the", (N >> N)("big")(nouns("cat", "dog"))),
     "and(the(big(cat)))(the(big(dog)))"),
    (det("a", (N >> (NP >> N))("of")(
        nouns("object", "map"))(det("u", N("x")))),
     "and(a(of(object)(u(x))))(a(of(map)(u(x))))"),
    (det("u", (N >> (N >> N))(",")(N("set"))(nouns("map", "function"))),
     "and(u(set))(and(u(map))(u(function)))"),
    (det("u", nouns("map", "comap", "or")), "u(or(map)(comap))"),
    (det("a", nouns("new", "unified", typ=N >> N)(N("way"))),
     "a(and(new)(unified)(way))"),
])
def test_and_is_said_of_each_noun(term, expected):
    assert str(to_each(term)) == expected


BETWEEN = (NP >> S)("between")
ADJECTIVE = NP >> S
NOT = (NP >> (ADJECTIVE >> S))("not")


@pytest.mark.parametrize("term, pairs", [
    (BETWEEN(det("u", (N >> N)("typed")(nouns("calculus", "logic")))),
     "between(u(and_pair(typed(calculus))(typed(logic))))"),
    (det("the", (N >> (NP >> N))("of")(N("compositions"))(
        det("u", nouns("shift", "turn")))),
     "the(of(compositions)(u(and_pair(shift)(turn))))"),
    (NOT(det("u", nouns("f", "g")))(abstract.Lambda(
        abstract.Variable("S", NP), copula(
            "are", abstract.Variable("S", NP), N("isomorphic")))),
     "not(u(and_pair(f)(g)))(NP(lambda S: are(S)(isomorphic)))"),
    (copula("are", det("the", (N >> N)("cospans")(nouns("c", "d"))),
            N("equal")),
     "are(the(and_pair(cospans(c))(cospans(d))))(equal)"),
])
def test_a_listed_word_reaches_further(term, pairs):
    assert str(to_pairs(term)) == pairs


def test_and_of_three_arguments_is_left():
    """ Bobcat sometimes gives *and* a third argument, not a complement. """
    and_ = (N >> (N >> (N >> N)))("and")
    term = det("the", and_(N("functors"))(N("prd"))(N("syn")))
    assert to_each(to_pairs(term)) == term
    between = BETWEEN(term)
    assert to_each(to_pairs(between)) == between


def test_form_takes_a_pair():
    """ *X and Y form a comonoid* is about the two together. """
    comonoid = copula(
        "form", det("the", nouns("copy", "discard")), N("comonoid"))
    assert str(to_each(to_pairs(comonoid)))\
        == "form(the(and_pair(copy)(discard)))(comonoid)"


def test_and_of_each_noun_in_a_parse():
    every = t("fa", "NP", w("every", "NP/N"), conj(
        "N", w("map", "N"), "and", w("comap", "N")))
    formula = Lexicon()(conjoined(t("ba", "S[dcl]", every, w(
        "holds", r"S[dcl]\NP"))))
    assert str(formula) == "E.forall(lambda x: map(x) <= holds(x)) "\
        "& E.forall(lambda x: comap(x) <= holds(x))"
