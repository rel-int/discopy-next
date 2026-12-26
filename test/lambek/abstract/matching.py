from itertools import combinations, count, islice

from pytest import raises

from discopy import montague
from discopy.lambek.abstract import Lexicon, Ty
from discopy.lambek.abstract.matching import arguments, long
from discopy.peirce.beta import Prop, Sort, Syntax

n, np, s = Ty("n"), Ty("np"), Ty("s")
man, every, John = n("man"), (n >> np)("every"), np("John")
runs, sees = (np >> s)("runs"), (np >> (np >> s))("sees")
is_, not_ = [(np >> ((np >> s) >> s))(word) for word in ("is", "not")]
and_ = (np >> (np >> np))("and")
FRESH = count()
who = (n >> ((np >> s) >> n))("who")


def linear_terms(words, typ, size, scope=()):
    """ The long linear terms of a type with ``size`` words. """
    inputs, _ = arguments(typ)
    new = tuple(Ty.Variable(f"y{next(FRESH)}", x) for x in inputs)
    scope, atom = scope + new, typ
    while atom.is_exp:
        atom = atom.base
    heads = [(word, scope, size - 1) for word in words if size]
    heads += [(var, tuple(x for x in scope if x != var), size)
              for var in scope]
    for head, rest, left in heads:
        if arguments(head.cod)[1] == str(atom):
            for term in fill(words, head, rest, left):
                for var in reversed(new):
                    term = var.cod.Lambda(var, term)
                yield term


def fill(words, term, scope, size):
    """ A term applied to all the arguments that use a scope and a size. """
    if not term.cod.is_exp:
        if not scope and not size:
            yield term
        return
    for k in range(len(scope) + 1):
        for own in combinations(scope, k):
            rest = tuple(x for x in scope if x not in own)
            for i in range(size + 1):
                for x in linear_terms(words, term.cod.exponent, i, own):
                    yield from fill(words, term(x), rest, size - i)


def test_preimage_is_complete():
    words = [man, every, John, runs, sees, is_, not_, and_]
    F, size = montague.Lexicon(), 4
    images, formulas = {}, {}
    for k in range(1, size + 1):
        for term in linear_terms(words, s, k):
            formula = F(term)
            images.setdefault(long(formula.nested()), set()).add(long(term))
            formulas[long(formula.nested())] = formula
    assert len(formulas) == 10 and max(map(len, images.values())) == 3
    for key, formula in formulas.items():
        for silent in (0, 1):
            terms = list(F.preimage(formula, s, words, silent=silent))
            assert all(F(term).alpha_eq(formula) for term in terms)
            trees = [long(term) for term in terms]
            assert len(trees) == len(set(trees))
            assert {tree for tree in trees
                    if tree.constants.total() <= size} == {
                tree for tree in images[key]
                if tree.constants[repr(is_)] <= silent}


def test_preimage_of_a_lambda():
    F = montague.Lexicon()
    term = runs(every(who(man)(np(lambda x: sees(x)(John)))))
    words = [man, every, John, runs, sees, who]
    back, = F.preimage(F(term), s, words)
    assert long(back) == long(term)
    assert not list(F.preimage(~F(term), s, words))
    with raises(TypeError, match="Expected constants"):
        next(F.preimage(F(term), s))


def test_preimage_of_synonyms():
    x, y = Ty("x"), Ty("y")
    F = Lexicon({x: y}, {
        x("car"): y("CAR"), x("automobile"): y("CAR"), x("bus"): y("BUS")})
    assert set(F.preimage(y("CAR"), x)) == {x("car"), x("automobile")}


def test_preimage_of_a_repeated_variable():
    X, Y = Sort("X"), Sort("Y")
    P, R = (X >> Prop)("P"), (X >> (X >> Prop))("R")
    F = Lexicon({X: Y}, {
        P: (Y >> Prop)("Q"), R: (Y >> (Y >> Prop))("S")},
        dom=Syntax, cod=Syntax)
    formula = X.forall(lambda x: P(x) <= X.exists(lambda y: R(x, y) & P(y)))
    words = formula.constants
    back, = F.preimage(F(formula), Prop, words, linear=False)
    assert back.alpha_eq(formula)
    assert not list(F.preimage(F(formula), Prop, words))


def test_infinite_preimage():
    x, y = Ty("x"), Ty("y")
    c, w = x("c"), (((x >> x) >> x) >> x)("w")
    F = Lexicon({x: y}, {c: y("d"), w: ((y >> y) >> y)(
        lambda f: f(y(lambda z: z)))})
    assert list(F.preimage(y("d"), x)) == [c]
    assert len(list(F.preimage(y("d"), x, silent=2))) == 5
    endless = F.preimage(y("d"), x, silent=1, linear=False)
    assert len(set(map(long, islice(endless, 9)))) == 9
