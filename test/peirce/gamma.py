from itertools import product

import numpy as np
from hypothesis import given
from pytest import raises

from discopy.peirce import beta
from discopy.peirce.alpha import black
from discopy.peirce.gamma import *
from discopy.utils import AxiomError

x = Ty("x")
R = Box("R", x, x)
p = Box("p", Ty(), Ty())


def relations(n):
    return [np.array(r, dtype=bool).reshape(n, n)
            for r in product((0, 1), repeat=n * n)]


def is_kd45(B):
    """ Serial, transitive and euclidean, by definition. """
    n = len(B)
    triples = list(product(range(n), repeat=3))
    return all(B[w].any() for w in range(n))\
        and all(B[w, u] for w, v, u in triples if B[w, v] and B[v, u])\
        and all(B[v, u] for w, v, u in triples if B[w, v] and B[w, u])


def test_kripke_semantics():
    rng = np.random.default_rng(0)
    for n, worlds in product((1, 2), (1, 2, 3)):
        r = rng.random((worlds, n, n)) < .5
        acc = rng.random((worlds, worlds)) < .5
        M = Model(ob={"W": worlds, "x": n}, ar={
            "R": r, "Bel_j": acc, "Nec": acc})
        box = np.array([[(~acc[w] | r[:, i, j]).all() for i, j in product(
            range(n), repeat=2)] for w in range(worlds)])
        diamond = np.array([[(acc[w] & r[:, i, j]).any() for i, j in product(
            range(n), repeat=2)] for w in range(worlds)])
        for d, expected in ((Bel("j", R), box), (Nec(R), box),
                            (Pos(R), diamond), (~Bel("j", R), ~box),
                            (Bel("j", R).negative(), ~box),
                            (Bel("j", R)[::-1], box.reshape(
                                worlds, n, n).transpose(0, 2, 1))):
            assert (M(d).array.reshape(worlds, -1)
                    == expected.reshape(worlds, -1)).all(), d


def test_line_of_identity_into_a_bubble():
    # Of some x, j believes R(x, x), de re, or j believes that R(x, x) of
    # some x, de dicto: the line of identity starts outside or inside.
    loop = Spider(1, 2, x) >> R @ x >> Spider(2, 0, x)
    de_re = Spider(0, 1, x) >> Bel("j", loop)
    de_dicto = Bel("j", Spider(0, 1, x) >> loop)
    M = Model(ob={"W": 2, "x": 2}, ar={
        "R": [[[1, 0], [0, 0]], [[0, 0], [0, 1]]], "Bel_j": [[1, 1], [1, 1]]})
    assert M(de_re).array.astype(int).tolist() == [0, 0]
    assert M(de_dicto).array.astype(int).tolist() == [1, 1]


def test_modality():
    assert Bel("j", R) != Bel("k", R) != Des("k", R)
    assert Pos(R) != Nec(R) and Pos(R).name == "Pos"
    assert Pos(R).access(beta.Ty("W")) == Nec(R).access(beta.Ty("W"))
    for d in (Bel("j", R), Des("j", R), Nec(R), Pos(R)):
        assert d.negative().colour == black == d.negative().arg.colour
        assert d.negative().negative() == d
        assert d.dagger().arg == R.dagger()
        assert d.up_to() != R.up_to()
    with raises(ValueError):
        Bel("j", R, is_dagger=True)
    with raises(AxiomError):
        Nec(R, dom=Ty(beta.Wire("x", dom=black)))


def test_laws_fail_off_their_frames():
    def model(**ar):
        return Model(ob={"W": 3, "x": 1}, ar={
            "a": [0, 1, 0], "b": [1, 1, 1], "Nec": np.eye(3),
            **{key: np.array(value, dtype=bool) for key, value in ar.items()}})
    chain = [[0, 1, 0], [0, 0, 1], [0, 0, 1]]
    assert not Model.belief_positive_introspection(model(
        Bel_i=chain, Des_i=chain))
    fork = [[0, 1, 1], [0, 1, 0], [0, 0, 1]]
    assert not Model.belief_negative_introspection(model(
        Bel_i=fork, Des_i=fork))
    blind = [[0, 0, 0], [0, 1, 0], [0, 0, 1]]
    assert not Model.desire_consistency(model(Bel_i=np.eye(3), Des_i=blind))


def test_desire_belief_possibility_frame():
    """
    On two worlds, a frame validates ``Des(j, P) ⊸ Bel(j, Pos(P))`` for
    every proposition ``P`` exactly when ``R_B ⊆ R_D ; R^op``. The four
    propositions are the elements of a wire ``x``, each a valuation.
    """
    P = Box("P", x, Ty())
    valuations = np.array(list(product((0, 1), repeat=2)), dtype=bool).T
    left, right = Des("j", P).to_beta(), Bel("j", Pos(P)).to_beta()
    validated = refuted = 0
    for B, D, N in product(
            filter(is_kd45, relations(2)),
            [D for D in relations(2) if D.any(axis=1).all()],
            relations(2)):
        inclusion = (B <= (D.astype(int) @ N.T.astype(int) > 0)).all()
        ar = {"Bel_j": B, "Des_j": D, "Nec": N, "P": valuations}
        assert bool(Model(ob={"W": 2}, ar=ar).believes_possible("j"))\
            == inclusion
        M = beta.Model(ob={"W": 2, "x": 4}, ar=ar)
        holds = (M(left).array <= M(right).array).all()
        assert holds == inclusion
        validated, refuted = validated + holds, refuted + (not holds)
    assert validated and refuted


@given(Model.strategy())
def test_strategy_draws_frames(M):
    assert is_kd45(np.array(M.ar["Bel_i"]))
    assert np.array(M.ar["Des_i"]).any(axis=1).all()
    assert M.believes_possible(AGENT)
