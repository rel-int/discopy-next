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
    for n, worlds, agents in product((1, 2), (1, 2, 3), (1, 2)):
        r = rng.random((worlds, n, n)) < .5
        acc = rng.random((worlds, agents, worlds)) < .5
        nec = rng.random((worlds, worlds)) < .5
        M = Model(ob={"W": worlds, "A": agents, "x": n}, ar={
            "R": r, "Bel": acc, "Nec": nec})
        box = np.array([[[(~acc[w, k] | r[:, i, j]).all()
                          for i, j in product(range(n), repeat=2)]
                         for k in range(agents)] for w in range(worlds)])
        nec_box = np.array([[(~nec[w] | r[:, i, j]).all() for i, j in product(
            range(n), repeat=2)] for w in range(worlds)])
        diamond = np.array([[(nec[w] & r[:, i, j]).any() for i, j in product(
            range(n), repeat=2)] for w in range(worlds)])
        converse = box.reshape(worlds, agents, n, n).transpose(0, 3, 1, 2)
        for d, expected in ((Bel(R), box), (~Bel(R), ~box),
                            (Bel(R).negative(), ~box), (Nec(R), nec_box),
                            (Pos(R), diamond)):
            assert (M(d).array.reshape(worlds, -1)
                    == expected.reshape(worlds, -1)).all(), d
        assert (M(Bel(R)[::-1]).array.reshape(worlds, n, agents, n)
                == converse).all()
        assert (M(Bel(R).r).array.reshape(worlds, n, n, agents)
                == box.reshape(worlds, agents, n, n).transpose(0, 3, 2, 1)
                ).all()
        assert (M(R.r).array.reshape(worlds, n, n)
                == r.transpose(0, 2, 1)).all()
        assert (M(Bel(R).r.l).array == M(Bel(R)).array).all()


def test_agents_are_lines_of_identity():
    # Two agents, the first believes p, the second does not: the first
    # believes it, someone does and not everyone does.
    p = Box("p", Ty(), Ty())
    first = Box("first", Ty(), A)
    M = Model(ob={"W": 2, "A": 2}, ar={
        "p": [0, 1], "first": [[1, 0], [1, 0]],
        "Bel": [[[0, 1], [1, 1]], [[0, 1], [1, 1]]]})
    for d, expected in ((first >> Bel(p), [1, 1]),
                        (Spider(0, 1, A) >> Bel(p), [1, 1]),
                        (~(Spider(0, 1, A) >> ~Bel(p)), [0, 0]),
                        (Spider(0, 1, A) >> ~Bel(p), [1, 1])):
        assert M(d).array.astype(int).tolist() == expected, d


def test_line_of_identity_into_a_bubble():
    # Of some x, j believes R(x, x), de re, or j believes that R(x, x) of
    # some x, de dicto: the line of identity starts outside or inside.
    j = Box("j", Ty(), A)
    loop = Spider(1, 2, x) >> R @ x >> Spider(2, 0, x)
    de_re = j @ Spider(0, 1, x) >> Bel(loop)
    de_dicto = j >> Bel(Spider(0, 1, x) >> loop)
    M = Model(ob={"W": 2, "A": 1, "x": 2}, ar={
        "j": [[1], [1]], "R": [[[1, 0], [0, 0]], [[0, 0], [0, 1]]],
        "Bel": [[[1, 1]], [[1, 1]]]})
    assert M(de_re).array.astype(int).tolist() == [0, 0]
    assert M(de_dicto).array.astype(int).tolist() == [1, 1]


def test_modality():
    assert Bel(R) != Des(R) and Pos(R) != Nec(R) and Pos(R).name == "Pos"
    assert Bel(R).dom == A @ x and Nec(R).dom == x
    assert Bel(R, agent=x).agent == x != Bel(R).agent
    assert Pos(R).access(beta.Ty("W")) == Nec(R).access(beta.Ty("W"))
    for d in (Bel(R), Des(R, agent=x), Nec(R), Pos(R)):
        assert d.negative().colour == black == d.negative().arg.colour
        assert d.negative().negative() == d
        assert d.dagger().dagger() == d and d.dagger().agent == d.agent
        assert d.up_to() != R.up_to()
    with raises(ValueError):
        Bel(R, method="frame")
    with raises(AxiomError):
        Nec(R, dom=Ty(beta.Wire("x", dom=black)))


def test_laws_fail_off_their_frames():
    def model(**ar):
        return Model(ob={"W": 3, "A": 1, "x": 1}, ar={
            "a": [0, 1, 0], "b": [1, 1, 1], "Nec": np.eye(3),
            **{key: np.array(value, dtype=bool).reshape(3, 1, 3)
               for key, value in ar.items()}})
    chain = [[0, 1, 0], [0, 0, 1], [0, 0, 1]]
    assert not Model.belief_positive_introspection(model(
        Bel=chain, Des=chain))
    fork = [[0, 1, 1], [0, 1, 0], [0, 0, 1]]
    assert not Model.belief_negative_introspection(model(
        Bel=fork, Des=fork))
    blind = [[0, 0, 0], [0, 1, 0], [0, 0, 1]]
    assert not Model.desire_consistency(model(Bel=np.eye(3), Des=blind))


def test_desire_belief_possibility_frame():
    """
    On two worlds and two agents, a frame validates ``Des(P) ⊸ Bel(Pos(P))``
    for every proposition ``P`` at each agent exactly when ``R_B ⊆ R_D ;
    R^op`` at that agent. The four propositions are the elements of a wire
    ``x``, each a valuation; the second agent believes and wants every world,
    valid on a serial ``Nec``, so that each agent is checked on its own.
    """
    P = Box("P", x, Ty())
    valuations = np.array(list(product((0, 1), repeat=2)), dtype=bool).T
    left, right = Des(P).to_beta(), Bel(Pos(P)).to_beta()
    validated = refuted = 0
    for B, D, N in product(
            filter(is_kd45, relations(2)),
            [D for D in relations(2) if D.any(axis=1).all()],
            relations(2)):
        if not N.any(axis=1).all():
            continue
        inclusion = (B <= (D.astype(int) @ N.T.astype(int) > 0)).all()
        full = np.ones((2, 2), dtype=bool)
        ar = {"Bel": np.stack([B, full], 1), "Des": np.stack([D, full], 1),
              "Nec": N, "P": valuations}
        assert bool(Model(ob={"W": 2, "A": 2}, ar=ar).believes_possible())\
            == inclusion
        M = beta.Model(ob={"W": 2, "A": 2, "x": 4}, ar=ar)
        holds = M(left).array.reshape(2, 2, 4) <= M(
            right).array.reshape(2, 2, 4)
        assert holds[:, 1].all() and holds[:, 0].all() == inclusion
        validated, refuted = validated + inclusion, refuted + (not inclusion)
    assert validated and refuted


@given(Model.strategy())
def test_strategy_draws_frames(M):
    B, D = np.array(M.ar["Bel"]), np.array(M.ar["Des"])
    assert all(is_kd45(B[:, k]) for k in range(M.ob["A"]))
    assert D.any(axis=2).all() and np.array(M.ar["Should"]).any(axis=2).all()
    assert M.believes_possible()


def test_told_is_its_definition_and_no_box():
    """
    ``Told(R)`` from speaker, hearer and ``x`` to ``x`` holds exactly when
    the speaker is truthful iff ``R`` holds, whatever the hearer: so a liar
    tells the full relation false, which no box modality does.
    """
    rng = np.random.default_rng(0)
    for n, agents in product((1, 2), (1, 2, 3)):
        r = rng.random((n, n)) < .5
        t = rng.random(agents) < .5
        M = Model(ob={"W": 1, "A": agents, "x": n}, ar={
            "R": [r], "T": [t]})
        expected = np.array([[[t[s] == r[i, j] for i, j in product(
            range(n), repeat=2)] for _ in range(agents)]
            for s in range(agents)])
        assert (M(Told(R)).array.reshape(agents, agents, -1)
                == expected).all()
        top = M(Told(Diagram.blank(x, x))).array.reshape(agents, -1)
        assert (top.all(axis=1) == t).all()


def test_trust_off_its_frame():
    """
    A trusted telling or request of ``a``, which holds only at the first
    world, while the obligations of its hearer see both, is no obligation
    of ``a``, until :func:`frame` adds the obligations to it; an untrusted
    one never is, so its law holds anyway.
    """
    for trust in (1, 0):
        ar = {"a": [[[1]], [[0]]], "Trusted": np.full((2, 2, 2), trust),
              **dict.fromkeys(("Bel", "Des", "Should"), np.ones((2, 2, 2))),
              "Nec": np.ones((2, 2)),
              **dict.fromkeys(("Told", "Request"), np.tile(
                  np.array([1, 0], bool), (2, 2, 2, 1)))}
        ob = {"W": 2, "A": 2, "x": 1}
        assert bool(EventModel.trusted_telling(EventModel(ob, ar)))\
            == bool(Model.trusted_request(Model(ob, ar))) == (not trust)
        assert EventModel.trusted_telling(EventModel(ob, frame(ar)))
        assert Model.trusted_request(Model(ob, frame(ar)))


def test_asks_is_its_two_answers():
    """
    The two answers to ``Asks(p)`` go from the asker and the askee, as the
    question does, and the guards' reading of :class:`Told` takes exactly
    one of them, while two events can both be told.
    """
    p = Box("p", Ty(), Ty())
    yes, no = Asks(p).alternatives()
    assert yes.dom == no.dom == Asks(p).dom == A @ A
    for t, v in product((0, 1), repeat=2):
        M = Model(ob={"W": 1, "A": 2}, ar={"p": [v], "T": [[t, 1 - t]]})
        assert (M(yes).array ^ M(no).array).all()
    M = EventModel(ob={"W": 1, "A": 2}, ar={
        "p": [1], "Told": np.zeros((1, 2, 2, 1), bool)})
    assert M(yes).array.all() and M(no).array.all()
    with raises(AxiomError):
        Asks(p).to_beta()
