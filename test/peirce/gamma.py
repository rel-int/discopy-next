from itertools import product

import numpy as np
from hypothesis import given
from pytest import raises

from discopy.peirce import alpha, beta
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
            "R": r, "Believe": acc, "Necessary": nec})
        box = np.array([[[(~acc[w, k] | r[:, i, j]).all()
                          for i, j in product(range(n), repeat=2)]
                         for k in range(agents)] for w in range(worlds)])
        nec_box = np.array([[(~nec[w] | r[:, i, j]).all() for i, j in product(
            range(n), repeat=2)] for w in range(worlds)])
        diamond = np.array([[(nec[w] & r[:, i, j]).any() for i, j in product(
            range(n), repeat=2)] for w in range(worlds)])
        converse = box.reshape(worlds, agents, n, n).transpose(0, 3, 1, 2)
        for d, expected in ((Believe(R), box), (~Believe(R), ~box),
                            (Believe(R).negative(), ~box), (Necessary(R), nec_box),
                            (Possible(R), diamond)):
            assert (M(d).array.reshape(worlds, -1)
                    == expected.reshape(worlds, -1)).all(), d
        assert (M(Believe(R)[::-1]).array.reshape(worlds, n, agents, n)
                == converse).all()
        assert (M(Believe(R).r).array.reshape(worlds, n, n, agents)
                == box.reshape(worlds, agents, n, n).transpose(0, 3, 2, 1)
                ).all()
        assert (M(R.r).array.reshape(worlds, n, n)
                == r.transpose(0, 2, 1)).all()
        assert (M(Believe(R).r.l).array == M(Believe(R)).array).all()


def test_agents_are_lines_of_identity():
    # Two agents, the first believes p, the second does not: the first
    # believes it, someone does and not everyone does.
    p = Box("p", Ty(), Ty())
    first = Box("first", Ty(), A)
    M = Model(ob={"W": 2, "A": 2}, ar={
        "p": [0, 1], "first": [[1, 0], [1, 0]],
        "Believe": [[[0, 1], [1, 1]], [[0, 1], [1, 1]]]})
    for d, expected in ((first >> Believe(p), [1, 1]),
                        (Spider(0, 1, A) >> Believe(p), [1, 1]),
                        (~(Spider(0, 1, A) >> ~Believe(p)), [0, 0]),
                        (Spider(0, 1, A) >> ~Believe(p), [1, 1])):
        assert M(d).array.astype(int).tolist() == expected, d


def test_line_of_identity_into_a_bubble():
    # Of some x, j believes R(x, x), de re, or j believes that R(x, x) of
    # some x, de dicto: the line of identity starts outside or inside.
    j = Box("j", Ty(), A)
    loop = Spider(1, 2, x) >> R @ x >> Spider(2, 0, x)
    de_re = j @ Spider(0, 1, x) >> Believe(loop)
    de_dicto = j >> Believe(Spider(0, 1, x) >> loop)
    M = Model(ob={"W": 2, "A": 1, "x": 2}, ar={
        "j": [[1], [1]], "R": [[[1, 0], [0, 0]], [[0, 0], [0, 1]]],
        "Believe": [[[1, 1]], [[1, 1]]]})
    assert M(de_re).array.astype(int).tolist() == [0, 0]
    assert M(de_dicto).array.astype(int).tolist() == [1, 1]


def test_simplify_carries_a_branch_into_every_bubble():
    # Two lines of identity that branch into the cut of a belief cross the
    # cut and the belief once each, then branch inside.
    y, j = Ty("y"), Box("j", Ty(), A)
    Q = Box("Q", x @ y @ y @ x, Ty())
    diagram = j @ Spider(0, 1, x) @ Spider(0, 1, y)\
        >> A @ Spider(1, 2, x) @ Spider(1, 2, y)\
        >> A @ Assertion.permutation([0, 2, 3, 1], x @ x @ y @ y)\
        >> ~Believe(Q)
    simplified = diagram.simplify()
    cut, = (box for box in simplified.boxes if box.args)
    assert cut.dom == A @ x @ y and len(cut.arg.boxes[0].dom) == 3
    q = np.zeros((2, 2, 2, 2, 2), dtype=bool)
    q[0, 0, 1, 1, 0] = True
    M = Model(ob={"W": 2, "A": 1, "x": 2, "y": 2}, ar={
        "j": [[1], [1]], "Q": q, "Believe": [[[1, 0]], [[0, 1]]]})
    assert M(diagram).array.tolist() == M(simplified).array.tolist()


def test_modality():
    assert Believe(R) != Desire(R) and Possible(R) != Necessary(R) and Possible(R).name == "Possible"
    assert Believe(R).dom == A @ x and Necessary(R).dom == x
    assert Believe(R, agent=x).agent == x != Believe(R).agent
    assert Possible(R).access(beta.Ty("W")) == Necessary(R).access(beta.Ty("W"))
    for d in (Believe(R), Desire(R, agent=x), Necessary(R), Possible(R)):
        assert d.negative().colour == black == d.negative().arg.colour
        assert d.negative().negative() == d
        assert d.dagger().dagger() == d and d.dagger().agent == d.agent
        assert d.up_to() != R.up_to()
    with raises(ValueError):
        Believe(R, method="frame")
    with raises(AxiomError):
        Necessary(R, dom=Denial.Ty("x"))


def test_a_formula_has_no_modality():
    p, q = Box("p", Ty(), Ty()), Box("q", Ty(), Ty())
    for d in (Tell(p), ~Believe(p), Desire(Necessary(p)), ~~Ask(p)):
        for read in (Diagram.to_formula, beta.Formula.from_diagram,
                     alpha.Formula.from_diagram):
            with raises(AxiomError, match="to_beta"):
                read(d)
    assert Tell(p).to_beta().to_formula() != Tell(q).to_beta().to_formula()
    assert str((p @ ~q).to_formula()) == "p & ~q"


def test_laws_fail_off_their_frames():
    def model(**ar):
        return Model(ob={"W": 3, "A": 1, "x": 1}, ar={
            "a": [0, 1, 0], "b": [1, 1, 1], "Necessary": np.eye(3),
            **{key: np.array(value, dtype=bool).reshape(3, 1, 3)
               for key, value in ar.items()}})
    chain = [[0, 1, 0], [0, 0, 1], [0, 0, 1]]
    assert not Model.belief_positive_introspection(model(
        Believe=chain, Desire=chain))
    fork = [[0, 1, 1], [0, 1, 0], [0, 0, 1]]
    assert not Model.belief_negative_introspection(model(
        Believe=fork, Desire=fork))
    blind = [[0, 0, 0], [0, 1, 0], [0, 0, 1]]
    assert not Model.desire_consistency(model(Believe=np.eye(3), Desire=blind))


def test_desire_belief_possibility_frame():
    """
    On two worlds and two agents, a frame validates ``Desire(P) ⊸ Believe(Possible(P))``
    for every proposition ``P`` at each agent exactly when ``R_B ⊆ R_D ;
    R^op`` at that agent. The four propositions are the elements of a wire
    ``x``, each a valuation; the second agent believes and wants every world,
    valid on a serial ``Necessary``, so that each agent is checked on its own.
    """
    P = Box("P", x, Ty())
    valuations = np.array(list(product((0, 1), repeat=2)), dtype=bool).T
    left, right = Desire(P).to_beta(), Believe(Possible(P)).to_beta()
    validated = refuted = 0
    for B, D, N in product(
            filter(is_kd45, relations(2)),
            [D for D in relations(2) if D.any(axis=1).all()],
            relations(2)):
        if not N.any(axis=1).all():
            continue
        inclusion = (B <= (D.astype(int) @ N.T.astype(int) > 0)).all()
        full = np.ones((2, 2), dtype=bool)
        ar = {"Believe": np.stack([B, full], 1), "Desire": np.stack([D, full], 1),
              "Necessary": N, "P": valuations}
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
    B, D = np.array(M.ar["Believe"]), np.array(M.ar["Desire"])
    assert all(is_kd45(B[:, k]) for k in range(M.ob["A"]))
    assert D.any(axis=2).all() and np.array(M.ar["Should"]).any(axis=2).all()
    assert M.believes_possible()


def test_tell_is_its_definition_and_no_box():
    """
    ``Tell(R)`` from speaker, hearer and ``x`` to ``x`` holds exactly when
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
        assert (M(Tell(R)).array.reshape(agents, agents, -1)
                == expected).all()
        top = M(Tell(Assertion.blank(x, x))).array.reshape(agents, -1)
        assert (top.all(axis=1) == t).all()
        assert (M(~Tell(R)).array == ~M(Tell(R)).array).all()


def test_tell_twice_cancels_out():
    """
    A speaker telling what it tells cancels out, as a double cut does: a
    consequence of the veracity laws, checked here rather than in the
    property matrix, whose largest models make it take minutes.
    """
    twice = Spider(1, 2, A) @ Spider(1, 2, A) @ x\
        >> Assertion.permutation([0, 2, 1, 3, 4], A @ A @ A @ A @ x)
    rng = np.random.default_rng(0)
    for worlds, agents in product((1, 2), (1, 2)):
        r = rng.random((worlds, 2, 2)) < .5
        t = rng.random((worlds, agents)) < .5
        M = Model(ob={"W": worlds, "A": agents, "x": 2}, ar={"a": r, "T": t})
        assert M(twice >> Tell(Tell(a))) == M(content)


def test_trust_off_its_frame():
    """
    A trusted telling or request of ``a``, which holds only at the first
    world, while the obligations of its hearer see both, is no obligation
    of ``a``, until :func:`frame` adds the obligations to it; an untrusted
    one never is, so its law holds anyway.
    """
    for trust in (1, 0):
        ar = {"a": [[[1]], [[0]]], "Trusted": np.full((2, 2, 2), trust),
              **dict.fromkeys(("Believe", "Desire", "Should"), np.ones((2, 2, 2))),
              "Necessary": np.ones((2, 2)),
              **dict.fromkeys(("Tell", "Request"), np.tile(
                  np.array([1, 0], bool), (2, 2, 2, 1)))}
        ob = {"W": 2, "A": 2, "x": 1}
        assert bool(EventModel.trusted_telling(EventModel(ob, ar)))\
            == bool(Model.trusted_request(Model(ob, ar))) == (not trust)
        assert EventModel.trusted_telling(EventModel(ob, frame(ar)))
        assert Model.trusted_request(Model(ob, frame(ar)))


def test_ask_is_its_two_answers():
    """
    The two answers to ``Ask(p)`` go from the asker and the askee, as the
    question does, and the guards' reading of :class:`Tell` takes exactly
    one of them, while two events can both be told.
    """
    p = Box("p", Ty(), Ty())
    yes, no = Ask(p).alternatives()
    assert yes.dom == no.dom == Ask(p).dom == A @ A
    for t, v in product((0, 1), repeat=2):
        M = Model(ob={"W": 1, "A": 2}, ar={"p": [v], "T": [[t, 1 - t]]})
        assert (M(yes).array ^ M(no).array).all()
    M = EventModel(ob={"W": 1, "A": 2}, ar={
        "p": [1], "Tell": np.zeros((1, 2, 2, 1), bool)})
    assert M(yes).array.all() and M(no).array.all()
    with raises(AxiomError):
        Ask(p).to_beta()
