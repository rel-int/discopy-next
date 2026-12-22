"""Throwaway: the example of the design note, built by hand on discopy.peirce.gamma."""

import itertools
import numpy as np
from discopy.peirce import beta
from discopy.peirce.gamma import Ty, Box, Id, Tell, EventModel

E, I = Ty("E"), Ty()
NAMES = [
    "Hadzihasanovic",
    "Had17",
    "NW17",
    "dVV24",
    "BDHS25",
    "Hen49",
    "Thm 5.27",
    "Thm 3.5",
    "ZX-complete",
    "ZW.complete",
    "ZW.universal",
    "Peirce.completeness",
    "Peirce.soundness",
    "q-ZW",
    "ZW_d",
]
name = {n: Box(n, I, E) for n in NAMES}
rel = {
    r: Box(r, E @ E, I)
    for r in ("wrote", "proves", "cites", "formalises", "relies")
}
complete, qudit = Box("complete", E, I), Box("qudit", E, I)
FACTS = [
    ("wrote", "Hadzihasanovic", "Had17"),
    ("proves", "Had17", "Thm 5.27"),
    ("proves", "BDHS25", "Thm 3.5"),
    ("cites", "Had17", "NW17"),
    ("cites", "NW17", "Had17"),
    ("cites", "dVV24", "Had17"),
    ("cites", "BDHS25", "Hen49"),
    ("formalises", "ZW.complete", "Thm 5.27"),
    ("formalises", "ZW.universal", "Thm 5.27"),
    ("formalises", "Peirce.completeness", "Thm 3.5"),
    ("formalises", "Peirce.soundness", "Thm 3.5"),
]


def fact(r, a, b):
    return name[a] @ name[b] >> rel[r]


def says(source, inside, *args):
    """A source says something: one agent wire, the names outside the bubble."""
    return name[source] @ Id(I).tensor(*(name[a] for a in args)) >> Tell(
        inside, agent=E
    )


def leaves_open(source, inside, *args):
    return ~says(source, inside, *args) @ ~says(source, ~inside, *args)


def model(names, w_count=3):
    """An event model on some names, its worlds the truth values of three unknowns."""
    n, idx = len(names), {m: i for i, m in enumerate(names)}
    worlds = (
        list(itertools.product((0, 1), repeat=3)) if w_count else [(1, 1, 1)]
    )
    W = len(worlds)  # relies on?, q-ZW complete?, ZW_d complete?
    ar = {m: np.tile(np.eye(n, dtype=bool)[i], (W, 1)) for m, i in idx.items()}
    for r in rel:
        ar[r] = np.zeros((W, n, n), bool)
    for r, s, t in FACTS:
        if s in idx and t in idx:
            ar[r][:, idx[s], idx[t]] = True
    ar["complete"], ar["qudit"] = (
        np.zeros((W, n), bool),
        np.zeros((W, n), bool),
    )
    ar["Tell"] = np.ones(
        (W, n, W), bool
    )  # who says nothing allows every world
    for w, (x, y, z) in enumerate(worlds):
        for key, args, value in (
            ("relies", ("ZX-complete", "Thm 5.27"), x),
            ("complete", ("q-ZW",), y),
            ("complete", ("ZW_d",), z),
            ("qudit", ("q-ZW",), 1),
            ("qudit", ("ZW_d",), 1),
        ):
            if set(args) <= set(idx):
                ar[key][(w, *(idx[a] for a in args))] = value
        for who, value in (("Had17", x), ("dVV24", z)):
            if who in idx:
                ar["Tell"][:, idx[who], w] = value
    return EventModel(ob={"W": W, "E": n}, ar=ar), idx


CLAIMS = ["Had17", "dVV24", "Hen49", "ZX-complete", "Thm 5.27", "q-ZW", "ZW_d"]
M, idx = model(CLAIMS)
ar, n, W = M.ar, M.ob["E"], M.ob["W"]

if __name__ == "__main__":
    from discopy.peirce.gamma import Spider

    holds = lambda d: bool(M(d).array.all())
    # a tensor of diagrams holds when each does: read apart, since together they exhaust memory
    leaves = lambda s, d, *a: (
        holds(~says(s, d, *a)) and holds(~says(s, ~d, *a))
    )
    F, _ = model(NAMES, 0)
    print(
        "facts hold:",
        sum(bool(F(fact(*f)).array.all()) for f in FACTS),
        "of",
        len(FACTS),
    )
    exists = Spider(0, 2, E) >> qudit @ complete
    print(
        "Had17 says ZX relies on 5.27:",
        holds(says("Had17", rel["relies"], "ZX-complete", "Thm 5.27")),
    )
    print(
        "Had17 leaves open: q-ZW complete",
        leaves("Had17", complete, "q-ZW"),
        "| some qudit calculus complete",
        leaves("Had17", exists),
    )
    print(
        "dVV24 says: ZW_d complete",
        holds(says("dVV24", complete, "ZW_d")),
        "| some qudit calculus complete",
        holds(says("dVV24", exists)),
        "| q-ZW complete",
        holds(says("dVV24", complete, "q-ZW")),
    )
    print(
        "open and settled together:",
        leaves("Had17", exists) and holds(says("dVV24", exists)),
    )
    print("Hen49 leaves it open too:", leaves("Hen49", exists))
    S = beta.Sort("E")
    P = beta.Prop
    R = {r: (S >> (S >> P))(r) for r in rel}
    query = S(
        lambda l: S.exists(
            lambda t: S.exists(
                lambda p: (
                    R["formalises"](l, t)
                    & R["proves"](p, t)
                    & R["cites"](S("dVV24"), p)
                )
            )
        )
    )
    B = beta.Model(
        ob={"E": len(NAMES)},
        ar={k: v[0] for k, v in F.ar.items() if k != "Tell"},
    )
    print(
        "query:",
        query,
        "->",
        [NAMES[i] for i, v in enumerate(query.eval(B).array.reshape(-1)) if v],
    )
    try:
        B(query.to_diagram())
    except MemoryError as e:
        print("its diagram:", e)
    inside = name["dVV24"] >> Tell(name["ZW_d"] >> complete, agent=E)
    outside = says("dVV24", complete, "ZW_d")
    shifted = ar["ZW_d"].copy()
    shifted[1] = np.eye(n, dtype=bool)[0]
    M2 = EventModel(ob=M.ob, ar={**ar, "ZW_d": shifted})
    print(
        "a name that shifts between worlds, inside the bubble:",
        M2(inside).array.astype(int).tolist(),
        "outside:",
        M2(outside).array.astype(int).tolist(),
    )
    M3 = EventModel(ob=M.ob, ar={**ar, "complete": np.ones((W, n), bool)})
    print(
        "complete in all worlds -> said by",
        int(
            M3(Tell(name["ZW_d"] >> complete, agent=E)).array.all(axis=0).sum()
        ),
        "of",
        n,
        "names",
    )
