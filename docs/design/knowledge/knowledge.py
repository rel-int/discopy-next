"""Throwaway: the example of the design note, built by hand on discopy.peirce.gamma."""

import itertools
import numpy as np
from discopy.peirce import beta
from discopy.peirce.gamma import Ty, Box, Id, Tell, EventModel

I = Ty()
SORTS = {
    "Person": ["Hadzihasanovic"],
    "Paper": ["Had17", "NW17", "dVV24", "BDHS25", "Hen49"],
    "Theorem": ["Thm 5.27", "Thm 3.5", "ZX-complete"],
    "Declaration": [
        "ZW.complete",
        "ZW.universal",
        "Peirce.completeness",
        "Peirce.soundness",
    ],
    "Calculus": ["q-ZW", "ZW_d"],
}
SORT = {n: sort for sort, names in SORTS.items() for n in names}
NAMES = list(SORT)
name = {n: Box(n, I, Ty(sort)) for n, sort in SORT.items()}
RELATIONS = {
    "wrote": ("Person", "Paper"),
    "proves": ("Paper", "Theorem"),
    "cites": ("Paper", "Paper"),
    "formalises": ("Declaration", "Theorem"),
    "relies": ("Theorem", "Theorem"),
}
rel = {r: Box(r, Ty(*sorts), I) for r, sorts in RELATIONS.items()}
Paper, Calculus = Ty("Paper"), Ty("Calculus")
complete, qudit = Box("complete", Calculus, I), Box("qudit", Calculus, I)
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
        inside, agent=Paper
    )


def model(names, unknowns=True):
    """An event model on some names, its worlds the values of three unknowns."""
    sets = {k: [n for n in v if n in names] for k, v in SORTS.items()}
    size = {k: len(v) for k, v in sets.items()}
    idx = {n: i for v in sets.values() for i, n in enumerate(v)}
    # relies on?, q-ZW complete?, ZW_d complete?
    worlds = list(itertools.product((0, 1), repeat=3))
    worlds = worlds if unknowns else [(1, 1, 1)]
    W = len(worlds)
    ar = {
        n: np.tile(np.eye(size[SORT[n]], dtype=bool)[i], (W, 1))
        for n, i in idx.items()
    }
    for r, (a, b) in RELATIONS.items():
        ar[r] = np.zeros((W, size[a], size[b]), bool)
    for r, s, t in FACTS:
        if s in idx and t in idx:
            ar[r][:, idx[s], idx[t]] = True
    for r in ("complete", "qudit"):
        ar[r] = np.zeros((W, size["Calculus"]), bool)
    # who says nothing allows every world
    ar["Tell"] = np.ones((W, size["Paper"], W), bool)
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
    return EventModel(ob={"W": W, **size}, ar=ar), idx


CLAIMS = ["Had17", "dVV24", "Hen49", "ZX-complete", "Thm 5.27", "q-ZW", "ZW_d"]
M, idx = model(CLAIMS)
ar, W = M.ar, M.ob["W"]

if __name__ == "__main__":
    from discopy.peirce.gamma import Spider

    holds = lambda d: bool(M(d).array.all())
    # a tensor of diagrams holds when each does: read apart, since together they exhaust memory
    leaves = lambda s, d, *a: (
        holds(~says(s, d, *a)) and holds(~says(s, ~d, *a))
    )
    F, _ = model(NAMES, unknowns=False)
    print(
        "facts hold:",
        sum(bool(F(fact(*f)).array.all()) for f in FACTS),
        "of",
        len(FACTS),
    )
    exists = Spider(0, 2, Calculus) >> qudit @ complete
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
    S = {k: beta.Sort(k) for k in SORTS}
    R = {
        r: (S[a] >> (S[b] >> beta.Prop))(r) for r, (a, b) in RELATIONS.items()
    }
    query = S["Declaration"](
        lambda d: S["Theorem"].exists(
            lambda t: S["Paper"].exists(
                lambda p: (
                    R["formalises"](d, t)
                    & R["proves"](p, t)
                    & R["cites"](S["Paper"]("dVV24"), p)
                )
            )
        )
    )
    B = beta.Model(
        ob={k: v for k, v in F.ob.items() if k != "W"},
        ar={k: v[0] for k, v in F.ar.items() if k != "Tell"},
    )
    declarations = SORTS["Declaration"]
    answer = [query.eval(B), B(query.to_diagram())]
    for how, r in zip(("formula", "diagram"), answer):
        found = [d for d, v in zip(declarations, r.array.reshape(-1)) if v]
        print("query as a", how, query, "->", found)
    try:
        R["cites"](S["Person"]("Hadzihasanovic"), S["Paper"]("NW17"))
    except ValueError as e:
        print("a person citing a paper:", e)
    p = Box("p", I, I)
    try:
        M4 = EventModel(
            ob={"W": 1, "Paper": 2, "Person": 3},
            ar={"p": [1], "Tell": np.ones((1, 2, 1), bool)},
        )
        M4(Tell(p, agent=Paper))
        M4(Tell(p, agent=Ty("Person")))
    except ValueError as e:
        print("papers and people sharing one Tell:", e)
    inside = name["dVV24"] >> Tell(name["ZW_d"] >> complete, agent=Paper)
    outside = says("dVV24", complete, "ZW_d")
    shifted = ar["ZW_d"].copy()
    shifted[1] = np.eye(2, dtype=bool)[idx["q-ZW"]]
    M2 = EventModel(ob=M.ob, ar={**ar, "ZW_d": shifted})
    print(
        "a name that shifts between worlds, inside the bubble:",
        M2(inside).array.astype(int).tolist(),
        "outside:",
        M2(outside).array.astype(int).tolist(),
    )
    M3 = EventModel(ob=M.ob, ar={**ar, "complete": np.ones((W, 2), bool)})
    print(
        "complete in all worlds -> said by",
        int(
            M3(Tell(name["ZW_d"] >> complete, agent=Paper))
            .array.all(axis=0)
            .sum()
        ),
        "of",
        M.ob["Paper"],
        "papers",
    )
