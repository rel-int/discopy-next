"""Throwaway: one abstract term, three legs: English, Lean text and a peirce.gamma diagram.
`to_gamma` is what the library lacks: it sends a constant `Tell : E >> (Prop >> Prop)` to a bubble."""

import numpy as np

from discopy.lambek import abstract
from discopy.lambek.abstract import Ty, String, Position, Functor
from discopy.montague import Lexicon, E, Quantifier
from discopy.peirce import beta, gamma
from discopy.peirce.beta import Prop, Formula, Sort
from discopy.python import Function

BUBBLES = {"says": gamma.Tell}
relation = Formula.relation


def bubble_relation(self, context):
    head, args = self.spine()
    if not (
        isinstance(head, Sort.Constant)
        and head.name in BUBBLES
        and len(args) == 2
    ):
        return relation(self, context)
    agent, arg = args
    dom = agent.freevars + arg.freevars
    result = agent.element() @ self.diagram.id(
        self.diagram.ob().tensor(*(self.wire(v.cod) for v in arg.freevars))
    ) >> BUBBLES[head.name](arg.relation(arg.freevars), agent=self.wire(E))
    return (
        self.wiring(context, self.freevars)
        >> self.wiring(self.freevars, dom)
        >> result
    )


def to_gamma(formula):
    """The gamma diagram of a formula, its constants of BUBBLES as bubbles."""
    old = Formula.diagram
    Formula.diagram, Formula.relation = gamma.Assertion, bubble_relation
    try:
        return formula.to_diagram()
    finally:
        Formula.diagram, Formula.relation = old, relation


np_, s = Ty("np"), Ty("s")
thesis, zx, t = np_("Had17"), np_("ZX_complete"), np_("Thm527")
says, relies = (np_ >> (s >> s))("says"), (np_ >> (np_ >> s))("relies")
term = says(thesis)(relies(zx)(t))
C = E >> (Prop >> Prop)
meaning = Quantifier(lambda S: Prop(lambda p: S(lambda x: C("says")(x, p))))
formal = Lexicon(ar_map={"says": meaning})
english = abstract.Lexicon(
    ob_map={np_: String, s: String},
    ar_map={
        thesis: String("Hadzihasanovic's thesis"),
        zx: String("the completeness of ZX"),
        t: String("Theorem 5.27"),
        says: String(
            lambda x: String(lambda p: x.compose(String("says that"), p))
        ),
        relies: String(
            lambda x: String(lambda y: x.compose(String("relies on"), y))
        ),
    },
)
words = Functor(
    {Position: list}, lambda w: lambda: lambda xs: xs + [w.name], cod=Function
)

if __name__ == "__main__":
    print("abstract:", term)
    print("english :", *words(english(term))()([]))
    f = formal(term)
    print("formula :", f)
    print("lean    :", f.to_lean())
    g = to_gamma(f)
    print("gamma   :", g)
    from knowledge import M, rel, says as built

    ren = {"ZX_complete": "ZX-complete", "Thm527": "Thm 5.27"}
    ar = dict(M.ar)
    ar.update({k: ar[v] for k, v in ren.items()})
    M2 = gamma.EventModel(ob=M.ob, ar=ar)
    hand = built("Had17", rel["relies"], "ZX-complete", "Thm 5.27")
    print(
        "same meaning as the hand-built claim:",
        (M2(g).array == M2(hand).array).all(),
        M2(g).array.tolist(),
    )
    print(
        "gamma to lean through beta:",
        g.to_beta(events=True).to_formula().to_lean(),
    )

    # what is missing today
    p, q = (gamma.Box(x, gamma.Ty(), gamma.Ty()) for x in "pq")
    told = [gamma.Tell(d, agent=gamma.Ty("E")).to_formula() for d in (p, q)]
    print("to_formula drops the content:", told[0], "|", told[0] == told[1])
    print(
        "an event as beta reads it, says(Had17, p) == says(Had17, q):", end=" "
    )
    rng = np.random.default_rng(1)
    models = [
        beta.Model(
            ob={"E": 2},
            ar={
                "Had17": [1, 0],
                "says": rng.random((2, 2)) > 0.5,
                "p": True,
                "q": True,
            },
        )
        for _ in range(50)
    ]
    first, second = (C("says")(E("Had17"), Prop(x)) for x in "pq")
    print(all(first.eval(N) == second.eval(N) for N in models))
    print(
        "a declaration's name:",
        E("DisCoLean.Statements.ZW.complete").to_lean(),
    )
    # the settled reading: vacuous in Lean, kept in gamma
    sorry = Quantifier(lambda S: Prop(lambda p: Prop("sorry")))
    print("lean, as settled:", Lexicon(ar_map={"says": sorry})(term).to_lean())
