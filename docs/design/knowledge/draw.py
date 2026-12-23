"""Throwaway: three pictures of the note, hand-built, i.e. no parser made them.

It needs `gamma.Say` of the branch amp/gamma-says, see `spinoza.py` for how to
run a script on another branch.
"""

from span import to_gamma, BUBBLES
from discopy.peirce import gamma
from discopy.peirce.beta import Variable, Prop, Sort
from discopy.peirce.gamma import Box, Ty, Id

Paper, Theorem, Declaration, Calculus, Docstring, Proof = map(
    Sort,
    ("Paper", "Theorem", "Declaration", "Calculus", "Docstring", "Proof"),
)
BUBBLES.update(asks=gamma.Ask, says=gamma.Say)
C = Paper >> (Prop >> Prop)
qudit, complete = ((Calculus >> Prop)(r) for r in ("qudit", "complete"))


def build(labels, body):
    """A formula on some names, their wires outside every bubble."""
    vs = [Variable(f"v{i}", X) for i, (_, X) in enumerate(labels)]
    f = body(*vs)
    return Id(Ty()).tensor(
        *(Box(labels[vs.index(x)][0], Ty(), Ty(str(x.cod))) for x in f.context)
    ) >> to_gamma(f)


R = {
    r: (X >> (Y >> Prop))(r)
    for r, X, Y in (
        ("proves", Paper, Theorem),
        ("formalises", Declaration, Theorem),
        ("relies on", Theorem, Theorem),
    )
}
claim = build(
    [
        ("ZW.complete", Declaration),
        ("Thm 5.27", Theorem),
        ("Had17", Paper),
        ("ZX-complete", Theorem),
    ],
    lambda l, t, h, z: (
        R["formalises"](l, t)
        & R["proves"](h, t)
        & C("says")(h, R["relies on"](z, t))
    ),
)
question = build(
    [("Had17", Paper), ("dVV24", Paper), ("ZW_d", Calculus)],
    lambda h, d, c: (
        C("asks")(h, Calculus.exists(lambda x: qudit(x) & complete(x)))
        & C("says")(d, qudit(c) & complete(c))
    ),
)
known = (Proof >> Prop)("known")
derives = (Proof >> (Declaration >> (Declaration >> Prop)))("derives")
docstring = build(
    [
        ("Beta.NPR", Docstring),
        ("frobenius_one", Declaration),
        ("frobenius", Declaration),
    ],
    lambda s, one, n: (Docstring >> (Prop >> Prop))("says")(
        s, ~Proof.exists(lambda d: known(d) & derives(d, one, n))
    ),
)
if __name__ == "__main__":
    for D in (gamma.Assertion, gamma.Denial):
        D.draw_left_to_right = True
    for k, d in dict(
        claim=claim, question=question, docstring=docstring
    ).items():
        print(k, d)
        d.foliation().draw(
            path=f"{k}.png", figsize=(15, 7), fontsize=17, fontsize_types=10
        )
