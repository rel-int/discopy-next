"""Throwaway: the two pictures of the note, hand-built, i.e. no parser made them."""

from span import to_gamma, BUBBLES
from discopy.peirce import gamma
from discopy.peirce.beta import Variable, Prop, Sort
from discopy.peirce.gamma import Box, Ty, Id

E = Sort("E")
BUBBLES["asks"] = gamma.Ask
P1, P2, C = E >> Prop, E >> (E >> Prop), E >> (Prop >> Prop)


def build(labels, body):
    """A formula on some names, their wires outside every bubble."""
    vs = [Variable(f"v{i}", E) for i in range(len(labels))]
    f = body(*vs)
    return Id(Ty()).tensor(
        *(Box(labels[vs.index(x)], Ty(), Ty("E")) for x in f.context)
    ) >> to_gamma(f)


R = {r: P2(r) for r in ("proves", "formalises", "relies on")}
claim = build(
    ["ZW.complete", "Thm 5.27", "Had17", "ZX-complete"],
    lambda l, t, h, z: (
        R["formalises"](l, t)
        & R["proves"](h, t)
        & C("says")(h, R["relies on"](z, t))
    ),
)
question = build(
    ["Had17", "dVV24", "ZW_d"],
    lambda h, d, c: (
        C("asks")(h, E.exists(lambda x: P1("qudit")(x) & P1("complete")(x)))
        & C("says")(d, P1("qudit")(c) & P1("complete")(c))
    ),
)
if __name__ == "__main__":
    for D in (gamma.Assertion, gamma.Denial):
        D.draw_left_to_right = True
    for k, d in dict(claim=claim, question=question).items():
        print(k, d)
        d.foliation().draw(
            path=f"{k}.png", figsize=(13, 7), fontsize=17, fontsize_types=12
        )
