"""Throwaway: "says" as a constant on propositions against the bubble `Tell`.

It needs the formulas of next#1354, see `spinoza.py`.
"""

import numpy as np
from discopy.peirce.gamma import Box, EventModel, Model, Prop, Sort, Tell, Ty

Paper = Sort("Paper")
says = (Paper >> (Prop >> Prop))("says")
p, q = Prop("p"), Prop("q")
# p holds at the first of two worlds and q at both, so p & q is the
# proposition [1, 0], number 2 of 4, and the one thing the paper says
VALUES = {"p": [1, 0], "q": [1, 1]}
said = np.array([[[i == 2 for i in range(4)]]] * 2)
M = Model(
    ob={"W": 2, "Paper": 1}, ar={**VALUES, "Had17": [[1], [1]], "says": said}
)
E = EventModel(
    ob={"W": 2, "Paper": 1}, ar={**VALUES, "Tell": np.array([[[1, 0]]] * 2)}
)

if __name__ == "__main__":
    for name, claim in (("p", p), ("q", q), ("p & q", p & q)):
        value = says(Paper("Had17"), claim).eval(M).array
        print("constant: says", name, value.astype(int).tolist())
    P, Q = Box("p", Ty(), Ty()), Box("q", Ty(), Ty())
    for name, claim in (("p & q", P @ Q), ("q", Q)):
        value = E(Tell(claim, agent=Ty("Paper"))).array
        print("bubble: says", name, value.astype(int).tolist())
