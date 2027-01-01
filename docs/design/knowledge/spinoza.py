"""Throwaway: Ethics I, proposition 8 from Bobcat's parse to a gamma diagram.

It needs the formulas of next#1354: check that branch out in a worktree and run
`PYTHONPATH=<worktree> uv run python docs/design/knowledge/spinoza.py`.
"""

import sys
from unittest.mock import MagicMock
import numpy as np

# only the parser itself needs torch, and the parse is stored below
sys.modules.setdefault("torch", MagicMock())
sys.modules.setdefault("torch.nn", MagicMock())

from discopy.lambek.bobcat import Derivation  # noqa: E402
from discopy.montague import Lexicon, Quantifier  # noqa: E402
from discopy.peirce import gamma  # noqa: E402
from discopy.peirce.beta import Prop  # noqa: E402

# Bobcat's parse of Elwes's translation (Project Gutenberg 3800), uncorrected
PARSE = ('S[dcl]',
 None,
 [('S[dcl]',
   None,
   [('NP', None, [('NP[nb]/N', 'Every', []), ('N', 'substance', [])]),
    ('S[dcl]\\NP',
     None,
     [('(S[dcl]\\NP)/(S[adj]\\NP)',
       None,
       [('(S[dcl]\\NP)/(S[adj]\\NP)', 'is', []),
        ('(S\\NP)\\(S\\NP)', 'necessarily', [])]),
      ('S[adj]\\NP', 'infinite', [])])]),
  ('.', '.', [])])


def load(cat, word, children):
    return Derivation(cat, 1.0, word, tuple(load(*c) for c in children))


VP, box = Quantifier >> Prop, (Prop >> Prop)("Necessary")


def necessarily(typ):
    """The one entry by hand: it is necessary that the whole sentence holds."""
    if typ == Quantifier >> (VP >> Prop):
        return Quantifier(lambda Q: VP(lambda V: box(V(Q))))
    return None


def by_hand(S, T, R):
    """At each world, every substance of every world it reaches is infinite."""
    return [
        all(T[v, x] for v in np.flatnonzero(r) for x in np.flatnonzero(S[v]))
        for r in R
    ]


if __name__ == "__main__":
    lexicon = Lexicon(ar_map={"necessarily": necessarily})
    formula = gamma.Formula.from_beta(lexicon(load(*PARSE).conjoin()))
    diagram = formula.to_diagram()
    print(formula, diagram, sep="\n")
    agree = 0
    for seed in range(300):
        rng = np.random.default_rng(seed)
        S, T = rng.random((3, 2)) < 0.4, rng.random((3, 2)) < 0.8
        R = rng.random((3, 3)) < 0.5
        M = gamma.Model(
            ob={"W": 3, "E": 2},
            ar={"substance": S, "infinite": T, "Necessary": R},
        )
        agree += M(diagram).array.ravel().tolist() == by_hand(S, T, R)
    print("agrees with the calculation by hand:", agree, "of 300")
    diagram.draw(path="spinoza-p8-gamma.png", figsize=(9, 4))
