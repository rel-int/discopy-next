"""
The derivations of every admissible law of every enrolled category, see
:meth:`discopy.testable.Axiom.derivation`.
"""

import pytest
from hypothesis import note

from discopy.abc import MarkovCategory
from discopy.utils import AxiomError

from proptest.conftest import selected

UNFOLIATED = ("left_whiskering", "right_whiskering")
"""
The laws whose derivation whiskers a step by a diagram, which a functor
unfoliates (next#1220): it breaks on the free Markov categories, whose
strategies draw layers of several boxes, e.g. copies and discards.
"""


def cells():
    """
    One parameter per admissible law, skipped when it does not apply or
    when the category has no rewrites to derive it in, e.g. matrices, and
    an expected failure when a tracked bug breaks its derivation.
    """
    for law in selected():
        if law.proof is None:
            continue
        if not law.applicable:
            marks = pytest.mark.skip(reason=(law.__doc__ or "").strip())
        elif not hasattr(law.category, "Rewrite"):
            marks = pytest.mark.skip(reason="No rewrites.")
        elif law.name in UNFOLIATED\
                and issubclass(law.category, MarkovCategory):
            marks = pytest.mark.xfail(
                reason="next#1220", raises=AxiomError, strict=False)
        else:
            marks = ()
        yield pytest.param(law, marks=marks, id=repr(law))


@pytest.mark.cell
@pytest.mark.parametrize("law", cells())
def test_derivation(law, drawn, search):
    """
    Build the derivation of an admissible law on generated arguments: the
    3-cell from its instance to its proof, which raises unless the proof is
    a rewrite from the first term of the law to its last.
    """
    def check(data):
        _, arguments = data.draw(
            law.sequents(**law.params), label=law.name)
        drawn.add(repr(arguments))
        cell = law.derivation(**arguments)
        note(cell)
        step, proof = cell.terms
        assert (proof.dom, proof.cod) == (step.dom, step.cod)

    search(check)
