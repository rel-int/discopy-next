> toumix's rulings on #1061 and the n-wire laws, as relayed by thread T-01a259c7-75bb-76e5-ba42-d9b5ea876a46 on 2026-12-11:
>
> 1. Keep the two mirror-image converse laws, `converse_cup` and `converse_cap`, rather than one law plus a mirroring rule.
> 2. State the converse axioms for boxes only, as `box_unit` is, and derive them for every diagram by induction on the diagram, as a lemma.
> 3. Do the same for the comonoid and Frobenius laws: the axioms stay on one wire, as in #1057 and the paper, and the n-wire versions are derived by induction, as `copies_discards` already is.
>
> Your witness route (projections out of a context of N wires instead of fresh constants erased by φ) is fine; toumix didn't object. Rework #1061 to the box-only axioms, check that `not_complete`'s countermodel is still excluded and soundness still holds, then carry on along #1069. Reply when #1061 is reworked, and again when completeness is proved or blocked.

- [x] `converse_cup` and `converse_cap` are axioms of a box only; the law of every diagram holds in every model, `eval_converse_cup` and `eval_converse_cap`, and soundness goes through them
- [x] the countermodel of `not_complete` stays excluded: a proposition derives its converse from the law of a box
- [WIP] @T-19385355-2026-12-11 07:48 Statements, README row, changelog fragment and the docstring of `NPR.lean` say boxes; the law of every diagram, by induction on the diagram, is filed on #1069
