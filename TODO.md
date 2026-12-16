>
>
>
> P2: `exists_henkin` needs a countable signature (`[Countable S.Box]`), but this line states the result without that qualifier. Add "of a countable signature" so the entry matches the theorem.
>
>
>
>
>
> P2: `lean_name` leaves reserved Lean syntax words such as `include` and `termination_by` unquoted, so formulas using those valid symbol names produce unparsable `to_lean` output. Add the missing reserved words (at minimum `include`, `omit`, `termination_by`, and `decreasing_by`) to `LEAN_KEYWORDS`.
>
>
>
>
>
> P2: This changelog claim omits that `R` must be a zero-wire box. Qualify both inclusions as applying to a proposition, otherwise readers may interpret them as claims about arbitrary boxes, for which the expressions are generally not even well-typed.
>
>
>
>
>
> P3: This overstates the case: the initial stage already has `n` variables, so the theory is not empty when no witness is ever consistent. Only the fresh witness variables are missing. Reword to say that fresh witnesses are absent in that case.
>
>
>
>
>
> P3: This bullet says the two laws are "still to derive", but `Inequality.lean` in this same PR derives `irreflexive` and `decided`, and `converse_law` uses them. Drop the pending-work clause so the entry describes the final state.
>
>
>
>
>
> P3: The `_one` lemmas live in `Beta/Equality.lean`, not `NPR.lean`. Name that file here so readers can find them.
>
>
>
>
>
> P3: This cites Proposition 4.4 to arXiv:2401.07055, but `Wires.lean` cites the same Proposition 4.4 to arXiv:2505.05306 (*The Calculus of Neo-Peircean Relations*). Use one reference for the NPR maps.
>
>
>
>
>
> P3: The module docstring's sentence about `le_neg_iff` is garbled. `Decided S` appears nowhere else in the file, and the sentence does not say what the lemma proves. Rewrite the paragraph to state the equivalence directly: `a ≲ b.neg` holds exactly when `pair a b ⨾ cups` is below `(discards).neg`, proved via `pair_ids_cups_le_iff` and `slides_law`.
>
>
>
>
>
> P3: This docstring sentence is ungrammatical and contradicts the file: it says there is no comonoid law on `n` wires, but `copies_discards` proves the counit law on `n` wires. Reword it to state that the counit law on `n` wires is included, and list `copies_discards` in the bullets.

- [WIP] @T-8ee4caad-2026-12-16 10:56 Quote Lean syntax in formulae and reconcile the statements with the proved laws
