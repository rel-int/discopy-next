> Prove completeness of `peirce.beta`'s diagrams for first-order logic in `discolean/`: every semantic inclusion of diagrams is derivable, i.e. `∀ {n m} (d e : Diagram S n m), d ≦ e → d ≲ e`. Then `Headline S` follows from `headline_iff_complete`.
>
> toumix's direction, in his words: "constructing the Henkin witnesses from the is_cartesian predicate should be doable". Find the `is_cartesian` predicate (on maps, the deterministic and total relations), and use the maps it picks out to build the Henkin witnesses for the term model, along the completeness proof in the appendices of the NPR paper (Bonchi, Di Giorgio, Haydon and Sobociński, arXiv:2401.07055, long version arXiv:2505.05306). Check every reference against the paper itself, not from memory.
>
> State of play: soundness is proved on draft PR https://github.com/rel-int/discopy-next/pull/1057 (branch `amp/peirce-lean`, commits a4af343a2 and ffc3993b0), in `discolean/DisCoLean/Peirce/Beta/`, restated in `Statements/Peirce.lean`. It's one sort, white and black generators with no cuts, possibly empty models, the `beta.NPR` laws stated once in white, and `Derives.negate` applying them backwards on black diagrams. #1057 is about to merge into next `main` (after #1015 lands), so start from `amp/peirce-lean` on a branch of your own and merge `main` in once #1057 is there. `discolean/` uses Lean 4.35.0 with Mathlib pinned at v4.35.0. Mathlib has no complete proof system to reuse. You may download Lean and Mathlib's cache onto your orb.
>
> A known risk to settle first: in the Lean model a box's converse is primitive, tied to the box only by `box_unit`, and completeness may fail with it. Check whether it does, and fix the model if needed, before building the Henkin construction on top.
>
> Build it as a series of readable pull requests rather than one. Audit the final theorem for axioms (propext, Classical.choice and Quot.sound only, as soundness). If the proof forks in a way only toumix can decide, stop and ask one question with your recommendation. Do the work yourself and don't start other threads. Reply to thread T-01a259c7-75bb-76e5-ba42-d9b5ea876a46 when the converse question is settled, and when completeness is proved or blocked, with branches, commits and the theorem statement.

- [WIP] @T-19385355-2026-12-11 00:39 the copies, discards and swaps of `n` wires are maps, by induction on their definitions
- [ ] maps are homomorphisms of comonoids (Proposition 4.4 of arXiv:2505.05306), left adjoints, ordered discretely, and their mirror images go through a cut (Proposition 6.5.(2))
- [ ] the greatest relation, and the conjunction is above every lower bound
- [ ] the counit law of `n` wires by induction from one wire (Appendix D.2), to measure the route
- [ ] changelog fragment, `discolean/README.md` row, Statements restatement
