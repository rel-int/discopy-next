> 3. Formalise the completeness theorem of Bonchi et al. (arXiv:2401.07055) on top of these translations, with audited statements in `DisCoLean/Statements/` (no `sorry` or extra axioms).
>
> spawn high-reasoning Fable threads for the completeness results as a stack of PRs

PR 4 of 4 of the stack that proves Theorem 3.2 of arXiv:2401.07055, on `amp/peirce-complete-henkin` (PR 3): the Henkin interpretation, Proposition 8.5, Theorem 8.6, (Gödel), (Prop), (General) and Theorem 3.2 itself.

- [x] The vector of constants `vec`, the tensor of maps `0 → 1` (Prop. G.1), with what the calculus as pushed proves of it
- [ ] The Henkin interpretation (Def. 8.4): the maps `0 → 1` of a theory up to its equivalence, a box holding of two vectors when the theory derives the closed diagram
- [ ] Prop. 8.5 for a non-contradictory, syntactically complete theory with witnesses of every arity (Lemma G.8 gives them from Henkin witnesses), by induction on the diagram
- [ ] Theorem 8.6, the Henkin interpretation is a model, and (Gödel) with Theorem 8.3 and the reduct of PR 2
- [ ] The trivial case (Prop), Lemmas G.9 to G.13: a trivial non-contradictory theory has no constant, so the same Prop. 8.5 applies
- [ ] (General) and Theorem 3.2 (Prop. G.14): an inclusion that holds in every model is derived
- [ ] The corollary through Mathlib: a semantic consequence between formulae of `FirstOrder.Language`, over every structure, the empty one included, is a derived inclusion of their diagrams
- [ ] Restate it in `DisCoLean/Statements/Peirce.lean`, audited with no `sorry` or extra axiom, update `discolean/README.md` and add the `changelog.d/` fragment
- [ ] Tick the completeness box of #1030's `TODO.md` on `amp/discolean-peirce`
- [ ] Move the proofs of `discolean/CompletenessDraft.lean` to `Completeness.lean` on the theorems of PR 1 to 3 as they are pushed, and delete the draft: none of its 16 axioms is left
