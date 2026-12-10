> 3. Formalise the completeness theorem of Bonchi et al. (arXiv:2401.07055) on top of these translations, with audited statements in `DisCoLean/Statements/` (no `sorry` or extra axioms).
>
> spawn high-reasoning Fable threads for the completeness results as a stack of PRs

PR 2 of 4 of the stack on #1030, the theories of §7 and the Zorn step: based on `amp/peirce-complete-calculus` (#1040), with `amp/peirce-complete-henkin` and `amp/peirce-complete-model` built on it.

- [x] Theories as sets of axioms: inclusion, a theory with one more axiom, the union of a chain, and a derivation from that union uses one theory of the chain (Prop. G.3)
- [ ] Contradictory, trivial and syntactically complete theories, and a contradictory theory is trivial (Lemmas 7.5 and F.1)
- [x] Signature morphisms: the map on diagrams, theories and derivations (Lemma 7.12) and the reduct of a model
- [ ] The deduction theorem (Theorem 7.7) and Corollary 7.8
- [ ] A non-contradictory theory has a syntactically complete, non-contradictory extension, by Zorn's lemma (Prop. G.4)
- [x] Tell the Henkin and model threads the names and the branch, and open the draft pull request
- [ ] Restate the results in Statements/Peirce.lean, audited, with the README and a changelog fragment
- [ ] Tell the Henkin and model threads when the deduction theorem, Corollary 7.8, Lemma 7.5 and Prop. G.4 are pushed, and the coordinator when the pull request is ready
