> 3. Formalise the completeness theorem of Bonchi et al. (arXiv:2401.07055) on top of these translations, with audited statements in `DisCoLean/Statements/` (no `sorry` or extra axioms).
>
> spawn high-reasoning Fable threads for the completeness results as a stack of PRs

PR 3 of 4 of the stack that proves Theorem 3.2 of arXiv:2401.07055, on `amp/peirce-complete-theories` (PR 2): Lemma 8.2 and Theorem 8.3.

- [x] Add constants `k : 0 → 1` to a signature, on the `Signature.Hom`, `Diagram.map` and `Model.reduct` that PR 2 defines (`sem (M.reduct ι) c ↔ sem M (c.map ι)` is its `Diagram.sem_map`)
- [WIP] @T-01a26044-6b6f-74fe-a52b-df14fa81b897-2026-12-10 15:24 Witness constants indexed by the diagrams `1 → 0` themselves, level by level, so that no `Countable` hypothesis is needed: every diagram on them has its constant
- [ ] Erase a constant (Def. G.5), and prove that the erasure of a constant-free diagram discards the new wire (Lemma G.6)
- [ ] Prove that erasure preserves the deduction relation of a theory (Lemma G.7)
- [ ] Prove that adding a witness keeps a theory non-trivial (Lemma 8.2), and that so does adding every witness, by the finite character of the deduction relation
- [ ] Prove Theorem 8.3: a non-trivial theory extends to one with Henkin witnesses that is syntactically complete and non-contradictory
- [ ] Restate the definitions and theorems in `DisCoLean/Statements/Peirce.lean`, audited with no `sorry` or extra axiom
- [ ] Document it in `discolean/README.md` and add the `changelog.d/` fragment
