> 3. Formalise the completeness theorem of Bonchi et al. (arXiv:2401.07055) on top of these translations, with audited statements in `DisCoLean/Statements/` (no `sorry` or extra axioms).
>
> spawn high-reasoning Fable threads for the completeness results as a stack of PRs

PR 1 of 4 of the stack on #1030, the calculus: `amp/peirce-complete-theories`, `amp/peirce-complete-henkin` and `amp/peirce-complete-model` build on it.

- [x] Move the syntax to the paper's: generators on one wire in two colours, composition and tensor in two colours, the diagrams on n wires derived as in Table 1, with cut, dagger and linear adjoint as functions and the relational semantics
- [x] Port the translations to and from formulae and every statement of Statements/Peirce.lean, keeping their meaning
- [x] State the calculus relative to a theory: the structural laws and the axioms of Fig. 9 at every arity, closed under mirror image and photographic negative, and prove it sound (Prop. 6.7, 7.2)
- [x] Tell the three threads above the names and the branch, open the draft pull request and ask the change of syntax on it
- [x] Linear adjoints of every diagram, residuation and Lemma 6.6 (Lemmas 5.3, 5.4, E.15 to E.18)
- [x] Maps and Prop. 6.4, with the colour exchange laws of copy, discard, merge and start
- [x] The mirror image is the bent diagram (Prop. 6.2, Cor. 6.3)
- [ ] The Boolean algebra of each homset and the enrichments (Prop. 6.5, Lemmas E.9 to E.13)
- [ ] What the theories, Henkin and model pull requests ask of the calculus: scalars, wirings as functions on Fin, Trans and congruence for rewriting
- [x] Restate the results in Statements/Peirce.lean, audited, with the README and a changelog fragment
- [ ] Derive slide and snake from Fig. 9 (Lemmas E.2 to E.6), which are axioms here, and the laws of select from the comonoid and the symmetry
- [ ] A homomorphism of comonoids is a map (Prop. C.3), the converse of IsMap.seq_copy and IsMap.seq_discard
