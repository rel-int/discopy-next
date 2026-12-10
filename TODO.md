> Extend `discolean` (`DisCoLean`) to cover `discopy.peirce` (`discopy/peirce/alpha.py` and `discopy/peirce/beta.py`, following Bonchi et al., arXiv:2401.07055):
>
> 1. Formalise the translation back and forth between `discopy.peirce` diagrams and `discopy.peirce` formulae (and prove their round-trip / semantic equivalence).
> 2. Formalise the translation back and forth between the DisCoPy definition of formulae and Mathlib's first-order logic formulae (`FirstOrder.Language`, Mathlib v4.35.0).
> 3. Formalise the completeness theorem of Bonchi et al. (arXiv:2401.07055) on top of these translations, with audited statements in `DisCoLean/Statements/` (no `sorry` or extra axioms).
>
> Do the work directly in this thread without spawning child threads.

- [WIP] @T-3110e0ef-2026-12-10 10:32 Model the beta diagrams of discopy.peirce (one sort, the generators of discopy.peirce.beta: boxes, spiders, swaps, cuts, composition, tensor) and their relational semantics, region colour included
- [WIP] @T-3110e0ef-2026-12-10 10:32 Model the first-order formulae of discopy.peirce.beta (Top, Bottom, Not, And, Or, Implies, Iff, Eq, Forall, Exists, atoms) and their semantics
- [WIP] @T-3110e0ef-2026-12-10 10:32 Translate beta diagrams to formulae (to_formula) and formulae to diagrams (to_diagram), and prove both preserve the semantics, so that each round trip is the identity up to semantics
- [ ] Model alpha diagrams and propositional formulae as discopy.peirce.alpha computes them, prove to_diagram(to_formula d) = d for a white diagram and the semantic equivalences
- [ ] Translate formulae to and from Mathlib's FirstOrder.Language.BoundedFormula, prove Realize agrees both ways and that Mathlib -> DisCoPy -> Mathlib is the identity
- [ ] State the axioms of NPR (Fig. 9 of Bonchi et al.) as syntactic inclusion and prove soundness (Prop. 6.7)
- [ ] Prove completeness (Theorem 3.2 of Bonchi et al.) on top of the translations
- [ ] Restate the definitions and theorems in DisCoLean/Statements/Peirce.lean, audited with no sorry or extra axiom
- [ ] Document it in discolean/README.md and CONTRIBUTING.md, and run the lean workflow on discopy/peirce changes
