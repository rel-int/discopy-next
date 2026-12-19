> toumix on #1264 (now merged): "a term takes its category from its boxes" sounds clunky. Make the category an explicit NamedGeneric argument of the relational machine terms (e.g. TermBase[C]), so a term's category is declared, not inferred from its boxes or its variables' types. Do it in a new PR from main, follow how other NamedGeneric classes (Hypergraph[C], CMap[C], Int(C)) carry theirs, and list any new public name in one comment for toumix's confirmation.

- [x] `frobenius.TermBase[category]`, a `TestableGeneric` like `Hypergraph[C]`, and `Machine[category]` building `Hypergraph[C]`: evaluation reads the category of the term only
- [x] No inference (toumix, 12-18: "terms should always have a subscript"): `category_of` removed, a term builds terms of its own category, `Diagram.to_term` passes `TermBase[diagram.ar]`
- [x] `relational_compilation` reads `frobenius.TermBase[cls.arrow]`
- [x] ADR 2026-12-18, the 2026-12-03 record restored as accepted, changelog fragments
- [ ] toumix confirms the names `TermBase[category]` and `Machine[category]` (one comment on the PR)
