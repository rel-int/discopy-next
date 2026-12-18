# TODO

> In rel-int/discopy-next (main includes merged #1154, 7f9cfa031), Toumix calls this a hierarchy bug. Currently rig.CMonCategory and DaggerCategory are siblings under abc.Category in Python, and likewise in discolean ABC.lean. cat.Arrow has zero and Sum but structure_of(cat.Arrow) is DaggerCategory, so Lean[cat.Arrow] and Lean[monoidal.Diagram] raise Unsupported for zero/add. Toumix's rule: every category comes with a designated wide dagger subcategory, so CMonCategory should have one too; DaggerCategory need not be monoid-enriched. Functors preserve designated daggers. Fix the hierarchy in both Python abc and ABC.lean so CMonCategory sits under the dagger-carrying base, and make the free categories that have sums (cat.Arrow, monoidal.Diagram, etc.) report additive structure so Lean exports emit zero/add. Keep DaggerCategory free of enrichment. Check the property matrix and both Lean entry points. Do the work yourself, open a PR, and reply here with the diff summary, tests and any naming decisions.

(relayed from Amp thread T-01a27a37-e23e-754a-8e48-c8178cc132cf)

- [x] `CMonCategory` extends `DaggerCategory` in `discopy.rig` and `ABC.lean`; rigs get a dagger
- [x] `CMonMonoidalCategory`, the join `monoidal.Diagram` compiles to, with a bilinear tensor
- [x] `cat.Arrow` and `monoidal.Diagram` enrolled; equations compare sums as multisets (`cat.termwise`)
- [x] strategies draw no sums (`plus`, `nil` inapplicable to the search): a sum under a trace has no hypergraph
- [x] `Hypergraph.__hash__` of names outside ASCII, found by the matrix
- [x] `to_lean` and `python -m discopy.lean` emit `zero` and `add`; `ABC.lean` regenerated
- [x] ADR and changelog fragments
- [x] unit suite and property matrix green on CI, `lean` workflow green
- [ ] toumix confirms the new public names (`CMonMonoidalCategory`, `rewrite.termwise`, `Rig.dagger`)
