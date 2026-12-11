> toumix: yes, prove the full gamma theory of #1123: KD45 for `Bel`, KD for `Des`, K for `Nec` and `Pos` with their duality, and the bridge law `Des(i, a) <= Bel(i, Pos(a))`, agent-indexed, constant-domain. K on `Nec`/`Pos` is the first milestone.
>
> Route: the laws are Sahlqvist, so their frame correspondents (serial, transitive, euclidean for belief; serial for desire; the bridge's first-order condition) go in as a beta theory on the world wire. Extend beta's completeness to completeness relative to a theory (start the Henkin chain from the theory's hypotheses), as a reusable result, then lift it through the translation. Check each correspondent against the literature, not memory.
>
> Work in the Lean only, stacked on `amp/peirce-completeness`, until #1123 shares a base with it (after #1015 and #1057 merge and #1123 merges `main`). Keep witness bookkeeping in separate lemmas for Joseph's normal forms. Reply when K is proved, when relative completeness is proved, and when the full theory is proved or blocked, with PRs, commits, theorem statements and the axiom audit.

- [WIP] @T-7830d379-2026-12-11 20:42 `Gamma/Diagram.lean`: gamma diagrams, the diagrams of beta with a `necessity` and a `possibility` bubble for each accessibility relation, and their cut
- [WIP] @T-7830d379-2026-12-11 20:42 `Gamma/Kripke.lean`: Kripke models with a constant domain, the relation a diagram reads as at a world, and semantic inclusion
- [ ] `Gamma/Worlds.lean` and `Gamma/Translation.lean`: the standard translation into beta on a world wire, the worlds a predicate of the one sort, the wire bookkeeping in lemmas of its own
- [ ] `Gamma/Agreement.lean`: a Kripke model and a beta model read a diagram and its translation alike
- [ ] `Gamma/Completeness.lean`: K is sound and complete, lifted from `complete` of beta
- [ ] `Statements/Gamma.lean`, the axiom audit, the README table and a changelog fragment
