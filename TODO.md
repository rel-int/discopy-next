> toumix's rulings:
>
> 1. Yes: the two linear Frobenius laws (`linear_frobenius_black_white`, `linear_frobenius_white_black`) are axioms on `n` wires, as in Def. 6.1 of the paper and `beta.NPR`. Take #1098 out of draft and carry on.
> 2. File an issue to investigate whether the `n`-wire laws can be derived from one wire. toumix's hunch: "we need some sort of two-coloured spider fusion", i.e. a fusion law between white and black spiders that would give the missing distribution `w ⊗ (wb ⅋ X) ≲ (w ⊗ wb) ⅋ X`. Put that hunch in the issue along with what you already tried and that you found no countermodel. It doesn't block completeness.
> 3. Make `box_unit` an axiom on boxes only, as the paper states it, and derive it for every diagram by induction. #1064 uses it on arbitrary diagrams (residuation, `Derives.op`), so derive the diagram version first and point those uses at the lemma. Add it as a box on #1069 and do it where it fits in the stack.
>
> Reply here when #1098 is out of draft with the issue number, when `box_unit` is box-only, and when completeness is proved or blocked.

- [WIP] @T-19385355-2026-12-11 17:57 ruling 3: `box_unit` and `converse_unit` are axioms of a box only in NPR.lean, the four of Fig. 6 of arXiv:2505.05306, and still sound
- [ ] `box_unit` of every diagram is a lemma of Derived.lean, by induction on the diagram, and every use points at it
- [ ] docs, Statements/Peirce.lean, README, changelog fragment
