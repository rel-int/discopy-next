`discolean/DisCoLean/Peirce/Beta/Cut.lean`, on the way to completeness: the
cut case of the converse law. A map moves from before a cut to the other side
by residuation, `IsMap.le_comp_neg_iff`, so that a cut keeps the law,
`Converse.neg`, and every diagram has it, `converse_of_equality`, once
equality is irreflexive and decided, `Irreflexive` and `Decided`, two laws
still to derive ([next#1103](https://github.com/rel-int/discopy-next/pull/1103)).
