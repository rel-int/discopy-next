`discolean/DisCoLean/Peirce/Beta/Negation.lean`, on the way to completeness:
the cut is the complement. A relation is in the cut of another exactly when
their equality is false, `le_neg_iff`, so the predicates of a context are a
Boolean algebra, `conj_le_false_iff`, and a map is in the cut of a relation
exactly when it is not in the relation, `pair_neg_cups`
([next#1105](https://github.com/rel-int/discopy-next/pull/1105)).
