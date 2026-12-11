`discolean/DisCoLean/Peirce/Beta/NPR.lean` states the linear Frobenius laws,
`linear_frobenius_black_white` and `linear_frobenius_white_black`, on `n` wires, as
Definition 6.1 of the paper states them for every object. They are axioms there, not
derived from the laws of one wire
([next#1100](https://github.com/rel-int/discopy-next/issues/1100)), which are now the
case `n = 1`, `linear_frobenius_black_white_one` and `linear_frobenius_white_black_one`.
The cut of the wires of `n` wires is their black version, e.g. `Diagram.copies_neg`
([next#1098](https://github.com/rel-int/discopy-next/pull/1098)).
