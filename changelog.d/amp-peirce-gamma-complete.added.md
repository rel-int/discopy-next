The laws of Peirce's gamma graphs are complete in `discolean/`: what holds at
every world of every Kripke model with a constant domain, possibly empty, is
derivable from the laws of K, `complete` in `Gamma/Completeness.lean`, i.e.
quantified modal logic K with many modalities, the Barcan formula and its
converse, for any signature. The proof is a canonical model,
`Gamma/Canonical.lean`, whose worlds are the theories on the same variables
with the same equality, built by `Beta/Saturation.lean`, the Henkin
construction of beta on given variables and for any calculus that extends
NPR ([next#1141](https://github.com/rel-int/discopy-next/pull/1141)).
