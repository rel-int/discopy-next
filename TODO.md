# TODO

> let's do it axiom-driven and define an abc StaircaseCategory such that our construction is the free such category on a given double category or on an arbitrary staircase signature, then prove the free-forgetful adjunction in lean

— toumix, 2026-12-23, relayed from the discopy-double Space

Statement 5 of #1417: for a signature Σ of squares, F_dbl(Free_dbl Σ) ≅ F_sig Σ.

- [ ] signatures of squares, with sides as paths in two quivers, and U_sq from double categories
- [ ] Free_dbl Σ: double-category terms on the squares modulo the laws of `abc.DoubleCategory`, with lift, transpose and its universal unit
- [ ] Hom(Σ as a staircase signature, U_sig C) ≅ Hom(Σ, U_sq U_dbl C)
- [ ] the isomorphism F_dbl(Free_dbl Σ) ≅ F_sig Σ, restated in `Statements/Double.lean`
