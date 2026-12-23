# TODO

> implement the back and forth between our staircase representation and their decomposition in terms of above, below and pinwheels then ask the discolean space to take care of proving its correctness formally

> let's do it axiom-driven and define an abc StaircaseCategory such that our construction is the free such category on a given double category or on an arbitrary staircase signature, then prove the free-forgetful adjunction in lean

— toumix, 2026-12-23, relayed from the discopy-double Space

Lean proofs in `discolean/DisCoLean/Double/` of the statements about `abc.StaircaseCategory` (#1398):

- [x] 1. the nine laws are equivalent to a strict 2-category on P (`Staircase.lean`), `fit_whisker` is needed (counterexample) and `fit_identity` follows from the others
- [x] 2. U_dbl C satisfies the laws of `abc.DoubleCategory` (`StaircaseCat.dbl`, `DoubleCategory.lean`)
- [x] 3. F_sig ⊣ U_sig, with partial double diagrams modulo interchange as F_sig (`Monoidal.lean`)
- [x] 4. F_dbl ⊣ U_dbl (`FreeDbl.transpose_lift`, `FreeDbl.lift_transpose`, `FreeDouble.lean`)
- [x] naturality: identities and composition of the three kinds of morphism, U_sig and U_dbl on morphisms, the units, `transpose ψ = unit ≫ U ψ`, hence the universal units, F_sig and F_dbl as functors and both bijections natural (`Adjunction.lean`)
- [ ] 5. F_dbl(Free_dbl Σ) ≅ F_sig Σ for a signature of squares: needs the free double category Free_dbl Σ and Free_dbl ⊣ U_sq first, then the isomorphism follows from the three adjunctions by Yoneda
- [x] 6. every cell of F_sig Σ is built from boxes and identities by `then` with an offset (`decompose`)
- [x] 7. `eval(str(f)) == f` on the nose when every layer has one box (`raw_print`)
- [x] import `DisCoLean.Double` from `DisCoLean.lean`, restate the theorems in `Statements/`, add them to `Audit.lean` and the README
