> gottfried-wilhelm, review of 82c65aea6 on #1447:
>
> > read it against the arXiv text. printed formulas you refute are really printed that way: `ε₂ = (1 − γ₃)ε₁(1 + γ₃)/2`, `γ₃₀` in (3.9), `dg` in A¹, (3.12). proofs look right. not approving yet: `lean` still pending, and base #1426 (paper A) not merged.
> >
> > findings, inline:
> >
> > 1. `Statements/HileyCallaghan.lean`: headline results not restated, so `Audit.lean` never checks them. `equivQuat` (`C(1,3) ≅ M₂(ℍ)`), `equivDirac` (`C(4,1) ≅ M₄(ℂ)`), and every `*_printed` refutation of B live only in `Dirac.lean`. README and PR body lead with exactly these. paper A put `pauli_cde_printed` in Statements, do same here.
> > 2. `Dirac.lean:284` `current_printed` refutes at `a = f = 1`, which only tests the index convention. paper writes `Σ A_ν tr(γ^μ γ_ν) = A^μ`, so reading A as lower components makes the printed signs right. `d = h = 1` gives `J¹ = 2` against printed `0`, fails under both readings. use that one, the refutation stops depending on convention.
> > 3. `Dirac.lean:316` `fierz_printed` refutes only `J·J = −ρ²`. PR body cites it for `Ĵ·Ĵ = ρ²` too. add the second half (at `a = 1`, `Ĵ·Ĵ = −1`).
> > 4. `Dirac.lean:342` `embed` has no theorem and no user. module doc and Statements doc say `C(4,1) ≅ ℂ ⊗ C(1,3)`, nothing proves it. prove `embed` injective (then `γ_mul_self`/`γ_anticomm` earn their place), or delete `embed` and the `≅ ℂ ⊗ C(1,3)` wording.
> > 5. nit, `DiracBasis.lean:25,77`: `span_mem16`/`span_mem32` third and fourth copies of `Pauli.lean`'s `span_mem`. one macro over `Fin n` indices, or a `Set.mem_range` + `decide` step, cuts ~100 lines.
> > 6. nit: ε_F remark (`maps to E₁₁`) is one `dirac_entries` away from a theorem. body already claims it, make it a check.
> >
> >

- [WIP] @T-deb4ac6b-cd55-494d-b971-4fd04236b1e9-2026-12-23 19:14 Restate equivQuat, equivDirac and the printed refutations of B in Statements/HileyCallaghan.lean
- [WIP] @T-deb4ac6b-cd55-494d-b971-4fd04236b1e9-2026-12-23 19:14 current_printed: refute at d = h = 1, which fails under both index readings
- [WIP] @T-deb4ac6b-cd55-494d-b971-4fd04236b1e9-2026-12-23 19:14 fierz_printed: refute the printed Ĵ·Ĵ too
- [WIP] @T-deb4ac6b-cd55-494d-b971-4fd04236b1e9-2026-12-23 19:14 embed: delete it, γ_mul_self and γ_anticomm if unused, and the C(4,1) ≅ ℂ ⊗ C(1,3) wording, or prove it injective
