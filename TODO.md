> gottfried-wilhelm, review of 23 December 2026:
>
> 1. the four `_as_printed` refutations are headline of PR + README, but `Audit.lean` only audits `DisCoLean.Statements.*`. so nobody checks they are sorry-free / axiom-clean. restate them (with `S_split`, `gauss_integrals`) in `Statements/HileyMoyal.lean`, one theorem `as_printed` is enough.
> 2. `wigner_negative` restates realness only for one ψ at (0, 0); table says "real". restate `wigner_im` for all ψ p x.
> 3. `N_sq_as_printed` docstring claims "no width gives the printed exponent", not proved. prove or drop the sentence.
> 4. nit: same `deg` induction twice (L541, L563). one lemma `totalDegree_pderiv_iterate`, never repeat.

- [WIP] @T-01a2a3dc-ec70-726e-a550-8b5f4c1b400b-2026-12-23 19:50 Restate the four refutations with their corrected forms as as_printed in Statements/HileyMoyal.lean
- [WIP] @T-01a2a3dc-ec70-726e-a550-8b5f4c1b400b-2026-12-23 19:50 Restate wigner_im for every ψ, p and x
- [WIP] @T-01a2a3dc-ec70-726e-a550-8b5f4c1b400b-2026-12-23 19:50 Drop the unproved sentence about Gaussian widths from N_sq_as_printed
- [WIP] @T-01a2a3dc-ec70-726e-a550-8b5f4c1b400b-2026-12-23 19:50 Pull out totalDegree_pderiv_iterate and use it twice
