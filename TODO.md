> gottfried-wilhelm, review of 23 December 2026:
>
> blocking: docs still say more than `moyal_iso` proves. the iso lands in the abstract quotient `RingQuot (Rel c)` of #1432, not von Neumann's operator algebra.
>
> 1. HileyMoyal.lean: "main claim ... isomorphic to the operator algebra ... is proved": say polynomial counterpart, onto the abstract Heisenberg algebra.
> 2. changelog: "the main claim of Hiley's paper": "the polynomial counterpart of the main claim".
> 3. README: "isomorphic to the operator algebra" -> to the Heisenberg algebra `[x̂, p̂] = iħ`; "a step towards it" -> "which the isomorphism rests on".
> 4. nit: `E_add_right`, `E_smul_right` are about `Assoc.E`, live in `HileyMoyalAssoc` next to it.

- [WIP] @T-01a2a3dc-ec70-726e-a550-8b5f4c1b400b-2026-12-23 20:47 Say polynomial counterpart, onto the abstract Heisenberg algebra, in HileyMoyal.lean
- [WIP] @T-01a2a3dc-ec70-726e-a550-8b5f4c1b400b-2026-12-23 20:47 Say the polynomial counterpart of the main claim in the changelog fragment
- [WIP] @T-01a2a3dc-ec70-726e-a550-8b5f4c1b400b-2026-12-23 20:47 Say isomorphic to the Heisenberg algebra and which the isomorphism rests on in the README
- [WIP] @T-01a2a3dc-ec70-726e-a550-8b5f4c1b400b-2026-12-23 20:47 Move E_add_right and E_smul_right next to E in HileyMoyalAssoc.lean
