> P2: `kraus.Compact.Ty` exposes the inherited non-diagonal lens type, so the compact Kraus API can construct `(A, B)` pairs that violate the diagonal restriction and then rejects them through `kraus.Compact.ob`. Bind the nested factory to the module-level diagonal `Ty` (or otherwise hide the inherited factory) so every compact Kraus type uses the same invariant.

- [WIP] @T-8a5dccc4-2026-12-16 18:18 Make Compact.Ty enforce the same diagonal restriction as Compact.ob.
