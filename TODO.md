> P2: This fragment does not mention the migration risk the PR description calls out. Serialized diagrams or code importing `TraceTerm` or planar names from the package root will break. Add a sentence stating that root imports and serialized references must move to the monoidal modules.
> P3: The Decision reads as if feedback levels have no trace term, but `U.trace` still builds one there as the private `_TraceTerm`. Say that the public name `TraceTerm` exists only at traced levels, and that feedback levels build `_TraceTerm` through `U.trace`. This matches the changelog and the 2026-12-01 ADR.
> P3: This leaves the ADR marked `Accepted` while appending a nonstandard supersession note. Replace the existing status with the prescribed `Superseded by [Monoidal levels have their own modules](2026-12-15-monoidal-levels.md).` form.

- [WIP] @ffb15cf1-2026-12-15 13:43 Clarify migration, trace binders and supersession in the changelog and decision records.
