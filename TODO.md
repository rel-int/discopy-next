> P2: `Crossing.frame` now sends every single-wire pivotal box to `simulation`, which imports `osqp`. `osqp` is only in the optional `optimiser` extra, so installs without it now fail where `Drawing.slide` used to work. Keep the `slide` path as a fallback when `osqp` is missing, or restrict the dispatch to callers that asked for the simulation.
> P2: Renaming the public `braided.Slide` class without an alias breaks existing imports and serialized representations. Keep `Slide` as a backwards-compatible alias or deprecate it before removing it.
> P2: `simulate(step, states=0)` crashes while building the path because this loop divides by zero. Reject non-positive `states` before the loop with a clear `ValueError`.
> P3: The stated tolerance is inaccurate: points are compared after rounding to hundredths, so a move smaller than a hundredth can still change the baked code and fail the check. Reword to describe the rounding, not a movement threshold.
> P3: This rename is incomplete: the ADR still describes `braided.Crossing` as `Slide` in two other places, even though `braided.Slide` no longer exists. Rename those remaining references so the decision record consistently points to the current API.

- [WIP] @T-8ee4caad-2026-12-15 20:12 Check crossing dependencies and rename, validate simulation states, correct the docs and cover the boundary cases
