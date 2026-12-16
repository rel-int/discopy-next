> `exclusive=True` no longer excludes a node exactly at `x` when `start` is supplied: the boundary falls through to `t == 1` and receives the full shift. Preserve the exclusive boundary before applying the interpolation.

- [WIP] @T-01471341-f9ad-41dc-9f25-39a2dd5d52df-2026-12-16 00:06 Keep the excluded boundary fixed and check both sides of it.
