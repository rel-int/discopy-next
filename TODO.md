> `exclusive=True` no longer excludes a node exactly at `x` when `start` is supplied: the boundary falls through to `t == 1` and receives the full shift. Preserve the exclusive boundary before applying the interpolation.

- [x] Keep the excluded boundary fixed and check both sides of it.
