> P2: `twist_sliding` is named like a step gerund, but no `TwistSliding` step exists; `abc.py` defines it only as an `Equation`. By this ADR's rule, a law with no step keeps its noun, so either add the step or name the law by its noun (e.g. `twist_naturality`) and make the ADR say so.
> P2: This fragment says the new laws are simply named, but `crossing`, `twisting`, `sliding_cap` and `sliding_cup` are renamed here, and the removals are not recorded. Say they are renamed with no alias, and note that `swap_sliding` is an alias of `braid_sliding`. The naming also departs from the gerund rule in `amp-law-rewrites.changed.2.md`, which this PR should either update or account for.

- [WIP] @T-641cfd2b-2026-12-16 22:05 Document the sliding law renames, alias and companion twist step
