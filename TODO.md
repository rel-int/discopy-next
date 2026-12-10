> Ruling from toumix (2026-12-10): `discopy.scalar` is renamed to `discopy.rig`, and its class `Scalar` to `Rig`.
>
> `discopy/scalar.py` came in with #815 (rigs and rings of scalars: `Boolean`, `Natural`, `Tropical`, `Viterbi`, `Integer`, `Real`, `Complex`). Note that #815's prompt had earlier renamed `discopy.rig` to `discopy.scalar`; this ruling reverses that. Rename the module, the class and every reference: imports, docs and autosummary, the ADR `docs/adr/2026-11-30-rigs-and-polynomial-functors.md`, tests, the property matrix and any Lean that names them. Record the ruling in the ADR.
>
> Two things to watch. The new `discopy.rig.Rig` subclasses `discopy.abc.Rig`, so pick an import style that keeps the two names unambiguous. `RingScalar` needs a name in line with the ruling; choose the natural one (for example `discopy.rig.Ring` subclassing `abc.Ring`) and say what you chose. Check open PRs and issues that mention `discopy.scalar` or `Scalar` from it, and note any that will conflict.
>
> Two more rulings from toumix, same PR:
>
> 1. No abstract class: move `Rig` and `Ring` (and `CMonCategory` if it only serves them, check its other uses first) out of `discopy.abc` into `discopy.rig`, so `discopy.rig.Rig` is the one class. This also removes the name clash with `abc.Rig`. Keep the laws and Lean generation working wherever they end up.
> 2. `Nat` and `Natural` look like duplicates: merge them into one. Find where `Nat` is defined and used (see also #1002, rig classes for `Dims` and `Nat`), pick the name that fits the repo's conventions, and say which you chose and why.

- [WIP] @T-50860444-2026-12-10 19:24 Rename discopy.scalar to discopy.rig, Scalar to Rig and RingScalar to Ring, with every reference
- [WIP] @T-50860444-2026-12-10 19:24 Move CMonCategory, Rig and Ring out of discopy.abc into discopy.rig, the laws and Lean generation with them
- [WIP] @T-50860444-2026-12-10 19:25 Record the rulings in the ADR
- [ ] Merge Nat and Natural, or ask: they differ on @
