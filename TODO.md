> Last round of the discopy.photonic reorganisation in rel-int/discopy-next. The plan is in https://ampcode.com/artifacts/photonic-reorganisation-decisions-9f6577b9-4efc-44d9-a2c8-ea95cf4b42f9, and Giovanni approved its recommendations. Rulings: licence 1(a), so imports only go photonic → discopy and any shared code is written new on the BSD side; scope 2(a), reorganise inside the package. Main now has decisions 4(a), 5(a), 6(a), 7(a), 8(a), 10(a), 10(b) and the cleanup.
>
> Do these three items in order, one PR each, following discopy-next's rules:
> 1. Item 3(a), layers: fix the imports that go the wrong way (#235) so the layers are core → channel → the rest. Move converters to the classes they build, move backends out of `core`, and dissolve `utils.misc` into its callers. Remove `utils.misc.explode_channel`, which only tests use now. Re-measure the 38 function-level imports first, since several earlier PRs removed some of them.
> 2. Item 9(b), names: fix the clashes (`classical.Bit` as a state against `Bit` as a type; core `bit` as a qubit space against `channel.bit` as a classical bit). Turn the six classes whose `__new__` returns a plain Diagram into functions. Make the private names that are part of the API public, and remove the optyx leftovers such as `Ty.from_optyx`. Fold photonic `zx.ZBox` into `quantum.zx.ZBox` (#1032).
> 3. Item 12(a), tests and docs: make `test/photonic` mirror the modules, keep one tutorial as an executed notebook, and cut module docstrings down to a definition and an example. Leave `docs/notebooks/photonic/feedback-power/` alone; it is in PR #1089 under Giovanni's review.
>
> Leave `compiler/` alone. Keep public behaviour unchanged except for the renames, and list every rename in the changelog. Do the work yourself and don't create other threads. Reply to thread T-01a261ce-491e-7266-a470-57f098a72037 after each PR merges, or when blocked.

- [WIP] @T-68efc6ee-2026-12-11 13:49 Item 9(b), step 2 of 3: list every clash, private API name, optyx leftover and class whose __new__ returns a plain Diagram, with the rename for each, in the PR
- [ ] clashes: classical.Bit (a state) against core Bit (a type); core bit (the space of a qubit's Kraus map) against channel.bit (a classical bit)
- [ ] the six classes whose __new__ returns a plain Diagram become functions (modes.ZMeasurementDR, XMeasurementDR, FusionTypeI, FusionTypeII, qubits.Circuit, classical.BitControlledGate)
- [ ] private names that are part of the API become public; optyx leftovers (Ty.from_optyx, _to_optyx_*) go
- [ ] fold photonic core.zx.ZBox into quantum.zx.ZBox (#1032)
- [ ] changelog fragments listing every rename, docs and notebooks updated, next-checks, photonic tests, doctests and the property matrix
