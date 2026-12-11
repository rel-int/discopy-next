> cubic-dev-ai review 6294250468 on fa5279f9:
>
> > 1. discopy/photonic/contextuality.py:293 [P2] `MessagePassingScenario` crashes with `KeyError` for a codomain wire that comes directly from the map boundary, because `CMap.owners` contains only box ports. Reject straight codomain wires with a clear `ValueError` or handle them before indexing.
> >
> > 2. discopy/photonic/interaction.py:210 [P2] `from_wires` indexes `boxes[box]` before validating the box index, so malformed references can silently use the last box or raise `IndexError` instead of the expected input-validation error. Validate `box` first, matching `cmap.CMap.from_wiring`.
> >
> > 3. discopy/photonic/interaction.py:202 [P2] `from_wires` consumes `inputs` and `outputs` while computing `dom` and `cod`, then iterates them again to build edges. Generator arguments therefore lose their boundary wires; materialize both iterables before the first pass.

- [WIP] @T-01a262af-2026-12-11 06:45 contextuality.py:293 reject a codomain wire no box writes with a ValueError
- [WIP] @T-01a262af-2026-12-11 06:45 interaction.py:210 validate the box index in from_wires
- [WIP] @T-01a262af-2026-12-11 06:45 interaction.py:202 materialise inputs and outputs in from_wires
- [WIP] @T-01a262af-2026-12-11 06:45 interaction.py:159 keep Ty in __all__
- [WIP] @T-01a262af-2026-12-11 06:46 interaction.py:203 validate inputs and outputs of from_wires like its wires
