> Part of the discopy.photonic reorganisation. Plan and context: https://ampcode.com/artifacts/photonic-reorganisation-decisions-9f6577b9-4efc-44d9-a2c8-ea95cf4b42f9 (review thread T-645c92d8-3550-4889-bf50-8c007fbf5dbf). Rulings: licence 1(a), imports only go photonic → discopy, shared code written new on the BSD side; scope 2(a). Other threads are working in parallel on other files, so stay inside yours.
>
> Your task, decision 10(a): make `photonic.interaction.CMap` become `discopy.cmap.CMap[channel.Diagram]`, with `protocol`, `unroll`, `fix`, instead of its own class and `Box`. File: `interaction.py`. Keep tests passing. Do the work yourself, don't create other threads. Reply to thread T-01a261ce-491e-7266-a470-57f098a72037 when done or blocked.

- [WIP] @T-01a262af-2026-12-11 01:52 photonic.interaction.CMap subclasses cmap.CMap[channel.Diagram] with protocol, unroll and fix; interaction.Box removed
- [WIP] @T-01a262af-2026-12-11 01:52 port contextuality.MessagePassingScenario, its tests and notebook to the new CMap
- [WIP] @T-01a262af-2026-12-11 01:53 changelog fragment
