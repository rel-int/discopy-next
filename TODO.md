> Part of the discopy.photonic reorganisation. Plan and context: https://ampcode.com/artifacts/photonic-reorganisation-decisions-9f6577b9-4efc-44d9-a2c8-ea95cf4b42f9 (review thread T-645c92d8-3550-4889-bf50-8c007fbf5dbf). Rulings: licence 1(a), so imports only go photonic → discopy and any shared code is written new on the BSD side; scope 2(a), reorganise inside the package with `double` as a functor into quantum.channel.Channel as the later target. Other threads are working in parallel on other files, so stay inside your files.
>
> Your task, decision 5(a): make the photonic ZX converters go through `quantum.zx` only. Photonic keeps its spiders as boxes with a truncation, plus one functor from `quantum.zx.Diagram`; remove the forked from_pyzx/to_pyzx/make_wires_adjacent and the gate-by-gate rebuild in `QubitChannel.from_discopy` (#270, #1032). Files: `core/zx.py`, `qubits.py`. Keep semantics, keep tests passing. Do the work yourself, don't create other threads. Reply to thread T-01a261ce-491e-7266-a470-57f098a72037 when done or blocked.

- [x] quantum.zx gains ZBox and the gates photonic rebuilt by hand (Ry, U1, CY, controlled Ry, gate daggers)
- [x] photonic core/zx.py: ZXDiagram and its forked pyzx converters go, diagram2zx into quantum.zx
- [x] photonic qubits.py: from_discopy and the pyzx path go through quantum.zx and the functor zx2qubits
- [x] Merge main (#1075, #1077) and run the suite
