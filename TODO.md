Part of the discopy.photonic reorganisation. Plan and context: https://ampcode.com/artifacts/photonic-reorganisation-decisions-9f6577b9-4efc-44d9-a2c8-ea95cf4b42f9 (review thread T-645c92d8-3550-4889-bf50-8c007fbf5dbf). Other threads are refactoring photonic in parallel, so keep changes minimal and local.

Your task, the cleanup: remove commented-out methods at `channel.py:1603` and `qubits.py:575-595`; remove untested `Diagram.to_tket` (pragma: no cover) if unused; remove empty `ControlDiagram` and `ClassicalDiagram`; deal with `tensor_2_amplitudes`, `filter_occupation_numbers`, `calculate_num_creations_selections` (used by tests only: move into tests or delete with their tests); drop the five photonic entries in the vulture whitelist once they're no longer needed. Don't touch `compiler/`. Keep tests passing. Do the work yourself, don't create other threads. Reply to thread T-01a261ce-491e-7266-a470-57f098a72037 when done or blocked.

- [ ] remove the commented-out methods of `channel.py` and `qubits.py`
- [ ] remove `channel.Diagram.to_tket`
- [ ] remove `ControlDiagram` and `ClassicalDiagram`
- [ ] move the test-only helpers of `utils/misc.py` into the tests
- [ ] drop the photonic vulture whitelist entries that are no longer needed
