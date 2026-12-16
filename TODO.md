> Fix rel-int/discopy-next #1198 on main, independently of the Peirce beta stack #1197 that it blocks. Reproduce the reduced and original property failures, establish the correct semantics for merging then discarding versus separate discards, and test the fix without weakening the law. If a design decision is needed, report it. Coordinate with the sweep T-8ee4caad-a432-4ce1-9a0b-ad319c2eb746 when the fix is available, and reply here with evidence and outcome. Do the work yourself without spawning threads.

- [ ] Reproduce both failures and fix the biproduct round trip with a regression test.
