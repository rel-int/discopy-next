> "simplifying pivotal diagrams is a challenge if we want to minimise the number of cups and caps", then "ok let's implement this optimisation algorithm and prove it's correct with DisCoLean"

- [ ] Brute-force the open step: every wire reaches its lower bound at once (done in the thread before this branch, see the PR)
- [ ] rigid: split the yanking of snakes out of snake_removal, which then runs the interchange normal form
- [ ] pivotal: turns of each wire, the rotations that minimise the cups and caps, rotating boxes and straighten
- [ ] Tests: straighten against brute force, its steps are axioms, and every output has a colouring certificate
- [ ] DisCoLean: pivotal diagrams, the congruence of the free pivotal category and the colouring lower bound
- [ ] DisCoLean: Statements/Pivotal.lean and Audit.lean
- [ ] Docs, changelog fragment and the names to confirm on the PR
