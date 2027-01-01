# hopf: Intertwiner[H] is not strictly pivotal when S² ≠ 1, and a module compares by its dimension

> **B** smaller first step: `Representation.__eq__` compares the action too, and `Intertwiner` declares `self_dual` failing for `S² ≠ 1`. the matrix then tells the truth and `hopf.Functor` keeps its branch. A can follow

- [ ] `Representation.__eq__` and `__hash__` compare the action too
- [ ] `Intertwiner` declares the `self_dual` law failing when S² ≠ 1
- [ ] nothing else in hopf, its tests, doctests and proptest cells breaks
- [ ] regression test from the issue's snippet
- [ ] `changelog.d/next-1165.fixed.md`
