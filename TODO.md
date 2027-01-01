Fix #1051, "A ZBox with amplitudes given by a function is unhashable, so a functor of dictionaries cannot map it", with the default option A of the 2026-12-28 ask, which got no word in 48 h:

> - **A** `__hash__` returns `hash(self.conj)`: coarse, every function-amplitude `ZBox` of one shape collides, but equal on equal values and deterministic. the docstring says why

- [ ] the fix: `IndexableAmplitudes.__hash__` returns `hash(self.conj)`, its docstring giving the reason for the coarse hash
- [ ] the test: `hash(box)`, `{box: box}` and two equal boxes hashing equal, in `test/photonic/test_zw.py`
- [ ] the fragment: `changelog.d/next-1051.fixed.md`
