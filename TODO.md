# Review round 1 of #1738 (cubic)

> 1. P2 changelog.d/next-1165.fixed.md: Scope the duality claim to the regular Sweedler module: `S² ≠ 1` does not make every representation’s left/right or double duals unequal, since the trivial counit representation is unchanged by the antipode.
> 2. P2 discopy/hopf.py: Using `is_close` inside `Representation.__eq__` makes equality operand-order dependent because `Array.is_close` is explicitly asymmetric. Keep approximate numerical comparison out of `__eq__` and use exact equality, or expose closeness as a separate predicate.
> 3. P2 discopy/hopf.py: The plain-`Dim` shortcut makes equality non-transitive: two same-space modules with different actions each equal `Dim`, but not each other. Remove cross-type equality or provide a separate underlying-space comparison instead, because sets and dictionaries can then behave inconsistently.
> 4. P3 discopy/messages.py: This diagnostic overstates the guarantee that a pivotal element exists, and “another map than” is unidiomatic. Qualify the pivotal-element statement and describe the condition as the antipode not squaring to the identity.

- [ ] 1. scope the changelog, docstring and message to "can fail", e.g. the regular module, not the trivial one
- [ ] 2. `Representation.__eq__` compares the contracted actions exactly, as `Matrix.__eq__` does
- [ ] 3. measure what relies on a module equalling a plain `Dim`; remove it if nothing does, else ask
- [ ] 4. `messages.HOPF_SELF_DUAL`: the antipode not squaring to the identity, a pivotal element when there is one
