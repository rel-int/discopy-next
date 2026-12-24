> Review round: gottfried-wilhelm's changes requested on head `44efc7deb`,
> https://github.com/rel-int/discopy-next/pull/1099#pullrequestreview-6483233939
>
> 1. bubble into a codomain with its own `bubble` is dead: `docs/notebooks/examples.md`, cell "First-order logic with diagrams", `KeyError: __main__.Cut(...)` from `ar_map=lambda f: model[f]`; `higher-order-discocat.md` uses same idiom. fix: send bubble to cod's bubble on images of args like main, or port the two notebooks in this PR and run `docs/export_notebooks.py --check examples higher-order-discocat`.
> 2. `hypergraph.Spider(2, 0, x)` is no spider any more [...] breaks `peirce/temporal.py#L655`: `temporal.follow(Assertion.spiders(2, 0, x).boxes[0], {0})` gives `(set(), None)` on main, `AxiomError` on head.
> 3. composite of dict functors lost `eval(repr)`, tree and equality [...] factors as flat tuple so brackets don't matter. same for the lambda `delay_map` of a composite feedback functor: `(F >> G) == (F >> G)` is False.
> 4. `delay_map` says natural iso, code says γ⁻¹ = γ† [...] take γ⁻¹ given (pair), or check unitary and say "unitary" in docs, TypeError when cod has no dagger. dataflow too [...] require `γ.cod` delayed, or refuse `delay_map` on dataflow for now.
> 5. stream left feedback, mem only, silently goes right [...] fix: raise when `left` and not all of `dom, cod, mem`.
>
> non-blocking: PR description stale; `delay_map` errors are `AxiomError`; "one dispatch" still has `isinstance` in `hopf.py`, `closed/monoidal.py`, `copydiscard.py`; `check_keys` swallows every exception; `feedback.monoidal.Functor.then` docstring has no `Example` heading; size: slice the bubble change and `delay_map`.

- [WIP] @T-7ddb53ef-2026-12-24 02:00 Port the two notebooks: a cut maps through `ar_map` to the negation of the image of its arg, as the bubble of a generator indexed by its args does by design (the ADR)
- [WIP] @T-7ddb53ef-2026-12-24 02:00 `temporal.follow` reads a cup or a cap as the spider with two legs it is, keeping `Spider(2, 0, x) == Cup(x, x)` (next#1248)
- [WIP] @T-7ddb53ef-2026-12-24 02:00 `cat.Composite` is the flat tuple of its factors, with a `repr` that evaluates, a tree and equality whatever the brackets; the composite `delay_map` too
- [WIP] @T-7ddb53ef-2026-12-24 02:00 Each component of a `delay_map` is unitary and needs a dagger; a dataflow functor takes no `delay_map`
- [WIP] @T-7ddb53ef-2026-12-24 02:00 A left stream feedback raises unless `dom`, `cod` and `mem` are all given
- [WIP] @T-7ddb53ef-2026-12-24 02:00 Rewrite the PR description to what the head does
- [WIP] @T-7ddb53ef-2026-12-24 02:00 Add the `Example` heading to `feedback.monoidal.Functor.then`
