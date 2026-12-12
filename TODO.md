> toumix, 2026-12-11, live through Puck (the brief rel-int/discopy-next#1135):
>
> > we can't get rid of U right? annoying the two arguments make it less amenable to topological moves
>
> toumix, 2026-12-12, live through Puck, relayed by Puck (T-01a261f1-6a5b-7263-99e2-07234fe499b0) for slice 3, "yes to both of these":
>
> > 1. Keep `Until` and `WeakUntil` as one-line functions over the same body, with `Least` and `Greatest`. Add property tests for how they relate: p W q == (p U q) | Forever(p), p U q == (p W q) & Eventually(q), and the negation duality ~(p U q) == ~q W (~p & ~q).
> > 2. Test whether `Greatest` is derivable from `Least` with cuts: νZ. φ(Z) == ~μZ. ~φ(~Z), where the inner negation substitutes ~Z for Z. Check it on lassos as a law. This is the Peircean move, one loop colour plus cuts, like the line of identity plus a double cut for ∀. Don't remove `Greatest` or turn it into sugar in this slice, because toumix wants to revisit the binder later. Report whether the law holds, and whether `Forever` built as a double cut around a `Least` loop matches the direct `Greatest` version.
>
> This branch is slice 3 of 5: **Derived operators.** `Forever`, `Eventually`, `Until`, `WeakUntil`; each agrees with its beta translation on every drawn model; the expansion laws (`p U q == q | (p & Next(p U q))`).

- [WIP] @T-aa2e1bc2-2026-12-12 14:41 `Forever`, `Eventually`, `Until` and `WeakUntil` as one-line functions over `Least` and `Greatest`, and their beta formulas over the relations `Reach` and `Between` of a lasso
- [WIP] @T-aa2e1bc2-2026-12-12 14:41 Laws: each operator agrees with its beta formula, the expansions of until and weak until, W by U and G, U by W and F, the negation duality
- [WIP] @T-aa2e1bc2-2026-12-12 14:42 `Loop.dual`, `~μZ. ~φ(~Z)` for `νZ. φ(Z)` and back, as laws on lassos, and `Forever` as a double cut around a `Least` loop
- [WIP] @T-aa2e1bc2-2026-12-12 14:42 Tests, `test/cat.py` if needed, a changelog fragment
