> Write `abc.DoubleCategory` and its axioms in rel-int/discopy-next, for toumix (@user_01M60ZNDDTYM6A278J514WBXK5), who wants double categories implemented in DisCoPy.
>
> This is the second roadmap item of https://github.com/rel-int/discopy-next/issues/1297: "`abc.DoubleCategory`, its axioms, with the coloured strategy for `Ty` that the property matrix needs to check them". Read that brief in full first, since its "Decided" list holds toumix's rulings. He ruled "axioms first" on 2026-12-21: they come before the examples. On 2026-12-22 he ruled that the drawing is a double functor into a double category of drawings typed by `abc.DoubleCategory`, so the drawing waits on this work.
>
> Build on the branch `amp/double` of draft pull request https://github.com/rel-int/discopy-next/pull/1296 (at bf7e26a), which adds `discopy.double.monoidal`. It is not merged. The thread https://ampcode.com/threads/T-e60427ae-d8ed-4595-8521-d09f78cb7b53 owns that branch, so stack your work on it and message that thread if something in it has to change.
>
> The drawing itself and the double category of drawings are out of scope here: toumix has not yet settled open point 13 of the brief, which says what that category is. Keep the interface general enough that drawings could be an instance, and tell him if an axiom would rule that out.
>
> toumix confirms new public names before a merge. Unconfirmed names do not block the work. Present them to him in a table with these columns: name with types, what it does, why it's needed. Ask him one question at a time, each with a recommended default.

(from the Amp thread that started this work, not typed by toumix)

- [x] `abc.DoubleCategory`: its rules and its axioms
- [x] sequents whose variables depend on earlier ones, e.g. `X: Hom[C0, A, B]`, and the premise `Square`
- [x] the coloured strategy of `double.monoidal.Ty` and the strategy of its squares, with `Diagram` in the property matrix
- [ ] tests, a pinwheel in the corpus, docs, `ABC.lean`, a changelog fragment
- [ ] run the gates of "Run the unit tests" with next-checks
- [ ] @toumix confirms the new public names
