> Lift DisCoPy to higher dimensions by axiomatising rewrites of rewrites. toumix approved this direction live on 2026-12-10; it serves the tool paper (roadmap item 2) and extends the launch line "free 3-categories with rewrites of coloured diagrams".
>
> The goal: `Rewrite[C]` in `discopy.rewrite` becomes a construction that iterates, so `Rewrite[Rewrite[Diagram]]` and beyond are full citizens. The result is a free n-sesquicategory (n-precategory in Forest and Mimram's terms): composition and whiskering strict, no interchange law in any dimension, interchangers as generating cells one dimension up, as they already are at dimension 3. The laws belong in `discopy.abc` and `testable`, so they are property tested and exported to Lean like every other level.
>
> What a read-only probe found on `origin/main` on 12-04 (re-check it, main has moved):
> - Works unchanged: `Rewrite[Rewrite[Diagram]]` builds. A `Step` between two parallel rewrites builds (the Eckmann–Hilton pair of interchangers of two scalars), with its vertical composite and its dagger.
> - Breaks: whiskering, tensor, a 4-cell inside a context, and animation.
> - Cause: `rewrite.Layer` assumes its context is a monoidal diagram. `fill` goes through `context.Functor`, `whisker` uses `@` and `>>` on diagrams, and `locate`, `commute` and `merge` assume one box per layer.
> - Suggested shape: a hole substitution on `Rewrite`, and `Layer` dispatching on the dimension of its context. The probe sized the 4-cell step at one PR of 200 to 300 lines plus tests.
>
> Start at dimension 4, with the Eckmann–Hilton pair as the first test, and write the construction so the same code gives dimension n. Composition, whiskering by cells of every lower dimension, tensor and serialisation are in scope. Out of scope: drawing and animation of 4-cells, canonical foliation, the Gray axioms as equalities, and confluence witnesses by Squier. If the design forces a choice the code cannot settle, such as how the n-dimensional laws are named and stated in `abc`, put that one question to toumix with your recommended default instead of picking silently.
>
> Context to read first: the rewrites ADR of 2026-11-25; #706 (`discopy.rewrite`), #860 (`Rewrite.foliation`), #878 (`locations`, which makes interchange partial), #863 (open: interchanging layers with several boxes), #971 and #972 (Peirce rules as 3-cells, a `Step.subs` bug). The literature check, with Forest–Mimram's n-prepolygraphs, Araújo's n-sesquicategories and homotopy.io as implementation precedent, is §5–6 of https://ampcode.com/artifacts/plumbing-generators-literature-on-the-free-x-category-as-str-658f58fa-d1fc-4eac-9a3a-ed09d105a5a1. No issue tracks this work yet, so open one.
>
> Do the work yourself in this thread.

Relayed by Amp thread T-01a26088-4411-7096-b269-a1f01b62ca5f, on toumix's live approval of 2026-12-10. Tracked by #1043.

- [x] A substitution on `Rewrite`, each step replaced by a rewrite parallel to it, and `Layer.fill` through it when the context is a rewrite
- [x] Whiskering by cells of every lower dimension, tensor, bubble and dagger of a rewrite of rewrites, by recursion on the context
- [x] Tests: the Eckmann–Hilton pair as a 4-cell, in a context, whiskered and tensored; a 5-cell from the same code
- [x] Trees of layers and steps, in every dimension (#856)
- [x] The laws of an n-sesquicategory in `discopy.abc` and `testable`, property tested and exported to Lean: one question to toumix on their names and statement, with a default
- [x] The ADR, the changelog fragment and the module docstring
- [ ] Every check of CONTRIBUTING.md's Run the unit tests
- [WIP] @T-01a2608b-2026-12-10 17:54 toumix's ruling on whiskering: `MonoidalCategory` a `Precategory`, `whisker(left=, right=)` at every level, the classmethod `whisker(other)` inlined into `@`, `ABC.lean` regenerated
