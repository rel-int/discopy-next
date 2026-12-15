> P2: This paragraph now uses `feedback.closed.monoidal` for the level, but the skip and extend clauses still say `feedback.closed`. Rename those references to `feedback.closed.monoidal` so every level in the paragraph uses the same name. The added line also leaves a short ragged wrap that can be reflowed.
> P2: This sentence is wrong for the other traced levels. Only `discopy.traced.monoidal` binds the public name `TraceTerm`, so the fragment should name that module alone.
> P2: `feedback.monoidal.Nat` is missing even though the module documents and tests it as a public import. Import `Nat` explicitly from `discopy.monoidal` so `from discopy.feedback.monoidal import Nat` works.

- [WIP] @ffb15cf1-2026-12-15 13:50 Distinguish the closed feedback package from its planar level and verify generated imports.
