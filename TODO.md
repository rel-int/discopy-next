> every DisCoPy object should have a `to_lean` method (types, boxes, diagrams, functors, laws, rewrite steps and rewrites), and the DisCoLean documentation should be checked that way. Doc examples are compiled with `to_lean` and checked by Lean, so the docs and the Lean side cannot drift apart.
>
> **A context argument:** `to_lean` takes an optional context, so that the end user gets a complete Lean file. [Corrected:] Without a context, `to_lean` returns the whole Lean file: imports, `variable` declarations and the term. The context is a dict from arbitrary DisCoPy objects (types, boxes, diagrams and so on) to Lean identifiers that are already declared. Objects found in it are referred to by their identifier, and nothing is imported or declared again for them; only what is missing from the context gets declared.
>
> **Implement it as a DisCoPy functor:** `to_lean` should be a `Functor` from each diagram category into a category of Lean terms, so it's defined once on generators and extends by composition and tensor, rather than written by hand per class. Alexis wants the same for the other exports: JSON (`to_tree` and `dumps`/`loads`) and `str` printing. Find out how far each can be a functor today, do `to_lean` first, and say what the JSON and `str` versions would take.

(Alexis, relayed from Amp thread T-01a26643-8f2d-7224-b7e1-6558e06c121d.)

> yes to `str` as a functor next. For JSON, he doesn't want the format to change: the current output can be a functor too. Make `to_tree` a functor into a category whose arrows are today's JSON (domain, codomain and the list of layer trees), where composition concatenates the layer lists and tensor does what DisCoPy's own tensor does on layers (whisker the first by the second's domain, then the second by the first's codomain, and concatenate). Generators go to one-layer lists. Then old dumps read as before and `loads` stays the parser. Do `str` first, then JSON, and check both against the existing doctests and dumps.

- [x] list what compiles to Lean today and what does not
- [x] `lean.Expr`, the category of Lean terms, and the functor of `to_lean` defined on generators
- [x] `to_lean(context=None)` on `cat.Ob`, `cat.Arrow`, `cat.Functor`, `testable.Axiom`; steps and rewrites through `cat.Arrow`
- [x] `discolean/test_docs.py`, run by the `lean` workflow
- [ ] the levels above monoidal (braided, symmetric, ...) once `discopy.lean` compiles their structures
- [x] `str` as a functor, `export.TEXT` into `export.Text`, its layers as generators
- [ ] `to_tree` as a functor into today's JSON, `loads` unchanged
- [ ] retarget to `main` once #1015 merges
