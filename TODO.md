> every DisCoPy object should have a `to_lean` method (types, boxes, diagrams, functors, laws, rewrite steps and rewrites), and the DisCoLean documentation should be checked that way. Doc examples are compiled with `to_lean` and checked by Lean, so the docs and the Lean side cannot drift apart.
>
> **A context argument:** `to_lean` takes an optional context, so that the end user gets a complete Lean file. [Corrected:] Without a context, `to_lean` returns the whole Lean file: imports, `variable` declarations and the term. The context is a dict from arbitrary DisCoPy objects (types, boxes, diagrams and so on) to Lean identifiers that are already declared. Objects found in it are referred to by their identifier, and nothing is imported or declared again for them; only what is missing from the context gets declared.
>
> **Implement it as a DisCoPy functor:** `to_lean` should be a `Functor` from each diagram category into a category of Lean terms, so it's defined once on generators and extends by composition and tensor, rather than written by hand per class. Alexis wants the same for the other exports: JSON (`to_tree` and `dumps`/`loads`) and `str` printing. Find out how far each can be a functor today, do `to_lean` first, and say what the JSON and `str` versions would take.

(Alexis, relayed from Amp thread T-01a26643-8f2d-7224-b7e1-6558e06c121d.)

> yes to `str` as a functor next. For JSON, he doesn't want the format to change: the current output can be a functor too. Make `to_tree` a functor into a category whose arrows are today's JSON (domain, codomain and the list of layer trees), where composition concatenates the layer lists and tensor does what DisCoPy's own tensor does on layers (whisker the first by the second's domain, then the second by the first's codomain, and concatenate). Generators go to one-layer lists. Then old dumps read as before and `loads` stays the parser. Do `str` first, then JSON, and check both against the existing doctests and dumps.

> Decision from Alexis on how rewrites compile to Lean: as data, not `Eq`. Rewrites go to terms of a Type-valued family `Rewrite f g` (the steps as generators, closed under composition, whiskering and dagger), and a rewrite of rewrites goes to an equality, or the next Type-valued level, between such terms. The aim is to prove that iterated rewrites form an n-precategory, which needs the types. `Eq` stays available by truncation: a map from `Rewrite f g` to `f = g` (or `Nonempty`), used when only the proposition is needed.
>
> build both, and prove them equivalent. `to_lean` itself emits rewrites indexed by layer lists, as close as possible to DisCoPy's own `Diagram`, so start there as planned. Also define `Rewrite` over the `Hom`s of an abstract `cat` from `ABC.lean`, with the casts proved from the laws, and prove the two equivalent: a map each way between rewrites over layer lists and rewrites over `cat` (through the evaluation of layer lists into `cat`), inverse up to the relevant equality. That equivalence is the coherence statement.


> Alexis's answers: 1. Yes, fix `whisker_unitality`: restate it on composable cells in Python's `discopy.abc` and regenerate `ABC.lean`. Coordinate with #1015's thread (T-32d3007d-85e4-4ede-ad22-b52bedf1cf7a) since it owns those laws, and add the change to the PR's table for Joseph. 2. The equivalence goes all the way through the architecture: prove it for every free category with extra structure, not just the free premonoidal one. That means each level of the hierarchy (monoidal, braided, symmetric, rigid, pivotal, balanced, ribbon, traced, compact, Markov, hypergraph and so on), each against its free `cat`. The forward map into any `cat` stays general. Braided and above don't compile in `ABC.lean` yet, so that has to be fixed along the way. Plan the order (which levels first, what's shared between them) and reply to thread T-01a26643-8f2d-7224-b7e1-6558e06c121d with the plan before the large changes.


- [x] list what compiles to Lean today and what does not
- [x] `lean.Expr`, the category of Lean terms, and the functor of `to_lean` defined on generators
- [x] `to_lean(context=None)` on `cat.Ob`, `cat.Arrow`, `cat.Functor`, `testable.Axiom`; steps and rewrites through `cat.Arrow`
- [x] `discolean/test_docs.py`, run by the `lean` workflow
- [x] the levels above monoidal (braided, symmetric, ...) once `discopy.lean` compiles their structures, filed as #1225
- [x] `str` as a functor, `export.TEXT` into `export.Text`, its layers as generators
- [x] `to_tree` as a functor into today's JSON, `loads` unchanged
- [x] retarget to `main` once #1015 merges
- [x] `DisCoLean/Monoidal/Rewrite.lean`: `Rewrite lv Step f g : Type` over layer lists, id, comp, whiskering, dagger, `toEq` and `Nonempty`, the next level with its context laws, the rewrites of layer lists a precategory with its laws
- [x] `whisker_unitality`: the Python law already presupposes composable cells; the untyped compile drops it, the typed one of `amp/discolean-architecture` states it on composable `Hom`s; in the PR's table for Joseph
- [x] every level a precategory with its laws, on the typed `Precategory`, by induction, filed as #1225
- [x] rewrites of rewrites in `to_lean`, as terms of `Level.next`, filed as #1225
- [x] `to_lean` emits a step as a generator and a rewrite as a path term
- [x] `Rewrite` over the `Hom`s of an abstract `cat`, casts from the laws: the map from layer lists exists for any `cat` by evaluation, the map back only for the free one, `(premonoidal S).toABC`, filed as #1225
- [x] the equivalence of the two, the coherence statement, filed as #1225
- [x] the PR says how it meets `Formal.coherence` on `amp/discolean-architecture`
- [x] the plan of the equivalence for every level, sent to T-01a26643 for Alexis
- [x] wait for `amp/discolean-architecture` to merge into `main` (Alexis's decision, option (ii)): no large change for step 2 before then; then merge `main` here and do the boxes below on its typed architecture, in order
  - it is draft #1163; its `Rewrite` is still changing in thread T-1bbc7c83-6b1e-4c31-b292-ffd36ddba52e, so combine with the merged version, not today's; and whether `abc.Precategory` keeps its two whiskering rules, which type `whisker` in `discopy.lean`, is Joseph's call: the typed `whisker_unitality` this plan relies on depends on it, filed as #1225
- [x] compile `ob` and the length of a type in the generator: balanced, symmetric, rigid, pivotal, ribbon, compact, traced, Markov, hypergraph, filed as #1225
- [x] one `Rewrite` with `amp/discolean-architecture`'s: `Rewrite.layers S` as the diagrams of his `Monoidal.Layer`, his steps as its `Step` family, filed as #1225
- [x] the rewrite-level equivalence proved once: an equivalence of categories from a free cat to diagrams, mapping steps to steps, gives equivalent rewrites, inverse up to equality of rewrites; the forward map into any cat stays general, filed as #1225
- [x] the levels in turn, each instantiating it with its coherence: cat and monoidal (`Formal.coherence`); spacial, braided, balanced, symmetric (braid plumbing, Moore's presentation); rigid, pivotal, ribbon, compact (snakes); traced, from compact by the Int construction; Markov and hypergraph, new coherence against functions and cospans; closed, linear and feedback out unless asked, filed as #1225
