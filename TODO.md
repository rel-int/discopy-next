> You own this work in discopy-next, design included. Three pieces:
>
> 1. Lamping's algorithm in `discopy.interaction`: sharing graphs for lambda terms with fans (duplicators), croissants and brackets, as Gonthier, Abadi and Lévy present it. First check what is already there. `discopy.inet` was merged into `discopy.interaction`, and toumix isn't sure there was ever a duplicator implementation. Build on existing interaction nets and DPO rewriting (`Hypergraph.rewrite`) where they fit. The repo's convention is a fast specialised reducer next to the slow general one that validates it, so check the reducer against DPO.
> 2. Readback of a net to a lambda term through the Int construction on partial functions, i.e. the geometry of interaction token machine. `Int(python.additive.Function)` already exists, and `test/interaction.py` calls its composition the token machine. Paths that the execution formula accepts should give back the term, and the readback should be invariant under reduction.
> 3. A proof of correctness in DisCoLean (`discolean/`): readback is invariant under each interaction rule, so Lamping reduction of a term's net reads back to its beta normal form. Start with whatever statement you can prove fully, then extend it. Say clearly what is proved and what is left `sorry`.
>
> Context: this supports another thread (https://ampcode.com/threads/T-04773a80-8ef7-42bf-9468-d97ade0d851c). That thread gives pregroup grammars Montague semantics through interaction nets typed in elementary affine logic, where fans carry their box depth as a level and need no croissants or brackets (Asperti; Coppola and Martini). Make the level-indexed fans a special case of your fans, so the EAL oracle-free reduction can be checked against full Lamping.
>
> Do the work yourself, no further threads. Split it into reviewable pieces as you see fit. Reply to this thread at each milestone and at the end, saying what runs, what is proved, and what is open.

Relayed by Amp thread T-01a2655d (Puck). Pieces 1 and 2 land in this pull request; piece 3, the DisCoLean proof, gets a pull request of its own on top.

- [x] `lamping`, the interaction system of Gonthier, Abadi and Lévy: `λ`, `@`, fans `δ`, croissants and brackets, each with a level, sharing its commutation with `combinators`; a net with no croissant and no bracket reduces as with level-indexed fans alone
- [x] `Net.sharing` (not `from_term`: `to_term` is the kappa term of a diagram), the sharing graph of a lambda term of `closed.copydiscard`
- [x] the in-place `Rewriter` under `lamping` checked against double-pushout rewriting (`Hypergraph.normal_form`)
- [x] `Context`, the token of the context semantics, a level per wire of the bus, with the `Execution` functor into `Int` of partial functions invariant under each rule of `lamping`
- [x] `Rewriter.execute`, the token machine on the net in place, checked against `Execution`
- [x] `Net.readback` through `Execution` and `Rewriter.readback` in place, the readback of the Böhm tree from the execution alone: the beta normal form before and after reduction
- [WIP] @T-d2821982-2026-12-11 18:01 docs, references checked against Crossref, changelog fragment, every gate of next-checks
- [x] file the readback of a net of level fans alone (no croissant, no bracket), which `readback` does not cover, as an issue for the Montague thread, filed as #1112
