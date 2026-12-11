> You own this work in discopy-next, design included. Three pieces:
>
> 1. Lamping's algorithm in `discopy.interaction`: sharing graphs for lambda terms with fans (duplicators), croissants and brackets, as Gonthier, Abadi and Lévy present it. First check what is already there. `discopy.inet` was merged into `discopy.interaction`, and toumix isn't sure there was ever a duplicator implementation. Build on existing interaction nets and DPO rewriting (`Hypergraph.rewrite`) where they fit. The repo's convention is a fast specialised reducer next to the slow general one that validates it, so check the reducer against DPO.
> 2. Readback of a net to a lambda term through the Int construction on partial functions, i.e. the geometry of interaction token machine. `Int(python.additive.Function)` already exists, and `test/interaction.py` calls its composition the token machine. Paths that the execution formula accepts should give back the term, and the readback should be invariant under reduction.
> 3. A proof of correctness in DisCoLean (`discolean/`): readback is invariant under each interaction rule, so Lamping reduction of a term's net reads back to its beta normal form. Start with whatever statement you can prove fully, then extend it. Say clearly what is proved and what is left `sorry`.
>
> Context: this supports another thread (https://ampcode.com/threads/T-04773a80-8ef7-42bf-9468-d97ade0d851c). That thread gives pregroup grammars Montague semantics through interaction nets typed in elementary affine logic, where fans carry their box depth as a level and need no croissants or brackets (Asperti; Coppola and Martini). Make the level-indexed fans a special case of your fans, so the EAL oracle-free reduction can be checked against full Lamping.
>
> Do the work yourself, no further threads. Split it into reviewable pieces as you see fit. Reply to this thread at each milestone and at the end, saying what runs, what is proved, and what is open.

- [WIP] @T-d2821982-2026-12-11 18:19 `DisCoLean/Interaction/Context.lean`, the context semantics of `discopy.interaction.Context`: a stack of marks for each level, `push` and `pop` of an abstraction, an application, a fan, a croissant, a bracket and an eraser, and `lift`, the levels of `discopy.interaction.LEVELS`
- [WIP] @T-d2821982-2026-12-11 18:19 `DisCoLean/Interaction/Lamping.lean`: the execution of an active pair is invariant under each rule of `lamping`, annihilation and commutation at any two levels, and a pair with no rule stops every token
- [WIP] @T-d2821982-2026-12-11 18:20 `Statements/Interaction.lean` restating the definitions and the theorems, under `Audit.lean`: no `sorry`, no axiom beyond the three standard ones
- [ ] README rows and a section saying what is proved and what is open, changelog fragment
- [ ] file what is open as an issue: the execution of a net from that of its pairs, and the readback of the sharing graph of a term as its beta normal form
