> You are stream Z of a weekend research campaign for Alexandre Chalard (rel-int), orchestrated by Puck in thread https://ampcode.com/threads/T-01a2657b-8e1b-716d-9c7f-9c04aefb22ec. Do the work yourself; do not create other threads.
>
> ## Goal
> Make as much progress as you can on automating the completeness proof of the qubit ZW calculus in DisCoLean (`discolean/` in this repository), following issue rel-int/discopy-next#1086: two ZW diagrams have the same linear map exactly when the rules prove them equal. Target 1 is qubit ZW following Hadzihasanovic's proof, which works over any commutative ring, so Lean needs only algebra.
>
> Before writing anything, check for existing work so you do not duplicate it: open and recent PRs and branches touching `discolean/`, comments on #1086, the Peirce completeness draft stack ending at #1041 (the nearest comparison, about 2,300 lines), and any ZW code by Bob Coecke or toumix (including optyx `zw` and `WInf`). Read Hadzihasanovic's ZW completeness paper and thesis via the rel-int MCP (`rel-int/papers` skill, alphaXiv). Name what you found to Puck in your first reply.
>
> Then, in order:
> 1. Generators, rules as equations, and the semantics functor to Mathlib matrices over a commutative ring, with soundness of each rule proven.
> 2. The normal form and the rewriting-to-normal-form argument, stated with `axiom`s in an unimported draft (as #1041 does), so the real size is measured before committing.
> 3. Discharge as many of those axioms as you can, uniqueness of normal forms first if it is the cheaper half.
> Report an honest size estimate (lines, lemmas, what remains) whatever you reach.

- [x] Generators, the rules of Definitions 5.3 to 5.9 of arXiv:1709.08086 as equations, the semantics in Mathlib matrices over a commutative ring
- [x] Soundness of every rule, restated in Statements/ZW.lean and audited
- [x] ZWCompletenessDraft.lean, outside the library: the normal form and completeness from axioms
- [x] Discharge the axioms of the draft, the semantics of the normal form first: all eight closures are theorems, `complete` is in `DisCoLean/ZW/Complete.lean` and the draft is deleted
- [x] Changelog fragment, README and CONTRIBUTING for the new files
- [WIP] @T-01a2744a-2026-12-14 16:04 Hand over to review: waits on @chalex-eth, the pull request stays a draft until then (deleting this file takes it out of draft)
