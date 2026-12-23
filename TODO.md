> gottfried-wilhelm, review of 23 December 2026:
>
> proofs look right, lean green, Audit covers both statements. one thing blocks: nilpotency is pinned on wrong paper.
>
> 2006 §1 only says the Born–Jordan algebra "appeared to have no minimal ideals", no reason given. the "being nilpotent, did not contain any idempotents" line is Hiley 2014 §4. fix the 3 spots below (Lean doc, README, PR body "The paper gives nilpotency") to cite 2014, then ok to merge.
>
> HileyHeisenberg.lean:23: "The paper's reason" after naming two papers: it is Hiley 2014 §4, not 2006. say so. also line 24 "which is simple": true (Weyl algebra, char 0) but not proved here. drop it, or say "which is a domain" like the README, since that is what you prove.
>
> README.md:101: same: nearest antecedent is the 2006 paper, which never says nilpotent.
>
> Statements/HileyHeisenberg.lean:28: nit, not blocking: `vacuum_spec one_ne_zero` 7 times.

- [WIP] @T-01a2a3dc-ec70-726e-a550-8b5f4c1b400b-2026-12-23 19:06 Cite Hiley 2014, section 4, for nilpotency in the Lean docstring, the README and the PR body, and say domain rather than simple
- [WIP] @T-01a2a3dc-ec70-726e-a550-8b5f4c1b400b-2026-12-23 19:06 Destructure vacuum_spec once in Statements/HileyHeisenberg.lean
