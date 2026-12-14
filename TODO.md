> In rel-int/discopy-next, make every box class that concludes a rule take its rule's signature as its constructor, so that the factory derives `rule` and `premises` and the hand-written glue goes. Work on a new branch cut from `origin/amp/functor-rules` (draft PR #1099, head cda8d4476), not from `main`. No pull request yet. Do the work yourself in this thread; do not create another thread.
>
> The owner (daydream6728) approved this after a review comment on `Curry.rule` and `Curry.premises` in `discopy/closed/monoidal.py`: "looks like glue code between factories and boxes, could it be possible to unify them? at what cost?" Their standing preferences on this refactor: correctness and structure come before backwards compatibility; a few coarse branches rather than many small PRs, and going over 1,000 lines is fine; open issues only for bugs that happen on `main`, not for ones that come from our branches.
>
> What I measured on cda8d4476:
>
> - 20 classes under `discopy/` define `premises` by hand and 16 of them `rule` as well, 479 lines with their doctests: `Twist`, `Braid`, `Eval`, `Curry`, `Merge`, `Copy`, `Head`, `FollowedBy`, `Feedback`, `Trace`, both `Wait`s, the delayed `Box` of `feedback` and `feedback.cat`, the two `Timed` of `feedback.closed`, `Spider`, `Cup`, `Cap`, `Permutation`.
> - Each states one correspondence three times: the rule in `discopy/abc.py` (premises to conclusion), the constructor (arguments to box) and `premises` (box back to premises), with `serialised_attrs` and `__getnewargs__` as a fourth and fifth.
> - The properties exist because the constructor does not have the rule's signature. `Curry(arg, n, left)` concludes `curry_left(f, exponent)` or `curry_right`: one class for two rules, and a count where the rule takes an object. `Cup(left, right)` concludes `counit(x)`. `Braid(left, right, is_dagger)` concludes `braiding` or `inverse_braiding`. `Permutation(dom, perm)` concludes `permuting(xs, doms)`. Only `Copy(x, n)` and `Merge(x, n)` already match.
> - The direction I proposed and the owner accepted: one class per rule whose constructor is the rule's signature; `testable.Generator` binds the arguments as `premises`, `rule` is a class constant, and serialisation follows from the same arguments.
> - The cost I told the owner to expect: public constructors and printed names change, so doctests and tests that print them are rewritten; saved trees and pickles in the old format stop loading unless a reader for it is kept (main merged pickle work in #1162, check what it guarantees); and about seven classes have boxes that conclude no rule (a cup in a pivotal category, a spider with a phase, a `Feedback` built by hand over a memory that is its own delay, `Wait(Ty())`, the delayed boxes), which need a decision of their own.
>
> Read first: `docs/adr/2026-12-10-a-functor-is-the-fold-of-a-presentation.md` for the rulings this builds on, `testable.Generator`, `testable.Rule.fold` and `cat.Box.fold`. `TODO.md` on the base branch lists the side branches still open; this one is new. The owner asked last round that the abstract `feedback` take `dom`, `cod` and `mem` because objects have no length in general; the count arguments of `Curry` and `Trace` are the same question.
>
> Constraints from the owner: never write their real name or email anywhere; commits use the git identity `nightmare6728`; follow RULES.md (a fresh TODO.md with this prompt verbatim, checkbox claims, merge never rebase, never force-push). The orb I ran in had one core and about 2 GB, so the whole unit suite takes hours there: run pytest one file per process, and rely on CI of a pushed branch only once a pull request exists, which is not yet.
>
> When finished, or when you need a ruling from the owner, use send_thread_message to send T-01a25126-3329-7795-8453-9309e8fa335b what you changed, the evidence for it, the branch name and head commit, and anything you could not do or verify. Give the same result in your final answer.

- [x] testable.Generator derives premises, serialised_attrs and the rule a dagger concludes from the rule's signature, and the boundary from its sequent
- [WIP] @T-01a27514-97b4-72c7-bcea-1055152cb0cd-2026-12-14 16:23 The generators of no morphism take their rule's signature: Braid, Twist, Cup, Cap, Copy, Merge, Spider, Permutation, Eval, Wait, FollowedBy
- [ ] The generators of a morphism take their rule's signature: Curry, Trace, Feedback, the delayed boxes, Timed, Head
- [ ] A ruling for the boxes that conclude no rule: a pivotal cup, a phased spider, a feedback over its own delay, Wait(Ty()), the delayed boxes
- [ ] Old trees and pickles of the classes that change still load, as far as #1162 promises
- [ ] Doctests, tests, notebooks and docs rewritten for the new constructors and names
- [ ] An ADR and changelog fragments
- [x] Review round, daydream6728 on 2026-12-14: "The branch has to end with less code than it started with. So far discopy/ is +606 −481 against its base, and it has added duplication of its own. Finish it with that as the measure." One generic upgrade in Generator in place of the per-class ones, old JSON and pickles still loading
- [ ] Cup and Cap take their codomain from the rule's boundary and lose their hand-written __init__ and rule where the self-dual ruling of amp/functor-rules allows; a deprecated two-argument Cup(x, y) and Cap(x, y), callers in the repo migrated
- [ ] Track discopy/ line counts against amp/functor-rules and the hand-written premises, rule and upgrade definitions at each step, flagging a step that adds more than it removes
