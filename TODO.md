> i just upgraded your brain power to fable 5.2, make use of your newfound intellect to design this feature from first principles. Inspect the current plan from your past dumb self running on opus 5.5, and prove yourself superior.
>
> Q11: yes
> Q12: yes
> Q13: yes
> Q14: yes
> Q15: only open issues for bugs that happen on main, not those coming from our branches. don't make a swarm of small PRs, don't worry about going above the 1000 LOC limit, i find it easier to review work being done at once or in a few bulks rather than a bunch of small PRs. for now, implement all steps in a few coarsely-split branches, we'll open PRs once the entire refactor is ready

- [x] Record the design as an architecture decision record: a functor is the fold of a presentation
- [x] The oracle: a strategy of functors and one generated law per rule of the domain, F(r(p)) = r(F(p)) in the codomain's Equation, measured against today's hand-written functors
- [x] The typed fold: cat.Functor maps the conclusion of any rule by the sorts of its sequent, objects, arrows, tuples and numbers alike, so that args and method are a rule and its premises
- [x] File the bugs the oracle finds that already happen on main
- [x] Changelog fragments
- [x] Rules for the boxes that still tell their level by isinstance(functor, Functor) or by a class in __call__: plumbing, Curry, Trace, Feedback, Wait, the delay of a box (next#1054), the bang boxes, the crossed compositions, and a dagger rule
- [x] Build X.Functor by its factory with no class written, requires derived from the level and the codomain checked at construction, filed as #1356
- [x] Move what a codomain means into the codomain, tensors last, and draw functors into concrete categories and with composite images of boxes, filed as #1358
- [x] Merge main, 15 commits ahead at 809b888, and rerun the checks
- [x] Side branch amp/functor-rules, daydream6728 on 2026-12-11: "Do them all in a new side branch on top of this one (no PR yet)". Plumbing: one Plumbing.fold for the seven classes, no isinstance(functor, Functor)
- [x] Side branch: the level of a functor is its dom and cod, a box maps by its rule when both have it, and Functor.below is derived
- [x] Side branch: one rule per box in place of args, method, is_dagger, time_step and z: dagger, Curry, Trace, Feedback, Wait, delays (next#1054), bang boxes, crossed compositions
- [x] Side branch: a codomain declares the rules it lacks inapplicable, read once at construction, in place of hasattr and has_dagger sniffing
- [x] Side branch: the data of a functor is cast once by the codomain, keys are atoms
- [x] Side branch: a default image is the box rebuilt on the image of its boundary, and the cup of ZX and optyx is a spider by an axiom of the level
- [x] Side branch: the rules still missing: dagger of DaggerCategory, which needs a run of the whole property matrix, the bang boxes of linear and the crossed compositions of lambek.categorial, which need an abstract class stating them, the rotations of a rigid box, the head and tail of dataflow and the cut of peirce.alpha, filed as #1359
- [x] Side branch: derive requires and Functor.below from the abstract base classes of the level, once its four obstacles are gone: rules for linear and dataflow (next#1144), traced codomains declared feedback categories, SpacialCategory, and a ruling on the functors that are partial on purpose (streams, pregroup, channel), filed as #1357
- [x] Review round, daydream6728 on 2026-12-14, on ABC.lean: "objects in general have no length, feedbackDomCodMemLeft is the proper unambiguous operator, it should be simply named feedback". The abstract feedback takes dom, cod and mem, the count of objects is a shorthand of the categories whose objects have a length
- [x] Review round, daydream6728 on 2026-12-14, on comarkov.Functor and hopf.Functor: "why do we need to define requires explicitly? doesn't it always follow the exact same pattern?". Measure where requires is not the abstract classes of the level, derive it there and keep a declaration only where it differs on purpose
- [x] Review round, daydream6728 on 2026-12-14, on monoidal.Box.fold: "this special case should not exist. it's the other way around: self.to_drawing should just be self.fold for a given drawing functor". A box of args folds into drawings as into any codomain: Drawing.bubble takes the drawings of the args and how the bubble is drawn, Box.to_drawing keeps the image of a generator and loses its args parameter with its overrides in rigid, pivotal and feedback, and rewrite.Layer.frame stops rebuilding the fold by hand
- [x] Review round, daydream6728 on 2026-12-14: "Pitch it as correctness and structure, and cut what does not pay for itself": merge main, make the ADR and the code agree on self-dual cups and caps with the mathematics written out, shrink the exceptions to "derived from the rules" (the classes that declare requires, the trace case in admits, the inapplicable branch in Functor.rule) and file what has to stay, question whether strategy, conclusions, relations and respects belong in cat.Functor, record raising at construction as a user-facing change
- [x] Review round, daydream6728 on 2026-12-15: "address holes 1 and 2. we should only have one dispatch mechanism ultimately, no special case. also address hole 3, keys to ob_map and ar_map must be atomic (atoms or boxes, with the default parametrization). feedback functors should come with a natural transformation from one delay endofunctor to another."
- [x] Plumbing.fold is the one dispatch left beside Box.fold: state one rule for each of the eight levels with a normal form (a braid word, a matching, a tangle, a cospan, a function, a cofunction, a matrix, as a permutation already concludes permuting), with the diagram of its generators as premise, once daydream6728 rules on the cost, some 150 more cells of a matrix near its timeout, filed as #1360
