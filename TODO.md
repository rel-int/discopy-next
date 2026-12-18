> toumix, live through Puck on 2026-12-18:
>
> > doesn't look like the most up-to-date version of the theory: we had agreed on a new definition with two subcategories of feedback and feedforward so that the result really is a category after all
>
> and on next#983 the same day:
>
> > monoidal semicategories is not a well-defined notion so let's drop it, keep only the proof of sliding from cups and caps
>
> The agreed definition is toumix's of 2026-12-10 in thread T-7ee1c600 ("a feedback category of positives but also a feedforward category of negatives"; "the free construction would work in two steps: add a formal opposite then take the Int construction"): `CompactSemicategory`, whose free one is the terms.

- [x] Drop the Int composed by feedback and everything on a semicategory: Int, Middle, Symmetric, Delayed, Abstract, Loop, Model, Pairs, Universal, their statements and README
- [WIP] @T-aba5d40d-2026-12-18 14:48 Lean: the terms have an identity on every pair, and up to the equations they are a category, `Term.category`
- [ ] Statements, README, changelog fragment, checks; retitle and rewrite the description, record the ruling
- [ ] Python: the same construction in discopy, after the Lean
