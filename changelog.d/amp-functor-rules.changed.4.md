The feedback of `abc.FeedbackCategory` takes the domain, the codomain and the memory,
`f.feedback(dom=x, cod=y, mem=m)`, with `left` for a memory on the left. The number of objects
to feed back is no argument of the abstract operator, the objects of a category having no
length in general: it stays a shorthand of the categories whose objects have one, e.g.
`feedback.Diagram`, and `FeedbackCategory.vanishing` feeds back `cls.ob.unit()`, the unit of
its objects, which `discopy.lean` now reads, so that `BalancedCategory` compiles too. In
`DisCoLean/ABC.lean` the operator is `feedback f Γ Δ M`, with `feedbackLeft`, in place of
`feedbackDomCodMem` and of `feedback f n`: `discopy.lean` takes the keywords that an abstract
method requires for arguments of its operation, see `lean.required`
([next#1099](https://github.com/rel-int/discopy-next/pull/1099)).
