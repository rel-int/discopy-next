A box that a functor maps by its structure concludes a rule: a braid under and an inverse twist
conclude `atomic_inverse_braid` and `atomic_inverse_twist`, a `Feedback` the new
`FeedbackCategory.feedback_left` or `feedback_right`, which take the boundary of the feedback
with its memory, a `Trace` `trace_left` or `trace_right` from the diagram inside a nest of
traces and its whole memory, a `Wait` `waiting`, a `Curry` `curry_left` or `curry_right` and a
delayed box `delaying` from the box one time step before, see `feedback.Box.delayed`, a spider
with a phase on a delayed type included. `cat.Functor.rule` gives the rule of a box that a
functor preserves, none when its codomain declares the rule inapplicable, as a drawing, a
hypergraph and a map do of the delay and the feedback, and `BalancedCategory.twist_inverse` is
the inverse of a twist, as `braid_inverse` is that of a braid. A functor no longer reads a
delayed box off its `ar_map`, nor a callable `ar_map` or `ob_map` a delayed box or wire: it
delays the image of the box or wire, and a trace into a category with none raises a
`TypeError` in place of an `AxiomError`. `hopf.Functor.__call__` no longer maps a braid or a
twist, and the branches of the feedback and closed functors for these boxes are removed
([next#1099](https://github.com/rel-int/discopy-next/pull/1099)).
