In `discolean/DisCoLean/Feedback/`, `SymmetricFeedback`, a feedback category
with a symmetry the delay preserves, the feedback over a memory in the
middle, `feedbackMid`, and the Int construction composed by feedback,
`SymmetricFeedback.int`: a semicategory, `IntHom.assoc`, in which the feedback
category is the full subcategory of positive objects, `IntHom.full`. Compact
semicategories are stated with no assumption on their objects and no
feedback, `AbstractCompact`: their loop is a feedback with every law of one,
`AbstractCompact.feedbackCategory`, the Int is one,
`IntHom.abstractCompact`, every one contains the Int of the feedback it makes
fully and faithfully, `AbstractCompact.ofInt`, and the Int is the free one on
a symmetric feedback category, `AbstractCompact.lift_unique`
([next#1029](https://github.com/rel-int/discopy-next/pull/1029)).
