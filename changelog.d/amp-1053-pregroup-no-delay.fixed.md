`pregroup.Diagram` declares the feedback rules `waiting`, `delaying` and
`feedback_right` inapplicable, as a pregroup type has no delay, instead of
reading them as applicable and raising `AttributeError` (#1053).
