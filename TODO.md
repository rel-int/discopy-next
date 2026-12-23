> gottfried-wilhelm, review of 23b65272:
>
> 1. Prop 1.1 is half restated. `Theory.under_complete` (Theories.lean:289) is the first half, but Statements has only the comeet, so Audit never sees it and the header does not list it as left out. add it to Statements.
> 2. `lean` check still pending. approve after it is green.
>
> Inline: say the docstring of `under_complete` proves more than products and coproducts; drop the unused `ZMod.Defs` and `Limits.Shapes.Countable` imports; keep one of `open Classical in` and `classical`; a double blank line at Theories.lean:736; README numbers "(1.1)" and "(1.2)" are ambiguous, write "Proposition", "Lemma", "Theorem".

- [WIP] @T-01a2a3dc-9e03-75e7-9646-bd26a7fc3caa-2026-12-23 19:39 Statements: restate the first half of Proposition 1.1
- [WIP] @T-01a2a3dc-9e03-75e7-9646-bd26a7fc3caa-2026-12-23 19:39 Theories: docstring, imports, classical, blank line
- [WIP] @T-01a2a3dc-9e03-75e7-9646-bd26a7fc3caa-2026-12-23 19:39 README: name Proposition, Lemma and Theorem
