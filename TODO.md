> toumix wants the intrinsic headline: "the gamma laws are sound and complete for constant-domain multimodal quantified K", then the full theory of #1123 (KD45 for `Bel`, KD for `Des`, the bridge law, and whatever the stacked PRs add). The translation is only a technical device for the proof.
>
> Concretely:
> - State gamma's own laws in Lean on gamma diagrams with bubbles, on top of the NPR laws: K for each relation, necessitation (a bubble is monotone and preserves the top), Barcan and converse Barcan, how a bubble interacts with cuts, copy, discard and the agent wires, plus the frame laws of each theory. Keep #1127's `Derives` as a lemma, renamed if it reads better, not as the definition.
> - Prove soundness, and completeness: `d ⊨ e → d ≲ e` where `≲` is derivation by gamma's laws. Choose the route yourself, either conservativity over the translation (every beta derivation between translations pulls back to a gamma derivation) or a canonical model with maximal consistent sets and Barcan witnesses, reusing beta's Henkin machinery. Say which and why when you reply.
> - The laws must match #1123's Python. Its thread is T-01a266b5-2c62-7266-9674-6aa335c1a060: send it the list of laws you state, and ask it to state the same ones on `gamma.Diagram` (failing on free diagrams, checked by `Model`) where it doesn't already. Don't push to its branch.
> - Relative completeness through the translation is no longer the goal on its own; build it only if your route needs it.
>
> If the calculus forks in a way only toumix can decide (e.g. which laws are primitive), stop and ask one question with your recommendation. Reply when the laws are stated and sound, and when completeness for K, then for the full theory, is proved or blocked.

- [x] `Beta/Saturation.lean`: a proper family of filters with witnesses, on any variables, extends to a Henkin theory on the same variables, closed under any calculus that extends NPR
- [WIP] @T-7830d379-2026-12-11 23:04 `Gamma/Modal.lean`: what the laws derive, kept apart for the cartesian normal forms: a renaming goes through a bubble, the graph of a bubble is the bubble of the graph, the necessity of identity and of distinctness, and the family of what is necessary at a world
- [ ] `Gamma/Canonical.lean`: the root world, the canonical Kripke model on the variables of the root and the truth lemma
- [ ] `Gamma/Completeness.lean`: completeness of K for countably many boxes and relations, then for any signature by restriction
- [ ] The statements, the axiom audit, the README rows and a changelog fragment
