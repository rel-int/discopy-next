> toumix wants the intrinsic headline: "the gamma laws are sound and complete for constant-domain multimodal quantified K", then the full theory of #1123 (KD45 for `Bel`, KD for `Des`, the bridge law, and whatever the stacked PRs add). The translation is only a technical device for the proof.
>
> Concretely:
> - State gamma's own laws in Lean on gamma diagrams with bubbles, on top of the NPR laws: K for each relation, necessitation (a bubble is monotone and preserves the top), Barcan and converse Barcan, how a bubble interacts with cuts, copy, discard and the agent wires, plus the frame laws of each theory. Keep #1127's `Derives` as a lemma, renamed if it reads better, not as the definition.
> - Prove soundness, and completeness: `d ⊨ e → d ≲ e` where `≲` is derivation by gamma's laws. Choose the route yourself, either conservativity over the translation (every beta derivation between translations pulls back to a gamma derivation) or a canonical model with maximal consistent sets and Barcan witnesses, reusing beta's Henkin machinery. Say which and why when you reply.
> - The laws must match #1123's Python. Its thread is T-01a266b5-2c62-7266-9674-6aa335c1a060: send it the list of laws you state, and ask it to state the same ones on `gamma.Diagram` (failing on free diagrams, checked by `Model`) where it doesn't already. Don't push to its branch.
> - Relative completeness through the translation is no longer the goal on its own; build it only if your route needs it.
>
> If the calculus forks in a way only toumix can decide (e.g. which laws are primitive), stop and ask one question with your recommendation. Reply when the laws are stated and sound, and when completeness for K, then for the full theory, is proved or blocked.

- [x] A bubble is a box of NPR, as `Modality` is a `Box` in the Python: `bubble c r d`, white or black, with its converse `bubbleOp`, necessity the white bubble and possibility the black bubble of the cut; the Kripke models, the translation and the agreement follow
- [WIP] @T-7830d379-2026-12-11 22:54 `Gamma/Atoms.lean`: the signature of beta whose boxes are the boxes and the bubbles, a gamma diagram as a diagram of it, `flat`, and the model of beta at a world of a Kripke model
- [ ] `Gamma/Wiring.lean` and `Gamma/Laws.lean`: the laws of gamma, `Modal`, on top of those of NPR, its derivations, `Derives`, and their soundness
- [ ] The `Derives` of #1127 becomes lemmas of the translation; `Statements/Gamma.lean`, the axiom audit, the README rows and a changelog fragment
- [ ] Send the laws to the thread of #1123 and ask it to state them on `gamma.Diagram`
