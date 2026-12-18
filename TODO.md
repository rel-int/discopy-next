> toumix, 2026-12-18, relayed live by the triage thread T-01a28819: confirms the names gather, split, successors, rewrite.Substitution, the SwapSliding arguments, and Untwist → Twisting, and asks:
>
> > why are `Interaction.around`, `.gather`, `.unsnake`, `.bend` and `.wire` specific to Interaction, and can they be general methods on symmetric/compact diagrams? Move each to the most general level it works at (symmetric.Diagram or compact.Diagram, per what it needs: swaps vs cups and caps), keeping Interaction using them. If one is truly specific to active pairs, say why.

- [WIP] @amp-T-a0185015-2026-12-18 16:54 Rename compact.Untwist to compact.Twisting, introducing the swap forwards, its dagger absorbing it
- [WIP] @amp-T-a0185015-2026-12-18 16:54 Move Interaction.wire, unsnake, bend and gather to the most general diagram level each works at, Interaction using them
- [ ] List the resulting names in one comment for toumix
