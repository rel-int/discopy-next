> Alexis's ruling on the #1272 question: "no an agent's transpose should be the same agent rotated 180 degrees, its dagger should be upside down". So `Agent`'s transpose is the agent rotated by 180° (dom and cod reversed and swapped, drawn rotated), and its dagger is the agent flipped upside down. Build that, use it to fix #1273 (two agents whose principal ports meet at a single cup or cap) with CupSliding/CapSliding in the reductions, and reply to thread T-01a26175-0cf8-7430-bc5a-469bce85fd1f with the pull request and a render of a reduction that uses a slide.

- [ ] `Agent.transpose()` is the agent rotated by 180°, its dagger the agent upside down
- [ ] a rotated partner makes an active pair, the system seeing the agent itself
- [ ] `Interaction.at` slides an agent through the one cup its principal wire turns at (#1273)
- [ ] a cup or cap slide of an agent plays continuously into the rotated agent
- [ ] tests, doctests, changelog fragment
- [ ] render a reduction with a slide
