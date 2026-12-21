> Issue #1266, nits left from the review of #1084:
>
> - `monoidal.Diagram.successors` nests five deep and `gather` four, where STYLE.md says three.
> - `interaction.Interaction.gather(net, i)` and `monoidal.Diagram.gather(boxes)` share a name and take different arguments; one could be renamed, e.g. pulling a principal wire taut.
> - `Interaction.gather` tracks the rank of its agent by reading each layer of `unsnake` as exactly one step and finding the hole by `box.data is swapped`; comparing the agents of `step.cod` with those of `step.dom` would not break if a layer had two steps.

- [ ] Nest `successors` and `compact.Diagram.tighten` (formerly `Interaction.gather`) at most three deep
- [ ] Track the rank of the agent in `tighten` through every step of a layer, not exactly one
- [ ] The two gathers: already renamed, `Interaction.gather` is `compact.Diagram.tighten` since 27c40beb5
