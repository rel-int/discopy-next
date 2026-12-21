> Alexis's rulings on the new public names, relayed from thread T-01a26175:
>
> > 1. Keep `Agent.faces_up` as the public property and remove `Agent.is_upside_down`. Where a caller needs whether an agent is a dagger, it uses `is_dagger`.
> > 2. `rigid.Diagram.snake_removal` should return a `Rewrite` instead of yielding diagrams. Change it, and update its callers and doctests.
> > 3. Drop `compact.Diagram.taut`. Reuse the simplification name braided already has (look in `discopy/braided.py`), extended to compact diagrams so it also yanks snakes (via the new `snake_removal`) and absorbs twists (`Twisting`), returning a `Rewrite`.
> > 4. Drop `BendSliding.rotation` in favour of the existing `rotate`.

- [x] Remove Agent.is_upside_down, callers use is_dagger
- [x] snake_removal returns a Rewrite of exact moves, normalize keeps yielding
- [x] Replace compact.Diagram.taut by simplify returning a Rewrite (waits on Alexis: simplify returns a Diagram from symmetric up)
- [x] Drop BendSliding.rotation for rotate
- [ ] A cup pair slides round the cup, then interacts as a vertical pair; drop Interaction(cup=), as Alexis ruled
