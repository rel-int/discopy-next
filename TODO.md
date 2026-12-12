> toumix, relayed by thread T-01a259c7-75bb-76e5-ba42-d9b5ea876a46 about the gamma figure of wiki#277:
>
> > there’s still a hypergraph simplification  issue 
> > also there’s a glitch with the bubbles taking a weird non-convex shape, and the background of the white region looks off too
>
> and about its axiom figures:
>
> > also the chopped corners of a box on a black background is still white 
> > the converse axioms look wrong because one side is chopped but not the other

- [ ] `simplify` recurses into every bubble, gamma's modalities included, not only `beta.Cut`
- [ ] a copy whose legs enter one bubble crosses it once, the copy moved inside
- [ ] modal bubbles convex: a horizontal TikZ wire is straight
- [ ] a nested region's fill and outline agree: TikZ draws the curve of `wire_bezier_points`
- [ ] the corner chopped off a box takes the colour of the region around it
- [ ] every box of a beta diagram chopped, so its converse is its mirror image
