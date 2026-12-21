> Alexis on cup-slide-plain.mp4: the animation is broken. In one frame (panel 8 of your strip) a wire comes straight out of f's left-hand side, which is not a string diagram at all. And the slide must not introduce a snake. Here is what sliding means, in his words:
>
> "first start with the box with the top-right corner already chopped off connected to the left leg of a cup. The cup itself stays in place throughout the animation while the box goes down the wire as if it was attached to the rails of a train track, as it follows the curve its angle changes smoothly so that it's aligned with the tangent of the cup's half circle at that point until it's at the right leg of the cup at which point its chopped off corner has come to the bottom-left corner"
>
> So make `CupSliding` (and `CapSliding`, mirrored) one step with its own motion: the cup never moves or deforms; f's centre travels along the cup's path (down the left leg, round the half circle, up the right leg) and f rotates continuously so its vertical axis follows the path's tangent, ending rotated by 180° as `f.r`, chopped corner at the bottom left. Its input and output wires stay attached along the path. No snake, no extra cup or cap, no substitution, in any frame. Keep the snake-equation derivation only as the proof that the step is sound, not as what is drawn. This needs `to_manim` (and the matplotlib/GIF frames) to draw a box at an arbitrary angle.
>
> Correction from Alexis: "wdym show the step is sound? it's an axiom". `CupSliding` and `CapSliding` are axioms, not facts derived from the snake equations, so nothing about them needs proving, and the snake construction must not be kept as their "proof".
>
> What the snake construction actually is, in his words, is the pivotal axiom: "a box is deformed into the diagrammatic transpose of its 'signature transpose', i.e. a box with the top-right corner chopped inside a snake is equal to the same box with the bottom-left corner chopped". So:
> - `CupSliding`/`CapSliding`: one step each, played as the train-on-rails motion I described. The cup or cap stays fixed, and the box travels along it, turning with the tangent. No snake ever appears.
> - The pivotal axiom is its own rewrite step, with its own animation: f inside a snake on one side, `f.r` (corner at the bottom left) on the other. If the library already has this step, use its name. Otherwise name it as the library names the pivotal law. It plays only where a rewrite uses it, never inside a slide.

- [x] CupSliding and CapSliding play as a box on rails, the bend in place, no snake in any frame
- [x] Draw a box turned by any angle, its corner cut at its own top right
- [x] Rotating: the transpose of a box is its rotation, the snake pulled taut
- [WIP] @T-32d3007d-2026-12-21 18:41 Join the rail frames to the default drawings of the domain and codomain without a jump
- [WIP] @T-32d3007d-2026-12-21 18:41 Draw nested cups and caps as concentric half circles, one drawing per run as a permutation has, and slide a box of 2 inputs and 3 outputs round them, every wire on its own circle
- [WIP] @T-32d3007d-2026-12-21 18:41 Label the rotation of a rigid box f^r or f^l, the superscript growing in as it turns, and keep f in pivotal
