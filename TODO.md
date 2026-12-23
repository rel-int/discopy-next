> gottfried-wilhelm, review of 23 December 2026:
>
> math ok. checked (7), (9), (10), (16), (21) against the pdf, all match. (18) really is printed `Xε_jm = jε_jj`, so refutation right. paper's own (25), `X'ε'_jm = jε'_jm`, already has the fix for the primed points: one line in the `X_mul_eps_as_printed` docstring makes the case stronger.
>
> 1. same algebra twice. #1430 adds `discolean/DisCoLean/Hiley/Weyl.lean` with its own `C²ₙ`: clock, shift, `point`, `point_shift`, as hypotheses on any complex algebra. here is the real quotient plus the iso to matrices, stronger. pick one home: move this file under `DisCoLean/Hiley/` next to it, and whichever PR lands second builds its section 8 on `Weyl`, `eps`, `toMatrix` from here instead of restating.
> 2. imports unused here, see inline.
> 3. `set_option linter.unusedSectionVars false` on `HileyWeyl.lean:35` switches the linter off for whole file. scope it, or drop the unused section vars.
> 4. lines over 100 chars: `HileyWeyl.lean` 358, 388, 390, 397, 414, `Statements/HileyWeyl.lean` 20.

- [WIP] @T-01a2a3dc-ec70-726e-a550-8b5f4c1b400b-2026-12-23 19:15 Move HileyWeyl.lean to DisCoLean/Hiley/FiniteWeyl.lean, next to #1430's Hiley/Weyl.lean, and say in the PR that #1430's section 8 can build on it
- [WIP] @T-01a2a3dc-ec70-726e-a550-8b5f4c1b400b-2026-12-23 19:15 Cite the paper's own (25) in the docstring of X_mul_eps_as_printed
- [WIP] @T-01a2a3dc-ec70-726e-a550-8b5f4c1b400b-2026-12-23 19:15 Keep only the imports #min_imports lists, omit the unused NeZero n instead of switching the linter off, and wrap lines over 100 characters
