> Review of cubic-dev-ai on #1021 (review 6266451743):
>
> > 1. discopy/python/function.py:83 [cubic-dev-ai[bot]] thread-root-id=4861362290
> > [P2] `fixed_point` never terminates when an iterate is NaN, because `nan != nan` keeps `while tortoise != hare` looping. `Function(lambda x: float('nan'), float, float).fix()()` hangs instead of raising `Divergence`, which contradicts the docstring's 'stops on every finite type'. Either raise `Divergence` when an iterate is not equal to itself, or narrow the docstring claim to exclude non-reflexive values.
> > 
> > 2. discopy/python/multiplicative.py:237 [cubic-dev-ai[bot]] thread-root-id=4861362318
> > [P2] `Function.strategy` crashes when `dom` or `cod` contains an exponential type, because `cls.arguments` asks `values` for a `Callable[...]` sample. Generate higher-order function values recursively, or explicitly reject those boundaries before calling `arguments`.
> > 
> > 3. discopy/messages.py:19 [cubic-dev-ai[bot]] thread-root-id=4861362334
> > [P3] `NO_FIXED_POINT` reads "the iterates cycle every {} steps", which only fits the cycle case in `fixed_point`. The call in `additive.py` passes a literal `1`, so the error reads "cycle every 1 steps" for a stuck fixed point. Reword the template so it also covers a fixed point that stays in the memory.
> > 
> > 4. docs/adr/2026-12-09-symmetric-exponentials-are-isomorphic.md:32 [cubic-dev-ai[bot]] thread-root-id=4861362347
> > [P3] "Modulo their hypergraphs" is unexplained, and the ADR does not say which compact categories are affected. State the exception explicitly, or drop the qualifier. Also say why `interaction.Compact` still marks this law inapplicable.
> > 
> > 5. changelog.d/amp-python-function-matrix.added.md:1 [cubic-dev-ai[bot]] thread-root-id=4861362355
> > [P3] This entry is hard to parse: the sentence nests the `extensionally` description inside the `strategy` description. Split it into two sentences and add the PR link that CONTRIBUTING.md requires for fragments.
> > 
> > 6. changelog.d/amp-python-function-matrix.added.2.md:4 [cubic-dev-ai[bot]] thread-root-id=4861362365
> > [P3] This fragment is missing the pull request citation that CONTRIBUTING.md requires, e.g. `(next#N)`. Add the PR link so the changelog entry points to its pull request.
> > 
> > ```suggestion
> > cocartesian, and `python.additive.Function` is cocartesian
> > (next#N).
> > ```
> > 
> > 7. discopy/python/additive.py:316 [cubic-dev-ai[bot]] thread-root-id=4861362396
> > [P3] The `Divergence` message reports the fixed-point state's value, not the input. `obj` is overwritten by the `fixed_point` unpacking, so the message names the loop's output. Keep the input under a separate name and format that in the raise.

- [WIP] @T-751f3d98-2026-12-09 18:13 python/function.py: fixed_point raises Divergence on an iterate not equal to itself, e.g. NaN
- [WIP] @T-751f3d98-2026-12-09 18:13 python/multiplicative.py: Function.strategy on exponential boundaries
- [WIP] @T-751f3d98-2026-12-09 18:13 messages.py and python/additive.py: the Divergence message covers a fixed point stuck in the memory, and names the input
- [WIP] @T-751f3d98-2026-12-09 18:16 ADR: say what modulo hypergraphs means and why interaction.Compact is inapplicable
- [WIP] @T-751f3d98-2026-12-09 18:16 changelog.d: every fragment cites next#1021, and added.md reads as two sentences
