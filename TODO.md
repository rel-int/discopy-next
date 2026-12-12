> 1. discopy/cat.py:2196 [cubic-dev-ai[bot]] thread-root-id=4876743451
> [P1] `FunctorBox` equality omits the labelled functor, so distinct boxes such as `F[f]` and `G[f]` compare equal whenever their labels, boundaries, and arguments match. Because `Functor.image` uses these boxes as `ar_map` keys, mapping both silently overwrites one; include the functor in equality while keeping the hash structural because functors may be unhashable.
> 
> 2. discopy/abc.py:194 [cubic-dev-ai[bot]] thread-root-id=4876743481
> [P1] `tuple_equation` passes each whole tuple to `ob_equation`, so morphism components never use `Equation.up_to`; map each tuple element recursively before applying the object/morphism quotient.
> 
> ```suggestion
>         def component(term):
>             if isinstance(term, tuple):
>                 return tuple(map(component, term))
>             equation = cls.Equation if isinstance(term, cls.ar)\
>                 else cls.ob_equation
>             up_to = getattr(equation, "up_to", None) if isinstance(
>                 equation, type) else equation(term).up_to
>             return term if up_to is None else up_to(term)
>         return Equation(*terms, up_to=lambda terms: tuple(map(
>             component, terms)))
> ```
> 
> 3. discopy/rewrite.py:1196 [cubic-dev-ai[bot]] thread-root-id=4876743595
> [P2] `Functor.__call__` crashes on a layer with no steps because this expression evaluates `steps[0]` in the `else` branch. Preserve zero-step layers just like multi-step layers before indexing the first step.
> 
> 4. discopy/drawing/__init__.py:252 [cubic-dev-ai[bot]] thread-root-id=4876743605
> [P2] This overrides a direct `caption` drawing parameter with `None` whenever the new `captions` list is not used, so the caption never renders. Preserve the caller’s `caption` when no per-frame `captions` were supplied, or reject the conflicting parameters explicitly.
> 
> 5. discopy/monoidal.py:4073 [cubic-dev-ai[bot]] thread-root-id=4876743622
> [P2] `Interchanging` is not a `Diagram.Equation`, despite the new documented `isinstance(step, Diagram.Equation)` contract. Make interchanger instances inherit the diagram equation type (or otherwise register them as that equation class) so callers and the doctest recognize them as diagram equations.
> 
> 6. discopy/drawing/backend.py:161 [cubic-dev-ai[bot]] thread-root-id=4876743632
> [P2] A caption combined with `legend=True` can be obscured by the legend: expanding `ylim` moves Matplotlib's default upper-right legend into the caption band. Keep the legend anchored to the diagram area or otherwise reserve the caption band before drawing it.
> 
> 7. discopy/drawing/__init__.py:74 [cubic-dev-ai[bot]] thread-root-id=4876743655
> [P2] A short `symbols` sequence silently drops trailing terms because `zip` truncates. Validate that `symbols` contains exactly `len(terms) - 1` entries before composing.
> 
> ```suggestion
>     if len(symbols) != len(terms) - 1:
>         raise ValueError(
>             f"Expected {len(terms) - 1} symbols, got {len(symbols)}.")
>     for symbol_, term in zip(symbols, terms[1:]):
> ```
> 
> 8. test/testable.py:350 [cubic-dev-ai[bot]] thread-root-id=4876743685
> [P2] This class-level lookup also matches the inherited `Diagram.colour` property, so `test_canonical_instances` skips alpha and beta diagram categories rather than only their coloured type categories. Check for a concrete class `colour` attribute instead, so the canonical-law coverage is retained for diagrams.
> 
> ```suggestion
>         if "colour" in vars(category) and vars(category)["colour"] is not None:
> ```
> 
> 9. discopy/drawing/backend.py:169 [cubic-dev-ai[bot]] thread-root-id=4876743704
> [P2] Caption text is not marked adaptive, so SVG captions remain black on dark pages while the existing dark-mode styling turns other labels white. Pass `adaptive=True` to this call.
> 
> ```suggestion
>         backend.draw_text(
>             caption, (left + right) / 2, top - DEFAULT["caption_space"] / 2,
>             horizontalalignment="center", verticalalignment="center",
>             fontsize=params.get("fontsize_caption",
>                                 DEFAULT["fontsize_caption"]),
>             adaptive=True)
> ```
> 
> 10. docs/adr/2026-12-10-steps-are-gerunds-and-carry-their-proofs.md:18 [cubic-dev-ai[bot]] thread-root-id=4876743728
> [P3] This decision overstates the caption contract: only iteration currently changes its caption when reversed, while reversed `Copying`, `Interchanging`, and other steps keep the original caption. Qualify this rule to the steps that define an opposite caption, or implement the convention consistently.
> 
> 11. changelog.d/amp-law-rewrites.changed.md:1 [cubic-dev-ai[bot]] thread-root-id=4876743740
> [P3] The changelog reports that `beta.Model` stated 70 laws, but the implementation currently defines 33 `NPR` laws and 37 model axioms including four inherited laws. Update this count or describe the tested instances instead, so users are not given an incorrect API summary.
> 
> 12. discopy/rewrite.py:1082 [cubic-dev-ai[bot]] thread-root-id=4876743752
> [P3] `chain[-1]` raises `IndexError` because this expression indexes `self.terms[len(self.terms)]`; normalize negative pair indices before slicing so `-1` returns the final step.
> 
> ```suggestion
>             key = key if key >= 0 else key + len(self.terms) - 1
>             a, b = self.terms[key:key + 2]
> ```

- [x] cat.py:2196 FunctorBox equality includes the functor
- [x] abc.py:194 tuple_equation compares each component up to its quotient
- [x] rewrite.py:1196 rewrite.Functor keeps a layer with no steps
- [x] drawing/__init__.py:252 a direct caption survives without captions
- [x] monoidal.py:4073 Interchanging is a Diagram.Equation
- [x] backend.py:161 the legend does not cover the caption
- [x] drawing/__init__.py:74 side_by_side checks the number of symbols
- [x] test/testable.py:350 canonical instances keep alpha and beta diagrams
- [x] backend.py:169 captions adapt to dark mode
- [x] ADR: only steps with an opposite caption change it reversed
- [WIP] @T-38162d3d-2026-12-12 10:02 changelog: the count of beta.Model's laws
- [x] rewrite.py:1082 chain[-1] is the last step
- [x] Bring back Diagram.entailment: Denial states a law as Inequation(right, left), drop DenialInequation
- [x] Rename the steps braided.Sliding and symmetric.Sliding to Crossing (Alexis, on #1084)
- [x] Name each law by its step's gerund in lower case, no aliases (toumix via T-01a26643), `Interchanging` → `Pulling`, regenerate ABC.lean and list the renamed Lean names; fix `test_lemmas` after the merge of main
