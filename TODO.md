> toumix ruled on #1125: yes, `frobenius` refuses phases. His reason, to quote on #1125 and in the docstring: phases need not be primitive, since they can be derived from the spider. They are just the endomorphisms that commute through the legs. Build the refusal, with only zx's hypergraph carrying phases, and close #1125 with it.

> toumix on deriving frobenius phases: build it now, as a property `is_phase`. It checks that a diagram is an endomorphism (dom == cod, a single wire of the spider's type) and that it commutes with each leg of the multiplication: mult ∘ (d ⊗ id) == d ∘ mult == mult ∘ (id ⊗ d). Pick the right notion of equality for each level and say which on the PR: equality of hypergraphs where the sliding is derivable, and in a model such as Tensor otherwise. Add a doctest where `is_phase` holds, e.g. a zx phase on a Z spider, and one where it fails. This goes with the #1125 refusal, so no separate issue is needed.

- [ ] a hypergraph refuses phases unless its `reduce_phase` puts them in a group, as zx's does
- [ ] `is_phase` on hypergraph categories, with a doctest where it holds and one where it fails
