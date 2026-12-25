> start a new PR to generate functor definitions automatically

- [ ] Build X.Functor by its factory at each level whose class holds only its ends, moving its doctests
- [ ] Derive or move what blocks the levels that declare only requires
- [ ] Remove the __call__ overrides that the bases already give
- [ ] Check that every class of functors keeps its ends, requires, laws and bases
- [ ] Update the ADR, the docs and the changelog, and list what stays written and why
