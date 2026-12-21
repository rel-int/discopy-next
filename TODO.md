> toumix, on the README recipe written with `feedback.symmetric.Term` (#1245):
>
> > it's a pain to wrap every box in a Constant, can we do that automatically?
>
> > it's a pain to wrap every tuple in Tuple.of, can we do that automatically?
>
> > it's a pain to use let explicitly when the previous script just used plain variable assignment, is there a way to compile Python imperative code directly to let statements?
>
> > the @(egg @ egg) decorator doesn't look very good, can we use introspection to extract the type of variables automatically?

- [x] A box called on terms is its constant applied to them
- [x] let takes a tuple of terms as its expression
- [x] Unpacking a term inside an abstracted function binds its outputs in a let, a call of no output is a statement
- [x] Kappa.from_callable reads the types from the annotations, and *xs takes the wires left
- [x] Rewrite the README recipe with them
- [ ] toumix confirms the new behaviour and names on the PR
- [WIP] @T-dda29299-2026-12-21 15:01 Move Tuple down to monoidal, superseding that clause of the feedback binder ADR (toumix: "move it inside")
