> toumix, live via Puck on 22 Dec, relayed by the names coordinator (T-01a29d4c): "yes restate the law with another for right_rotating f.r = f.transpose() on top of cup_sliding and cap_sliding"
>
> The coordinator: "Go ahead with the shared part, as a draft PR on top of #1293: `rigid.Diagram.unwind()`, the three laws compared through it, the steps taking their endpoints from the laws, and no more `terms_of`. Agreed that `normal_form` should stay as it is. `unwind` is a working name until toumix confirms it. The four cases are his to rule on, and I'm asking him now. Until he answers, leave them as open boxes in TODO.md: declare nothing failing or inapplicable, and weaken no law. The draft can stay red on those cells."

- [x] `rigid.Diagram.unwind()` (working name): each box of winding z replaced by its generator transposed |z| times, as `Hypergraph.from_box` does, with a doctest
- [x] `abc.RigidCategory`: `cup_sliding` and `cap_sliding` end in `f.r`, new `right_rotating` (`f.r == f.transpose()`), compared in `rigid.Diagram` through `unwind().normal_form()`; regenerate `ABC.lean`
- [x] `CupSliding`, `CapSliding` and `Rotating` take their endpoints from the laws, remove `terms_of`
- [WIP] @T-32d3007d-2026-12-22 16:58 Run the property matrix on every rigid category, one worker or two
- [x] Case 1, waiting on toumix: feedback `Wait` has no rotation (compact, hypergraph, karoubi, pivotal, ribbon, peirce)
- [x] Case 2, waiting on toumix: boxes sharing a location, whose rotation reverses their order in time (rigid, pivotal, ribbon)
- [WIP] @T-32d3007d-2026-12-22 17:27 Case 3, waiting on toumix: generators whose `.r` is another generator (quantum.zx, quantum.circuit, photonic.core)
- [x] Case 4, waiting on toumix: no `.r` in `para.Compact` and `para.Hypergraph` (`f.r = f.transpose()` proposed), `finset.Cospan` already inapplicable
- [x] Changelog fragment
- [x] 24 December: rotate Wait and feedback as transpose notation, retire the exceptions and check the laws
- [x] Open traces for the rotation laws in pivotal and ribbon, preserving Trace.r
- [x] Compare ribbon rotations by first-wire winding and transpose stateful feedback
- [WIP] @T-32d3007d-2026-12-24 10:25 Sample interpretations for rotation tests and investigate pivotal full turns
