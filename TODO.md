> Part of the discopy.photonic reorganisation. Plan and context: https://ampcode.com/artifacts/photonic-reorganisation-decisions-9f6577b9-4efc-44d9-a2c8-ea95cf4b42f9 (review thread T-645c92d8-3550-4889-bf50-8c007fbf5dbf). Rulings: licence 1(a), imports only go photonic → discopy, shared code written new on the BSD side; scope 2(a), reorganise inside the package. Other threads are working in parallel on `core/zx.py`, `qubits.py`, `core/backends.py`, truncation in `core/diagram.py`/`utils/misc.py`/`core/zw.py`, `interaction.py`, `sampling.py`, so expect to rebase.
>
> Your task, in order:
> 1. Decision 4(a)+(i): `core.diagram` and `channel` both define Ob, Ty, Diagram, Spider, Sum, Permutation, Swap, Feedback, Feedforward, Functor, Hypergraph. Write one shared base for stateful diagrams that both inherit, replacing the attribute copying (`unroll = diagram.Diagram.unroll`). Type the feedback memory `M.delay()` as `abc.FeedbackCategory` states, so the five laws declared failing on each Feedback class (#803) hold, and remove those failing declarations.
> 2. Then decision 7(a): split `channel.Diagram` (1,277 lines, 47 public names) by moving bodies into modules by concern (a `fixpoint` module, each converter next to its target), leaving methods as one-line delegates so the API stays; factor the trace-normalisation block repeated in `fix`, `power_fix`, `eigen_fix` into one function.
> Keep tests passing. Do the work yourself, don't create other threads. Reply to thread T-01a261ce-491e-7266-a470-57f098a72037 after each step or when blocked.

- [x] 4(a): one shared stateful base (photonic/stateful.py) for core.diagram and channel: Diagram methods, Feedback, Feedforward, Functor, Hypergraph; no attribute copying
- [x] 4(i): type the feedback memory M.delay() (arg: dom @ mem.d -> cod @ mem), retype call sites, docs and notebooks, filed as #803
- [x] 4(i): remove the failing declarations of waiting, feedback_right, joining, vanishing, delay_feedback on both diagrams; check their cells pass, filed as #803
- [x] 7(a): fixpoint module for fix, power_fix, eigen_fix, check_fixpoint, certificate_obstruction, unroll_certificate; one trace-normalisation function
- [x] 7(a): converters next to their targets, sampling delegates; channel.Diagram methods as one-line delegates
- [x] changelog fragment, next-checks, photonic tests and doctests
- [x] port amp/photonic-backends' fix(contractor=..., optimize=...) into fixpoint.fix and the delegate, once it is merged into main
