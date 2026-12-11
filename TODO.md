> Review round of cubic-dev-ai on e4b1bb78:
>
> > test/photonic/test_feed_forward.py:198 [P2] This assertion can't fail for this box: `ZBox` is non-linear-optical, so `photon_number_transform` returns `photon_budget(dims)` and ignores the box's state. Snapshot the box's actual state instead, e.g. `(box.dom, box.cod, box.is_dagger, box.action_box, box.default_box)`, before and after evaluation.
>
> > test/photonic/test_feed_forward.py:198 [P2] This assertion cannot fail for this box. Both calls take the non-linear-optical branch, which returns `photon_budget(dims_in, dims_out)` and ignores the box, so the test passes even if evaluation mutates the box. Compare the box's own state (`action_box`, `default_box`, `is_dagger`) before and after evaluation, or use a linear-optical action so the returned diagram depends on those fields.
>
> > changelog.d/amp-photonic-truncation.changed.md:4 [P2] The removals (`PhotonNumberPreservation`, the `Mode`/`Bit` classes, and their `from_tree`/`cast`) are listed under `changed`. Move that text to `changelog.d/amp-photonic-truncation.removed.md`, and add the `from_tree`/`cast` removal, since `isinstance` and `from_tree` callers break.

- [WIP] @T-01a262af-2026-12-11 06:46 test_feed_forward.py:198 compare the box's own state before and after evaluation
- [WIP] @T-01a262af-2026-12-11 06:46 changelog: move the removals to a removed fragment
