# TODO

> dagger dataflow category should go away, we've said every category comes with a chosen dagger subcategory

(toumix, a follow-up to #1258, relayed by thread T-01a29ceb-6879-765d-9910-d92fe1102848)

- [ ] remove `abc.DaggerDataflowCategory`, with no alias, and move `head_dagger`, `tail_dagger` and `followed_by_unitarity` into `abc.DataflowCategory`
- [ ] `followed_by_unitarity` rejects a followed-by outside the designated daggers, and is inapplicable where none is designated
- [ ] update `dataflow.symmetric` and `dataflow.copydiscard`, keep every cell checked today, regenerate `ABC.lean`
- [ ] changelog fragment and ADR
