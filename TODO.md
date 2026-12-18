On rel-int/discopy-next PR #1121 (Channel[C], branch amp/channel-over-category, ours), USER wants a prototype before ruling on the layout of a doubled channel. Read the 16 December "Layout" comment on #1121 first. Follow toumix/desire's rules and toumix/memory notes; the merge hold on #1121 stays.

The option to prototype: mirror the conjugate half for diagrams, but keep the public wire order for tensors, with the functor into Tensor (and Channel.array, to_tree/from_tree) reordering so saved arrays and serialised channels do not move. Measure it against the options already in the comment's table: CPU time and memory per double, layer counts for a free compact box and for photonic doubles (MZI, loss, two-mode discard), cost of the reorder at evaluation, and whether old serialised channels (2×3 → 3×4 and 2×2 → 2×2) load with every entry unchanged. Say whether photonics should conjugate in place instead.

Push the prototype to a new branch (not the PR branch) and post the results as one dated comment on #1121 with a recommendation. Do the work yourself; don't create another thread. Reply to thread T-01a28819-1ad9-70f7-938b-7687bb4127a1 with the numbers and recommendation when done.

- [x] Mirror the conjugate half of every double: `CQ.conjugate` is C's own, `Channel.double` is `f @ f.conjugate()`
- [x] Keep the public order at the array boundary: the constructor from an array, `Channel.array`, `Channel.shape`, `to_tree` and `from_tree` reorder by `Channel.axes`
- [x] Let photonics conjugate in place with `CQ.mirror = False` on `photonic.channel.InPlace`
- [x] Measure against the options of the 16 December comment and post the results on #1121: https://github.com/rel-int/discopy-next/pull/1121#issuecomment-7835591190
