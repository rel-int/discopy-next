toumix doesn't want two conventions, and a breaking change from the last release is fine if it's documented. Build full mirror on a new branch (not the PR branch, merge hold on #1121 stays): every channel, tensors and photonics included, stores and exposes the mirrored order, so CQ.public, Channel.axes and photonic.channel.InPlace go away.

Include:
- The photonic fix: build each box's conjugate at its mirrored position, or fuse the boundary crossings into one index relabelling, so photonic doubles gain no layers or build time. Report MZI, loss and two-mode discard layers and build times against in-place.
- A loader for old saved channels: a format version in the tree, with old trees converted (or refused) so the 2×2→2×2 case never loads with entries silently moved.
- A changelog.d fragment documenting the break.
- A count of what in next depends on the old array order (notebooks, photonic examples, docs) and what you changed.

Post the numbers as one dated comment on #1121 with a recommendation, and reply to thread T-01a28819-1ad9-70f7-938b-7687bb4127a1 when done.

- [x] Mirror every channel, tensors and photonics included; remove `CQ.public`, `Channel.axes`, `photonic.channel.InPlace`
- [x] Fuse the photonic boundary crossings into one relabelling (`photonic.channel.Channel.pairs`)
- [x] Mirror the conjugate edges of `Circuit.to_tn(mixed=True)` so the contractor agrees with the functor
- [x] Version the channel tree and convert old trees (`"array"` from `main`, `"inside"` from the #1121 head)
- [x] Add `changelog.d/amp-channel-full-mirror.changed.md`
- [x] Count what depends on the old order, measure, and post the results on #1121: https://github.com/rel-int/discopy-next/pull/1121#issuecomment-7840786253

toumix, 18 December: the tree marker "version": 2 doesn't make sense. Write "convention": "diagrammatic" instead in to_tree, and have from_tree convert any tree without it as now. Update the branch amp/channel-full-mirror, its tests and changelog fragment, and edit the 18 December comment on #1121 to match.

- [x] Write `"convention": "diagrammatic"` in `Channel.to_tree`, convert any tree without it, with a regression test and the fragment updated
- [x] Edit the 18 December comment on #1121 to match

toumix, 18 December: rename photonic.channel.Channel.pairs to Channel.mirror, and he confirms that name. Update amp/channel-full-mirror (code, tests, doctests, changelog fragment) and the 18 December comment on #1121, recording the confirmation.

- [x] Rename `Channel.pairs` to `Channel.mirror`, its keyword `mirror=` to `diagrammatic=`, doctests and the fragment updated
- [x] Record the confirmation in the 18 December comment on #1121
