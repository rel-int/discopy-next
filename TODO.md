> > 1. `compact.py:54-56` lists coherence under "Proved in Lean" but `follows_iff_iso` lives only on open #1388 (468e622 not on main, `discolean/DisCoLean/Graphical/Compact/Coherence.lean` absent on main). say so like `traced` does for wiki#358, or drop until #1388 lands.
> > 2. every link of the four sections goes to private rel-int/wiki: public docs readers get 404 on all of them. ok if wanted, but then maybe name theorem + say "private" once, not 23 dead links. also upstream slice would ship them.
> > 3. `compact.py:49-51` Lemmas 3.18-3.22 listed in compact though "no module implements them". nit: move to bottom "Not implemented" or drop.
>
> [Review of #1686](https://github.com/rel-int/discopy-next/pull/1686#pullrequestreview-6508122190). Point 2 is left to a human: the brief asks for each claim to link its Lean statement at a commit.

- [WIP] @T-01a2ad1b-19e8-76d1-b58a-ec3410abc47c-2026-12-25 13:36 say that coherence is on the unmerged #1388, and move Lemmas 3.18 to 3.22 out of what `compact` implements
