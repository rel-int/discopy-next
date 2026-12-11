> cubic-dev-ai review on #1089 (https://github.com/rel-int/discopy-next/pull/1089#pullrequestreview-6297601856):
>
> > P2 memory.md:528: `persistence` overstates the certified gap because it drops the exact renewal factor `gap / (2 * gap + 1)` from `d_sep`. With this `R_star`, the witness is `2 * eps * gap / (2 * gap + 1) < eps` at every finite returned gap; solve the threshold using the renewal factor (or label this as an asymptotic estimate).
> >
> > P3 docs/conf.py:71: The comment says the notebooks under "its subdirectories" are excluded, but each subdirectory is listed by hand. Consider one recursive pattern such as "notebooks/**/*.md".
> >
> > P3 changelog fragment: This says the lattice model is part of the letter, but its notebook explicitly says no script at `91ea323` uses it.

- [WIP] @T-01a263ba-c7bc-7209-9123-1ee2311a1315-2026-12-11 11:16 memory.md: label the letter's persistence as the limit q_str -> 1/2, add the exact threshold and compare
- [WIP] @T-01a263ba-c7bc-7209-9123-1ee2311a1315-2026-12-11 11:16 conf.py: one recursive exclude pattern; changelog: the lattice model is the repository's, not the letter's
