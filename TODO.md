> In rel-int/discopy-next, a scalar spider in `Hypergraph[feedback.Diagram]` that is built by hand does not round-trip. This was left open on PR #874 (closed loops as scalars inside the plumbing, part of issue #561), defaulted to leaving it as is. Read the discussion on #874 and #561 for context, reproduce it with a failing test, and fix it. Do not open a GitHub issue for this. Do the work yourself in this thread; don't create other threads. Sign any agent work as nightmare6728.
>
> > implement it here and let's see if its worth opening a PR afterwards
>
> > just make a branch and push it. i just don't want to open a PR prematurely

- [x] A regression test: Hypergraph[feedback.Diagram] refuses a scalar spider and its trace box round-trips
- [x] The refusal says a traced category below symmetric keeps its traces as boxes, not that it has no trace
- [x] A changelog fragment
- [x] daydream6728 decides whether to open a pull request
