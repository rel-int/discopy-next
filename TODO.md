> Fix rel-int/discopy-next#898 so `Net.reduction` in `discopy.interaction` finishes its reductions. Alexis (toumix) asked for it.
>
> Right now `Net.reduction` misses active pairs that meet on a cup or a cap, so it stops early. On the beta reduction of the Barbara premises from rel-int/wiki#272 (λ ⋈ @), it stops after 2 of 4 interactions on "All men are mortal" and 3 of 6 on "Socrates is a man", while `interaction.Rewriter` finishes both. Make `Net.reduction` find those pairs and reach the same normal forms as the Rewriter. Add both premises, or a smaller net showing the same bug, as tests.
>
> #1079 (thread T-004a5410-2cde-4f48-bca1-1902f7051492) is changing `interaction.Rewriter` to record its steps. If it hasn't merged when you start, check whether your change touches the same code, and base on it or merge `main` after it lands as needed.
>
> Do the work yourself and do not start another thread. When it is done, reply to thread T-01a26175-0cf8-7430-bc5a-469bce85fd1f with the pull request.

- [ ] Net.reduction reaches active pairs whose principal wire winds through cups and caps, with the Rewriter's normal forms
- [ ] Regression test: a net smaller than the Barbara premises showing the same bug
