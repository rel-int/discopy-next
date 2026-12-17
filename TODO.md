> daydream6728, relayed from Amp thread T-01a28372-da08-779f-9367-393f2c3c5c02:
>
> daydream6728 wants the proptest planner fixed on its own, based on `main`, separate from #1099 and #1163, so every PR gets it. Fix three things in `proptest/search.py` and `history.py`. Don't raise the 5-minute PR budget.
>
> 1. If a saved failure names a cell that is now skipped or missing, drop it with a warning instead of raising "Cannot replay counterexamples" (#1190). This is what blocks #1099.
> 2. Make the mandatory cells (declared failures and saved counterexamples) count against the budget. Right now `plan()` adds up their cost with no limit, so on #1163 about 1,000 declared-failure cells use up the whole budget and the job gets killed at 460 s. Sample or cap them, still always replaying real saved counterexamples. Also, new cells with no green history on `main` use cold cost defaults that are too low.
> 3. Retire saved blobs that no longer decode because a strategy changed, for example by tagging each blob with a strategy hash. This could replace the #1184 conftest workaround.
>
> Add tests in `proptest/test_search.py`. Once it lands, have #1099 and #1163 merge it in. Reply to this thread (T-01a28372-da08-779f-9367-393f2c3c5c02) when it's ready for review or if you get blocked.

- [x] Drop the saved counterexamples of a skipped or gone cell with a warning (#1190)
- [x] Count mandatory cells against the budget: always replay saved counterexamples, give declared failures with nothing saved a capped share, and charge a cell with no cost the mean of its kind
- [ ] Retire blobs that no longer decode, in place of the #1184 workaround
- [ ] Tests in proptest/test_search.py, CONTRIBUTING.md and a changelog fragment
