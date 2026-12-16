> Take ownership of #1223 unless another fix is already underway. Fix it separately from #1216, preserving the input context and discarded box computations. Cover both discarded-alias examples and the copied case from #1222, then replay the saved plan. Follow the fix and #1216 through review, CI and merge when eligible under the same rules. Reply here when resolved or if a decision is needed.

- [x] Read discarded variable aliases in their enclosing context without erasing box computations and test both examples and copying.
