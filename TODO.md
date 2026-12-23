> **D1. Keep `main` green.** One thread is woken by each failed build of `main`, weekends included, when 🌙 Evening does not run. It fixes forward in one pull request, or reverts the merge that broke the build when the fix is not clear within one run.

- [ ] Stop `Hypergraph.__eq__` hanging the law search, which failed `proptest` on `e17dd73f7` (#1461)
