> **D1. Keep `main` green.** One thread is woken by each failed build of `main`, weekends included, when 🌙 Evening does not run. It fixes forward in one pull request, or reverts the merge that broke the build when the fix is not clear within one run.

- [ ] Retry the apt download of the setup action, which reddened the three latest failed builds (#1461)
- [ ] Comment on #1461 when a run of a push to `main` fails
