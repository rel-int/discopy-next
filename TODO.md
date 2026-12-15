> 8. proptest/history.py:72 [cubic-dev-ai[bot]] thread-root-id=4934613241
> [P1] Fork pull-request runs can have an empty `pull_requests` list, so this predicate never imports their saved failures into `history.json`. Resolve fork runs to the matching PR by head repository/ref before selecting the prior run; otherwise fork PRs lose the promised counterexample replay.
>
> 9. proptest/history.py:55 [cubic-dev-ai[bot]] thread-root-id=4934613250
> [P2] This one-page listing can silently omit trusted main history once 100 completed branch runs accumulate. Paginate workflow runs before filtering so the baseline consistently includes the previous twelve trusted runs instead of falling back to incomplete or cold estimates.

- [WIP] @T-42267d0b-b85c-4cac-8a2c-2cd036cb7a37-2026-12-15 18:27 Select trusted runs across pages and replay isolated fork failures
