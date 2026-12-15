> 1. proptest/conftest.py:486 [cubic-dev-ai[bot]] thread-root-id=4934508981
> [P2] Legacy cells run two independent Hypothesis searches, each with the full planned `max_examples`, so a fixed legacy regression can consume twice its budget and distort the run's time accounting. Split the budget between the legacy seed and the planned seed, or otherwise ensure the legacy replay is included in one cell budget.
>
> ```suggestion
>             if node in run.plan["legacy"]:
>                 legacy_budget = max(1, budget // 2)
>                 seed(0)(settings(
>                     phases=phases, max_examples=legacy_budget)(test))()
>                 seed(run.plan["seeds"][node])(settings(
>                     phases=phases, max_examples=budget - legacy_budget)(test))()
>             else:
>                 seed(run.plan["seeds"][node])(test)()
> ```
>
> 2. .github/tests/workflows.py:137 [cubic-dev-ai[bot]] thread-root-id=4934509032
> [P2] This assertion passes if retries extract the plan outside `search`, after which `Run property tests` cannot open `search/plan.json`. Assert that the restore command targets `-D search`.
>
> ```suggestion
>     assert restore["run"] == 'gh run download "$GITHUB_RUN_ID" -n search-plan -D search'
> ```
>
> 3. .github/workflows/proptest.yml:71 [cubic-dev-ai[bot]] thread-root-id=4934509056
> [P2] The retry path assumes attempt 1 uploaded `search-plan`, but attempt 2 skips plan creation even when an earlier history, setup, collection, or upload failure prevented that artifact. A rerun then fails at `gh run download` before testing; regenerate the plan when the artifact is unavailable.
>
> 4. proptest/history.py:77 [cubic-dev-ai[bot]] thread-root-id=4934509072
> [P2] This fallback fails the workflow when the selected successful run has no legacy `proptest-report` artifact, even though `read()` has already identified that case and the caller promises a cold-cost fallback. Treat a missing legacy artifact as an empty baseline and continue writing `history.json`.
>
> ```suggestion
>             downloaded = subprocess.run(
>                 ["gh", "run", "download", str(green["id"]),
>                  "-n", "proptest-report", "-D", "baseline"])
>             legacy = Path("baseline/proptest-report.json")
>             if downloaded.returncode == 0 and legacy.exists():
>                 history["legacy"] = json.loads(legacy.read_text())
> ```
>
> 5. CONTRIBUTING.md:264 [cubic-dev-ai[bot]] thread-root-id=4934509091
> [P3] `result.json` still counts cells passed before a failed job, so “failed runs contribute no coverage” is inaccurate for the reported current coverage. Clarify that failed runs do not update shared coverage history.

- [WIP] @T-42267d0b-b85c-4cac-8a2c-2cd036cb7a37-2026-12-15 18:19 Handle missing plans and legacy history, keep one legacy budget and clarify coverage in review 6357458929
- [WIP] @T-42267d0b-b85c-4cac-8a2c-2cd036cb7a37-2026-12-15 18:21 Review 6357493159: verify round-robin sampling and handle missing push bases
