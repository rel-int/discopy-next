> Read the Docs is failing again: https://app.readthedocs.org/projects/discopy-next/builds/36751044/ (raw log https://app.readthedocs.org/api/v2/build/36751044.txt), at main 6c453703e (#1253). Everything installs fine, then the `python -m sphinx -T -j auto ...` step has no end time or exit code, so it looks killed (timeout or memory) rather than raising an error. I have not confirmed that. Three things from the user:
>
> 1. Find the cause and fix it. Say why the PR docs job from #1226 did not catch it, and close that gap if you can.
> 2. The user wants Puck (thread T-01a27fb1-9122-776f-a122-35230d3b3d69) alerted whenever an RTD build of main fails. Amp can subscribe to GitHub events: CI results on a commit, or new issues in a repo with a given label. So the RTD result needs to show up on GitHub. Options are RTD reporting a commit status, or a workflow that polls the RTD API after a push to main and opens or updates a labelled issue when the build fails. Pick the simplest reliable one. Tell me exactly what I need to subscribe to, and anything only the user can do in the RTD dashboard.
> 3. Nitpick: update the README badges and docs links in discopy-next so they point at the actual discopy-next docs and project, not upstream discopy.
>
> Reply here with the results.

- [WIP] @T-008c86f9-2026-12-24 18:09 Reduce hosted build time, report failed main builds and link the next docs.
