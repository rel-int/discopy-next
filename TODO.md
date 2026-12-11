> Giovanni's decision: the paper is one paper, on entanglement persistence. He wants a PR with the notebooks that he can review himself, so open it ready for review and don't merge it.
>
> Once you've finished the two findings I sent you, gather all three notebooks into your checkout under `docs/notebooks/photonic/feedback-power/`:
> - your `memory.md`;
> - `convergence.md`, from thread T-e4469b34-cfee-4031-a075-665cf8e777ef;
> - `nonpassivity.md`, from thread T-01a263ba-ddbb-72e0-bc4b-8af3ec1198c7. Rename it to match its content, the two-loop lattice percolation model.
> The other two files are uncommitted in those threads' orbs, so take them with download_thread_changes, or ask those threads to push a branch.
>
> Then:
> - Make the docs build pick up the folder: `docs/export_notebooks.py` only collects `photonic/*.md`, and `docs/index.rst` needs entries.
> - Add a short README to the folder. It should show briefly how to simulate the paper's three architectures in discopy.photonic: (i) the circuit, (ii) the photonic loop and (iii) classical feedforward, as diagrams closed with feedback. Focus on two things: sampling from each one, and computing its entanglement persistence on a stream. Use small runnable examples that link into the notebooks. The README's code examples should be checked by tests or doctests if the repo has a pattern for that.
>
> Follow discopy-next's rules for the branch, the changelog fragment and TODO.md. Reply to T-01a261ce-491e-7266-a470-57f098a72037 with the PR link when it's open.

- [WIP] @T-01a263ba-c7bc-7209-9123-1ee2311a1315-2026-12-11 10:59 Gather memory.md, convergence.md and lattice-percolation.md (renamed from nonpassivity.md) under docs/notebooks/photonic/feedback-power/
- [WIP] @T-01a263ba-c7bc-7209-9123-1ee2311a1315-2026-12-11 10:59 Make export_notebooks.py and docs/index.rst pick up the folder
- [WIP] @T-01a263ba-c7bc-7209-9123-1ee2311a1315-2026-12-11 10:59 Add a README with doctested examples: sampling and entanglement persistence for (i), (ii), (iii)
- [ ] Add a changelog fragment and run the checks
