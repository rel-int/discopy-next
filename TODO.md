> Review 6304222315 by cubic-dev-ai[bot] on 2a0ac5d5, 3 issues found across 5 files:
>
> 1. `changelog.d/amp-lamping.added.md:9` [P2] This entry says readback works 'reduced or not', but the PR description lists a known gap: readback for nets containing only level-indexed fans (#1112). Add that limitation here so users do not rely on it.
>
> 2. `discopy/interaction.py:2766` [P2] `execute` treats the agent-crossing limit as the number of loop iterations, so it never checks for a boundary exit after the limit is reached. `max_steps=0` therefore fails on an agent-free net, and `max_steps=1` fails after one permitted crossing; check for the boundary before rejecting the next agent.
>
> 3. `changelog.d/amp-lamping.added.md:1` [P3] This fragment is one long run-on sentence that stacks many clauses, so the user-facing change is hard to pick out. Split it into two or three shorter sentences, each naming one addition.

- [WIP] @T-d2821982-2026-12-11 18:30 `Rewriter.execute` lets a token exit after exactly `max_steps` agents: look for the boundary before rejecting the next agent, with a test that fails first
- [ ] the changelog fragment in three sentences, one per addition, saying `readback` does not read a net of level fans alone (#1112)
