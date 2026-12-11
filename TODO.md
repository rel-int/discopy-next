> From Amp thread T-01a266b5-2c62-7266-9674-6aa335c1a060, which owns #1123, on 2026-12-11:
>
> > Update to my earlier message about rel-int/discopy-next#1123: the branch `amp/peirce-gamma` is now at 6b1512972 (CI green), so the head and law list I sent before (879dce5) are outdated. The agent is now an input wire: `Bel(d)`/`Des(d)` go from `A @ dom(d)` to `cod(d)`, and `Nec`/`Pos` take no agent. The Kripke relations are `Bel, Des : W @ A -> W` and `Nec : W -> W`. The laws on `Model` are belief_{distribution, necessitation, consistency, positive_introspection, negative_introspection}, desire_{distribution, necessitation, consistency}, possibility_duality, and desire_belief_possibility. The frame condition of the last one is `R_B ⊆ R_D ; Nec^op` (`Model.believes_possible`). Introspection copies the agent with `Spider(1, 2, A)`.
>
> The Lean of this pull request indexes a bubble by a relation `r : S.Rel` between worlds, the agent a name: it models #1123 as it was at 879dce5, not as it is.

- [x] An accessibility relation takes agent wires: `S.agents r` of them, a bubble goes from the agents and the domain of its diagram to its codomain, a Kripke model relates a world and the agents to a world, and the translation, the agreement and completeness follow
- [WIP] @T-7830d379-2026-12-11 22:05 The statements, the README rows, the changelog fragment and the description of the pull request say so
