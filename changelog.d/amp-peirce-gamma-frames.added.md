The laws of a frame of Peirce's gamma graphs with no bridge law and no trust
are complete in `discolean/`, `complete_frame` in `Gamma/Completeness.lean`:
each relation with any of the laws D, 4 and 5, e.g. KD45 for belief and KD
for desire, for the Kripke models with a constant domain whose relations are
serial, transitive and Euclidean as the frame says. The three laws are
canonical, `Gamma/Frames.lean`, and so is the law `trusted_request`, a
trusted request, or telling, being an obligation: obligation, KD, and trust
are complete for their frame condition, for countably many boxes,
`deontic_complete` in `Gamma/Agents.lean`. The three laws of `Tell` are
derived, `Gamma/Tell.lean`. The bridge law `desire_belief_possibility` is
complete for the Kripke models in which it holds, `complete_of_satisfies`,
and so is the whole theory of agents, `agents_complete`, and not for those
that obey its frame condition, `bridge_incomplete` in `Gamma/Bridge.lean`,
with or without KD45 and KD
([next#1142](https://github.com/rel-int/discopy-next/pull/1142)).
