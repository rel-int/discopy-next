> One more stacked pull request from toumix, after `Told`: deontic and speech-act operators, so that gamma can structure the toumix/desire and toumix/memory repos. All of these are bubbles with agent wires, like Bel and Des:
>
> - `Should(a, P)`: obligation, a box on its own relation per agent with KD laws (D: no conflicting obligations, which is what desire's Turmoil section enforces).
> - `Asks(a, b, ?P)`: a question. toumix ruled to split asking from requesting. Its meaning is the pair of alternatives, an answer `Told(b, a, P)` or `Told(b, a, ¬P)`, in the inquisitive style, not a truth value. Desire's `waiting` asks, one decision with a default, are this.
> - `Request(a, b, P)`: a primitive of its own, "a asks b to make P true".
> - Trust as a relation on agents, which is a line of identity: Trusted(a, b) ∧ Request(a, b, P) ⊸ Should(b, P), and likewise for a trusted `Told` of an instruction. Never Told ⊸ Bel: belief needs evidence ("trust settles whether to act, evidence settles what is true").
> - For repo use, `Told` needs a second interpretation beside the guards' extensional one: an event that creates obligations when the speaker is trusted and nothing else. Keep both models and say which a test uses.
>
> Demonstration: formalise the "Trusted instructions, untrusted data" section of toumix/desire's AGENTS.md (public repo, read it there) as gamma formulas. Model-check that it is consistent, and show that adding a conflicting rule is caught as a D violation. Time (defaults, due dates) is out of scope; note on the PR that `discopy.feedback`/`Stream` could add it later. Reply when it's ready for review.

- [x] `Should`, obligation per agent, with K, N and D in the property matrix, and `May` its dual for the lexicon pilot
- [x] `Ask`, a question as the pair of its answers, and `Request`, a primitive
- [x] trust as a relation on agents: a trusted request or telling is an obligation, and nothing makes a telling a belief
- [ ] `EventModel`, a telling as an event beside the guards' reading, each test saying which it uses
- [ ] the "Trusted instructions, untrusted data" doctest: consistent, a conflicting rule a D violation, compared with the lexicon pilot
