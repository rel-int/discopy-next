> > P2: This line says the ZW completeness is 'a draft outside the library', but the PR proves it inside `DisCoLean/ZW/` (...). Replace the clause with 'sound, universal and complete'.
>
> — cubic-dev-ai, https://github.com/rel-int/discopy-next/pull/1101#discussion_r4916071983
>
> > P2: This presents the rules as the thesis's Definitions 5.3 to 5.9 without qualification. (...) Add that caveat here, or say that the Theorem 5.27 result holds for the transcribed rules.
>
> — cubic-dev-ai, https://github.com/rel-int/discopy-next/pull/1101#discussion_r4916072001
>
> > P3: The header promises that each theorem names the broken implementation it rules out, but many theorems here have no 'Rules out:' clause. Either add the clause to each theorem or soften the header wording.
>
> — cubic-dev-ai, https://github.com/rel-int/discopy-next/pull/1101#discussion_r4916072010
>
> > P3: This is the interchange law for the strict monoidal category formalized here, not a premonoidal category; update the docstring terminology.
>
> — cubic-dev-ai, https://github.com/rel-int/discopy-next/pull/1101#discussion_r4916072018
>
> > P1: The lambda passed to `St.layer_of_head` has six positional binders (...) this proof would fail to elaborate.
>
> — cubic-dev-ai, https://github.com/rel-int/discopy-next/pull/1101#discussion_r4916071929

- [WIP] @T-01a2744a-2026-12-14 16:21 AGENTS.md: the ZW calculus is sound, universal and complete
- [WIP] @T-01a2744a-2026-12-14 16:21 README: the rules are transcribed from Defs 5.3-5.9, with eq. (5.3) for frm/frm' and m mirrored, and no person has checked the transcription
- [WIP] @T-01a2744a-2026-12-14 16:21 Soften the Statements/ZW.lean header, and say strict monoidal in the interchange docstring
- [WIP] @T-01a2744a-2026-12-14 16:21 Reply on the Cap.lean thread: CI's lean job elaborates the proof
