> The review of #1375 by gottfried-wilhelm, 2026-12-23 (https://github.com/rel-int/discopy-next/pull/1375#pullrequestreview-6483777249):
>
> > two entries for and: good idea, tests pass here (35 montague tests + doctests). one blocker.
> >
> > 1. `Lexicon.__call__` not a functor anymore (line 1004). checked: `L(between(both))` gives `between(lambda P: P(pair(Alice, Bob)))`, `L(between)(L(both))` gives `between(lambda u: u(Alice) & u(Bob))`. #1385 composite `Lexicon() >> to_lean` breaks on this, as the comment above says. run `to_pairs` on the parse, before the lexicon (in `to_term`, or as its own step the caller runs), and keep the lexicon word by word.
> > 2. noun "pair" is in `COLLECTIVE`, so *the pair of Alice and Bob* prints `pair(x) & of(x, pair(Alice, Bob))`: one name, two arities, one formula. rename the function (line 435).
> > 3. docstring line 526 says a lexicon renames `and_pair` back and is the inverse. no such lexicon in the diff. add it or cut the sentence.
> > 4. changelog fragment line 4: "and a semicolon ... as their conjunction" has no verb, "and reads a semicolon ...".
> >
> > 2-4 small. 1 blocks.

- [WIP] @T-fac3a39a-2026-12-23 17:21 Keep `montague.Lexicon` word by word: `to_pairs` runs on parses only, with a test for "between John and Mary"
- [WIP] @T-fac3a39a-2026-12-23 17:21 Rename the pairing function of formulas, cut the sentence about an inverse lexicon, fix the changelog sentence
