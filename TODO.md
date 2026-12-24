> From @toumix (https://ampcode.com/threads/T-01a29eaf-9123-738d-9f9e-a00460850150):
>
> > 1 yes "and" is a tricky bastard to formalise and it can mean tuples or conjunction depending on context, hence it should have two different entries in the lexicon
>
> The prompt of this branch, verbatim, from the coordinating agent thread https://ampcode.com/threads/T-01a29e9b-60ae-76f5-90c8-d3ec7a305870:
>
> > Thanks, this is clear. The coordinator's default is yes: build the rule you chose, as a draft pull request on top of #1375, with tests. This is easy to undo and is not Alexis's decision. #1375 stays unchanged, nothing gets merged, and the new public name is provisional until he approves it.
> >
> > Leave out the 11 new words, as you suggest. Dropping *form* from the word list is fine in the draft, if you list it as a change to #1375's behaviour.
> >
> > Then run the rule, instead of reading by hand, on about 100 fresh errors from wiki#393 that you haven't looked at, and on about 40 fresh parses that the review passed. Report how many get better, get worse or stay the same, next to your estimate of 69 in 100. If it does clearly worse than that, say so and stop without tuning it on the fresh sample.
> >
> > The limit is $10 and 1.5 machine hours, on top of what you had.
>
> The rule the prompt refers to: "and" between two nouns claims the sentence of each by default, and is the pair only where a word asks for it. The listed words are also found past modifiers, "not", plurals and names listed after a noun.

- [WIP] @T-fac3a39a-2026-12-24 18:40 The rule: `to_each` and the wider reach of `to_pairs`, with tests
- [ ] Run it on fresh errors and fresh passed parses of wiki#393, after freezing the code
