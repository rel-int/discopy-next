> From @toumix (https://ampcode.com/threads/T-01a29eaf-9123-738d-9f9e-a00460850150):
>
> > 1 yes "and" is a tricky bastard to formalise and it can mean tuples or conjunction depending on context, hence it should have two different entries in the lexicon
>
> The prompt of this branch, verbatim, from the agent thread https://ampcode.com/threads/T-01a29e9b-60ae-76f5-90c8-d3ec7a305870:
>
> > Alexis (@user_01M60ZNDDTYM6A278J514WBXK5) was asked whether reading "A and B" as one thing that is both A and B is always wrong. He answered in https://ampcode.com/threads/T-01a29eaf-9123-738d-9f9e-a00460850150:
> >
> > "1 yes "and" is a tricky bastard to formalise and it can mean tuples or conjunction depending on context, hence it should have two different entries in the lexicon"
> >
> > Give "and" those two entries in rel-int/discopy-next, one for tuples and one for conjunction. No other thread is building this.
> >
> > What the parse review thread found, for you to check:
> > - On `main`, `english()` in `discopy/montague/__init__.py` has one entry for "and", `coordinate("and")`, which is always conjunction, pointwise.
> > - On two nouns it gives one thing that is both: "being and nothing vanishes" becomes `E.exists(lambda y: being(y) & nothing(y) & vanishes(y))`.
> > - On two noun phrases it says the claim of each separately. That is right for "Alice and Bob sleep", but "the relationship between A and B" needs a tuple.
> > - A lexicon picks the first entry whose semantic type fits, so two entries of the same type need something else to choose between them. This is the real design question.
> > - It found no tuple in `discopy.peirce.beta`; `lambek.abstract` has `Tuple`.
> >
> > Examples: 150 of the 1,130 parsed sentences of arXiv:2505.05306 join two bare nouns this way (https://ampcode.com/threads/T-01a29ed6-9b2a-7317-adbb-11873d49915f, rel-int/wiki#286), and `content/alexis/nlab/suspected.json` on rel-int/wiki#293 lists 37 more places.
> >
> > Alexis's other decisions: Bobcat alone goes from a sentence to its abstract term, so don't rewrite its parses. The lexicon is many-sorted. Every arrow of the pipeline should be a lexicon that can run both ways. Some of these errors may lie in Bobcat's derivation, where no lexicon entry can help, so say how many the two entries fix and how many they can't.
> >
> > Start with a short design and three or four real sentences, before and after. When a choice is easy to undo, take the most sensible option, note it for Alexis and carry on, because the team is going on holiday. Then measure both texts: sentences fixed, sentences made worse, and formulas gained or lost. Check that ordinary conjunction still works.
> >
> > These open pull requests touch the same area, so check them for conflicts: rel-int/discopy-next#1333, #1340, #1347 and #1364. Thirty paper agents are told not to propose their own "and", so when yours works, tell https://ampcode.com/threads/T-a0aa9335-d255-4d63-97de-01d1f9004066, which maintains their brief.
> >
> > Your limit is 2 orb hours and $30 at list prices, whichever comes first, from the $1,000 Alexis set for agents before the next meeting.

- [WIP] @T-fac3a39a-2026-12-23 16:36 A tuple entry for "and", `montague.pairing`, chosen by the word that takes the coordination, with tests
- [ ] Measure both texts: sentences fixed and made worse, formulas gained and lost, what neither entry can fix
