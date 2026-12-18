> Start a fresh attempt at what rel-int/discopy-next#833 tried (restrictions of frobenius terms: kappa compiled into the relational machine calculus), from current `main` on a new branch. #833 is being closed unmerged. toumix's verdict on it: "way too sloppy, introducing useless new public names, hardcoding the hierarchy of diagrams into a dict rather than using object oriented subclassing".
>
> So: read #833 and its note in toumix/memory only for the goal, not the code. Express which level a term lives in through the existing class hierarchy (the levels and factories on main, e.g. copydiscard, markov, comarkov, abc categories), never a lookup table. Add as few public names as possible; prefer methods on existing classes, and list any new name in one comment on the PR for toumix's confirmation. Follow toumix/desire's rules and STYLE.md. Keep it small and readable; split into slices if it grows. Open the PR as a draft until ready.

- [x] A relational machine term evaluates under a functor in the domain of the functor, so that a term of a level with no box evaluates there too, and the level's `Hypergraph` refuses what is not its own
- [x] The law `symmetric.TermBase.relational_compilation`: a kappa term of `symmetric` or below compiles to the term of its diagram, which evaluates back to it in its category
- [x] Docs, the ADR of frobenius terms amended, changelog fragment
- [ ] toumix confirms the new names (one comment on the PR)
