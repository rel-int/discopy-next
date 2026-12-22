> Fix a bug in rel-int/discopy-next: `Formula.to_lean` in `discopy.peirce` prints a dotted Lean name as a single quoted name, so it does not refer to the declaration. Alexis (toumix) asked for this fix. Do the work yourself, don't start other threads.
>
> Reproduced on `origin/main` at 44849514d:
>
> ```python
> from discopy.peirce import beta
> D = beta.Sort("Declaration")
> P = (D >> beta.Prop)("proved")
> P(D("DisCoLean.Statements.ZW.complete")).to_lean()
> # proved «DisCoLean.Statements.ZW.complete»
> ```
>
> In Lean, `«A.B»` is one name component containing a dot, not `B` in namespace `A`. I know this from reading and did not compile it, so please confirm with a real Lean run. The cause is `lean_name` in `discopy/peirce/alpha.py`, which quotes anything that is not a Python identifier. `beta.py` also uses it for sort names and bound variables.
>
> We want this because the plan is to use full Lean declaration names as constants in formulas.
>
> A name with a dot is not always a Lean path, so these need care:
> - constants such as `Thm 5.27` or `2505.05306` name papers and theorems, and should stay one quoted name
> - a component may itself need quoting, e.g. a keyword or a hyphenated one
> - a bound variable cannot be dotted in Lean
> - `lean_name` prefixes logical constants with `atom:` so that they do not capture Lean's own, and doubles an existing prefix so that distinct names stay distinct; keep both properties
>
> If there is no rule on the string alone that you trust, say so and propose the smallest explicit alternative. `discopy/lean.py` has its own name quoting; I have not checked whether it has the same problem.
>
> The bug came up while writing https://ampcode.com/artifacts/knowledge-as-gamma-diagrams-48079f27-b3ea-4e74-99e0-c38997dd5d8c. Another thread is fixing `to_formula` in the same `alpha.py`; that is a separate change.

- [x] print a dotted constant or sort as a Lean path, keep variables and other names one quoted name
- [x] rename a bound variable that would capture a constant or its namespace
- [ ] check the output in a real Lean run
- [ ] changelog fragment
