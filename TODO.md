> gottfried-wilhelm on discopy/lambek/categorial/__init__.py:274
> 
> capture. `run` gets `_` and lands on an inner binder already called `run_`:
> 
> ```python
> X = Ty("X")
> run = (X >> X)("run")
> g = (((X >> X) >> (X >> X)) >> (X >> X))("g")
> t = g((X >> X)(lambda run: X(lambda run_: run(run_))))(run(X("z")))
> print(t.judgement())
> # ⊢ g((X >> X)(lambda run_: X(lambda run_: run_(run_))))(run(z)): X
> ```
> 
> was `run(run_)`, now prints `run_(run_)`: other term. same for two free variables `run` and `run_` next to a constant `run`, they merge into one context line. fix: keep adding `_` while the name is in `self.names.values()` **or** in the names already in `context` (the renamed variables in scope). abstract uses this too (abstract/__init__.py:657). add this case to `test_judgement`.
> 
> gottfried-wilhelm on discopy/lambek/categorial/__init__.py:357
> 
> nit: quoted in context, bare in term. `(Y >> X)("c")(Y("a, b")).judgement()` ends `⊢ c(a, b): X`, which reads as two arguments. quote it in the term too (Label.__str__ could do it), or say in the docstring the term keeps raw names.
> 

- [WIP] @T-8a960284-2026-12-23 16:40 Rename a bound variable without capturing another one in scope
- [WIP] @T-8a960284-2026-12-23 16:40 Quote a name with a comma in the term as in the context
