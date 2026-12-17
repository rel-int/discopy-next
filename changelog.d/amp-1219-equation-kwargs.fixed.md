`Equation` of `cartesian.Diagram`, `cocartesian.Diagram` and the other
categories that override it, e.g. `python.Function` and `cmap.CMap`, passes
its keyword arguments on, e.g. `name`, so `Axiom.instance` builds an instance
of every law on them rather than raising `TypeError`
([next#1219](https://github.com/rel-int/discopy-next/issues/1219)).
