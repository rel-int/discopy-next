The functors of `braided`, `pivotal`, `ribbon`, `compact`, `frobenius`, `copydiscard`, `comarkov`
and `biproduct` no longer override `__call__`: a subclass that called one of them by name,
e.g. `ribbon.Functor.__call__(self, other)`, calls `super().__call__(other)` instead
([next#1099](https://github.com/rel-int/discopy-next/pull/1099)).
