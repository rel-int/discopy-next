# A generator takes the premises of its rule

## Context

[`2026-12-10-a-functor-is-the-fold-of-a-presentation.md`](2026-12-10-a-functor-is-the-fold-of-a-presentation.md)
made a box the conclusion of a rule on premises it gives back, which a functor maps by their
sorts. Twenty classes gave them back by hand: each stated one correspondence three times, the
rule in `discopy.abc` from premises to conclusion, its constructor from arguments to box and a
`premises` property from box back to premises, with `serialised_attrs` and `__getnewargs__` as a
fourth and fifth. The properties existed because the constructors did not take what the rules
take: `Cup(left, right)` concludes `counit(x)`, `Braid(left, right, is_dagger)` concludes
`atomic_braid(x, y)` or, swapped, `atomic_inverse_braid(x, y)`, and `Curry(arg, n, left)` concludes
`curry_left(f, exponent)` or `curry_right`, with a count where the rule takes an object.

daydream6728 asked on 2026-12-14, on `Curry.rule` and `Curry.premises`: "looks like glue code
between factories and boxes, could it be possible to unify them? at what cost?", and accepted
one class per rule whose constructor is the rule's signature.

## Decision

- **The constructor of a generator is the signature of its rule**: its parameters by the names
  of the rule, its fields those same names, e.g. `Cup(x)`, `Braid(x, y)`, `Twist(x)`,
  `Copy(x, n)`. This is the rule of
  [`2026-11-30-a-box-constructor-takes-its-fields.md`](2026-11-30-a-box-constructor-takes-its-fields.md)
  with the premises for fields.
- **`testable.Generator` derives the rest from the rule**: the constructor itself, the `rule`
  of the class, a constant, its `premises`, its `serialised_attrs` and its `boundary`, read off
  the sequent of the rule by `Rule.boundary`, which binds the variables of the sequent by
  unification and checks that a variable of sort `Atom` is atomic. A class writes only what the
  rule does not say, e.g. how it is drawn, `draw_as_braid = True`.
- **A dagger concludes the inverse rule on the same class.** `@Diagram.factory(atomic_braid,
  atomic_inverse_braid)` names the rule the dagger of a box concludes: `Braid(x, y).dagger()` is
  `Braid(x, y, is_dagger=True)`, from `y @ x` to `x @ y`, the conclusion of
  `atomic_inverse_braid(x, y)`, so that the premises of a box and of its dagger are the same. A
  dagger whose generator names no inverse concludes no rule and is a generator to a functor.
- **A generator reads its old fields off its boundary.** `cat.Box.upgrade` takes the fields of
  a tree or a pickle written by an older version to those the constructor takes now, and
  `from_tree` and `__setstate__` read through it. A generator does so once for all, by
  `Rule.match`, the converse of `Rule.boundary`: the premises are what the old boundary binds.

## Consequences

- The printed names follow the constructors, `Cup(n)` rather than `Cup(n, n.r)`, and so do the
  doctests and tests that print or build them. `Cup(x, y)` and `Cap(x, y)` still build, with a
  `DeprecationWarning`, so that code outside the repo does not break silently. A cup of a codomain, e.g. `Tensor.Cup`, takes one
  type too, since `rigid.nesting` builds cups and caps from one.
- A cup with the adjoint on the wrong side, which a pregroup diagram accepted as a box, is no
  conclusion of any rule: it is a swap followed by a cup, `Swap(n, n.l) >> Cup(n.l)`.
- A pivotal cup or cap still concludes no rule: a functor out of a pivotal category need not send
  `x.l` to the left adjoint of the image of `x`, e.g. into the intertwiners of a Hopf algebra
  whose antipode does not square to the identity, where left and right duals differ. It waits
  for a rule of `PivotalCategory` of its own.
- Still to move: `Permutation(xs, doms)`, `Spider(x, m, n)`, one class each for the evaluation,
  the currying, the trace and the feedback on either side, and the boxes that conclude a rule on
  a morphism, `Head`, `FollowedBy`, the delayed boxes and `Timed`, which conclude `delaying` when
  delayed and need a ruling of their own.

## Status

Accepted, 2026-12-14, on daydream6728's approval; carried out on the branch
`amp/rule-constructors`.
