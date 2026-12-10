# Monoidal categories are premonoidal

## Context

`abc.MonoidalCategory` stated seven laws, and `monoidal.Diagram` declared one of them,
`bifunctoriality`, failing: two boxes side by side are drawn one above the other, and the two
orders are different diagrams, equal only up to `Diagram.interchange`. The six laws left are
those of a strict premonoidal category, which `tensor_whiskering` said in its docstring and no
class said. The Lean package stated them as a theory of its own, `ABC.monoidal`, generated from
the `failing` declaration of one module. While planning the Lean classes generated from `abc`
([#670](https://github.com/rel-int/discopy-next/issues/670)), daydream6728 was asked on
2026-12-10 "Does `abc` get a `PremonoidalCategory` as the parent of `MonoidalCategory`?" and
ruled "yes".

## Decision

- `abc.PremonoidalCategory` is a `Category` with a `tensor` of objects and of morphisms and the
  laws `tensor_unitality`, `tensor_associativity`, `tensor_unit`, `left_whiskering`,
  `right_whiskering` and `tensor_whiskering`, with the rule `mix`.
- `abc.MonoidalCategory` is a `PremonoidalCategory` that adds `bifunctoriality`, and nothing
  else.
- `abc.ColouredMonoid.product` is the rule that types the tensor of a coloured monoid, as `cut`
  types its composition, so that the objects of a category are stated as any other class is.

## Consequences

- Every class below `MonoidalCategory` is a `PremonoidalCategory`, and no module changes what
  it declares: `monoidal.Diagram` still declares `bifunctoriality` failing.
- The types of a diagram are also derived by `product`, which is their `cut`: the strategy of
  `monoidal.Ty` draws the same types, with the two rules in place of one.
- A category whose tensor does not interchange, e.g. one with effects, can declare
  `PremonoidalCategory` instead of declaring a law of `MonoidalCategory` failing. None does
  yet.
