`abc.DoubleCategory`, double categories and their axioms: a `Category` of
squares for `>>`, between arrows `dom` and `cod`, with a second composition `@`
between proarrows `left` and `right`. `double.monoidal.Diagram` is an instance,
with `unit` for the identity squares on proarrows, the `Equation` of its
insides up to interchange and strategies that draw types and squares of varying
colours. The bound of a type parameter of a law may mention earlier ones, e.g.
`X: Hom[C01, A, B]`, and `testable.Square` is the premise of a square with four
sides
([next#1342](https://github.com/rel-int/discopy-next/pull/1342)).
