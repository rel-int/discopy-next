`Category.ax`, `Category.cut` and `MonoidalCategory.mix` are no longer
methods: their typing rules are declared on `id`, `then` and `tensor` with
`@rule(name=...)`, and read as `Category.rules["cut"]`. `@unbiased` keeps
the rules binary while `then` and `tensor` take any number of arrows
([next#1246](https://github.com/rel-int/discopy-next/pull/1246)).
