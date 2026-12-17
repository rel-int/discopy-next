`Category.ax`, `Category.cut` and `MonoidalCategory.mix` declare the typing
rules of `id`, `then` and `tensor` with `@rule(method=...)`. `@unbiased`
lets `cut` and `mix` take one or more arrows while keeping their typing
rules binary ([next#1246](https://github.com/rel-int/discopy-next/pull/1246)).
