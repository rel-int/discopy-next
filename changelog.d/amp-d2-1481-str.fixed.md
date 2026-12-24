The string of a term of a category other than `hypergraph.Diagram`, e.g. one
`Diagram.to_term` reads from a ZX, tensor or markov diagram, reads back in its
`str_environment`: it names its binders, e.g.
`Kappa[quantum.zx.Diagram]((x0, ), ...)`, and the application of a box that
is not a hypergraph box, rather than binding its variables by its types,
which built terms of `hypergraph.Diagram`. The strings of
`hypergraph.Diagram` terms are unchanged.
