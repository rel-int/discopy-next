`hypergraph.TermBase.str_transparency` is declared broken for the terms of
a category other than `hypergraph.Diagram`, e.g. one `Diagram.to_term` reads
from a ZX diagram: it raises `AxiomFailure` with the reason, rather than a
`TypeError` about mixed categories or a false equation.
