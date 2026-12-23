> spawn a thread to parse latex formulae and incorporate their parse into bobcat

- [x] Compare the existing LaTeX parsers on one paper
- [x] A grammar of formulae whose readings are Bobcat derivations
- [x] Put the parse of a formula in the place of its word in Bobcat's derivation
- [x] Let Bobcat choose between a noun and a sentence for a formula that can be either
- [x] Add the forced sentence reading as an option of `derive`, off by default
- [x] Read `:=`, upright names, primes on accents and, when the paper declares it, products by juxtaposition
- [ ] Alexis rules on forcing the sentence reading after *if*, *then*, *that*
- [ ] Alexis agrees with the approach and confirms the public names
- [ ] Bind the variables of `\exists x.`, `\{x \mid ...\}` and `\bigcup_{i \in I}`
- [ ] Read a formula after *the inclusion* or *the equation* as the noun, not its left side
