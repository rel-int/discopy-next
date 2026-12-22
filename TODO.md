> Fix #1282: `tensor.Diagram.foliation_idempotence` fails, since `is_causal` reads the order of the boxes, which hypergraph equality ignores.

- [ ] `foliation` reads the hypergraph when it is acyclic, sorting its boxes topologically
- [ ] Remove the failing declaration on `tensor.Diagram` and its message
- [ ] Regression and changelog fragment
