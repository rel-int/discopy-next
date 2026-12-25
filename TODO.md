> Autoformalise chapter 2, "Abstract linear algebra", of Heunen and Vicary's lecture notes on categorical quantum mechanics, for Giovanni De Felice. Follow the brief: https://ampcode.com/artifacts/categorical-quantum-mechanics-agent-brief-327bb000-1906-44fb-bee8-088747f6ec2c
>
> Budget: $14 at list prices and 2.5 machine hours.
>
> Central theorems, in this order: 2.2 and 2.4 (scalars), 2.10 and 2.11 (biproducts determine superposition, matrices), 2.18 and 2.19 (adjoint of a matrix), 2.22 (Born rule), 2.24 and 2.25 (dagger kernels), then what the budget allows. Much is in Mathlib and in rel-int/wiki#379, #373 and #364. Modules: discopy.cat, biproduct, matrix, tensor. DisCoPy lacks dagger kernels and the Born rule: add a module only if it implements something tested.
>
> Do the work yourself, without starting other threads.

- [x] Prove chapter 2's central theorems in Lean on rel-int/wiki and have a second model check the statements
- [WIP] @T-01a2ad1b-3a44-71fb-929f-a300cacb949e-2026-12-25 13:39 discopy.kernel.dagger_kernel with tests, and Lecture notes sections in cat, biproduct, matrix and tensor
