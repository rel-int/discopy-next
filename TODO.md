> for now, aside from ABC and rewriting, only premonoidal diagrams are formalised in lean, start a thread to formalize all the other free diagrams (starting small, let's say with monoidal). discolean's file and type structure should match that of discopy. the diagram implementations themselves should be completely constructive (no prop, no quotient, only subtypes and results about normalization), loosely matching the python code (abstracting away idiosyncracies and QoL features) while keeping its theoretical essence. suggest a good revised scaffolding of discolean, and start working on the encoding of monoidal diagrams, and comparison up to interchange.

- [x] Propose a revised scaffolding of discolean mirroring discopy's modules and types, and agree it before moving any file
- [x] Diagram.interchange of two adjacent layers, as monoidal.Diagram.interchange, with its inverse and the relation it generates
- [x] Interchange is a congruence and the interchange law holds up to it for any two diagrams
- [x] The orbit of a diagram under interchangers, as InterchangeEquation.orbit, complete and decidable
- [ ] A normal form: equal normal forms if and only if equal up to interchange
- [ ] Restate the main theorems in Statements, audit them, document in the README, add a changelog fragment
- [x] Merge latest origin/main and adapt the DisCoLean architecture to the factory refactor, preserving the pushed prototype
- [x] scaffold the hierarchy for diagrams up to symmetric
- [x] Implement this contract through symmetric, and figure out a way to account for 2-categories and coloured regions. it should make use of the same idea that discopy uses, where object structure is categorified by default (over a single object for 1-categories) which can be used to represent coloured wires for 2-categories
- [x] Rewrite `cat` and `monoidal` on the architecture of `Mathlib/CategoryTheory/Extrinsic/`, with the oracle
- [x] Prove the laws of `Diagram.category` (`tensor_congr`, `tensor_comp`, `tensor_assoc`) and `Monoidal.coherence`, with no `sorry`
- [ ] Prove that the programs of `Monoidal/Normalisation.lean` compute the relation: `interchangeEquation_iff`, `normalising`
- [x] The levels up to `compact` on the architecture, each with its signature, its axioms and its coherence proved for types as plumbing: `spacial`, `braided`, `balanced`, `symmetric`, `rigid`, `pivotal`, `ribbon`, `compact`
- [x] `symmetric.Permutation` as plumbing, and Moore's presentation of the symmetric group admitted on Mathlib alone
- [ ] The steps of symmetric diagrams with permutations as plumbing, and that they are equivalent to those whose swaps are boxes, from Moore's presentation
- [ ] The plumbing of the other levels, each with the theorem it admits: `BraidWord`, `TemperleyLieb`, `Tangle`, `Brauer`
- [ ] The braided, symmetric and rigid categories of Mathlib that the levels present
- [ ] `symmetric` on the architecture: permutations as plumbing, its steps, `ExtrinsicSymmetricCategory`
- [ ] `feedback` on the architecture, then the staircases, the terms and `ABC.lean` of `main`
- [x] `abc.PremonoidalCategory`, the parent of `MonoidalCategory` that holds its laws but bifunctoriality, and a rule typing the tensor of a `ColouredMonoid`
- [x] `discopy.lean` prints one file per class under `DisCoLean/ABC/`: the extrinsic class with its laws as fields up to its `Setoid`, its objects a generated `ColouredMonoid`
- [x] The free monoidal category on generators in `DisCoLean/Mathlib/`, as Mathlib's `FreeMonoidalCategory` with one more constructor, and its `project`
- [ ] Monoidal coherence as an equivalence of categories from the free monoidal category to `Cat (Diagram S)`, for one colour, deleting the extrinsic `Cat.Free`, `Monoidal.Free`, `Monoidal.Functor` and `ExtrinsicMonoidalCategory`
- [ ] `abc`: abstract `braid_inverse` and `twist_inverse` with a dagger mixin, and the laws of `Pregroup`
- [ ] The levels up to `compact` on the generated classes: each Mathlib-style class Mathlib lacks, its free category, the bridge and the coherence statement, the hard theorems admitted and cited
- [x] Prove `Formal.eval_full_faithful`, the strictification of formal objects, so that `Formal.coherence` has no `sorry`; then delete `Monoidal.Free`, `Monoidal.Functor`, `Cat.Free` and `ExtrinsicMonoidalCategory`
- [ ] Decide whether `Monoidal.Free` and `Monoidal.Functor` stay: `Formal.coherence` factors through them, so deleting them means reproving `Monoidal.free` on formal morphisms directly

