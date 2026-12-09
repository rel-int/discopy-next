import DisCoLean.Monoidal.Diagram
import DisCoLean.Cat.Congruence
import DisCoLean.Mathlib.CategoryTheory.Extrinsic.Monoidal

/-!
# Diagrams up to interchange

A level compares its diagrams up to local steps on consecutive layers, see
`Cat.Congruence`. `monoidal` has one, the interchange law, as
`monoidal.InterchangeEquation`: a layer `l ⊗ m` is `l` then `m`, and `m` then
`l`. A level below adds its own steps and inherits the instance of this file:
the laws of `abc.MonoidalCategory` are proved once, from the interchange step
alone, for every level.
-/

namespace DisCoLean.Monoidal

open CategoryTheory Extrinsic

variable {S : Signature} {P : Type} [Monoid P] [Plumbing S P] [DecidableEq P]

/-- The interchange law, as steps on layers. -/
inductive Layer.Interchange : List (Layer S P) → List (Layer S P) → Prop
  | left (l m : Layer S P) : Interchange [l.tensor m] [l.whisker 1 m.dom, m.whisker l.cod 1]
  | right (l m : Layer S P) : Interchange [l.tensor m] [m.whisker l.dom 1, l.whisker 1 m.cod]

/-- The steps a level compares its diagrams up to, the interchange law among
them: the axioms its plumbing does not absorb. -/
class Congruence (S : Signature) (P : Type) [Monoid P] [Plumbing S P] [DecidableEq P] extends
    Cat.Congruence (Layer S P) where
  interchange {ls ls' : List (Layer S P)} : Layer.Interchange ls ls' → Step ls ls'

/-- `monoidal` compares diagrams up to interchange alone. -/
@[reducible] def Congruence.interchangeOnly (S : Signature) (P : Type) [Monoid P] [Plumbing S P]
    [DecidableEq P] : Congruence S P where
  Step := Layer.Interchange
  interchange h := h

instance [DecidableEq S.Ob] : Congruence S (Ty S) := .interchangeOnly S (Ty S)

namespace Diagram

  variable [Congruence S P]

  /-- The laws of `abc.MonoidalCategory` up to the steps of the level. Those of
  `abc.Category` are `Cat.Arrow.category`; `tensor_comp` is the interchange
  law, and the others hold on the nose. The unit laws are proved, by
  induction on the typing of a diagram. -/
  instance category : ExtrinsicMonoidalCategory (Ty S) (Diagram S P) where
    toExtrinsicCategory := Cat.Arrow.category
    tensor f g := ⟨tensor f.val g.val, Typing.tensor f.property g.property⟩
    tensor_congr := sorry -- induction on `Arrow.Rel`: whiskering a step is a step
    tensor_id A B := Cat.Arrow.Rel.of_eq <| by
      show (⟨[] ++ [], 1 * A * B, A * B * 1⟩ : Diagram S P) = ⟨[], A * B, A * B⟩
      rw [List.append_nil, one_mul, mul_one]
    tensor_comp := sorry -- induction on the derivations of `g` and `h`, by `interchange`
    tensor_assoc := sorry -- on the nose, by `Layer.whisker` twice
    one_tensor f := Cat.Arrow.Rel.of_eq <| by
      obtain ⟨f, hf⟩ := f
      show Cat.Arrow.mk ([] ++ (whisker 1 f 1).inside) (1 * 1 * f.dom) (whisker 1 f 1).cod = f
      rw [whisker_one_one hf, List.nil_append, one_mul, one_mul]
    tensor_one f := Cat.Arrow.Rel.of_eq <| by
      obtain ⟨f, hf⟩ := f
      show Cat.Arrow.mk ((whisker 1 f 1).inside ++ []) (whisker 1 f 1).dom (f.cod * 1 * 1) = f
      rw [whisker_one_one hf, List.append_nil, mul_one, mul_one]

end Diagram

end DisCoLean.Monoidal
