import DisCoLean.Graphical.Compact.Term

/-!
# The diagrams of compact closed categories

A wire of a compact closed diagram may start and end on either side, so what an
object term gives is its wires that go forwards and those that go backwards
(`Obj.flat`): the dual swaps the two. A box from `X` to `Y` then takes the wires
of `X` that go forwards and those of `Y` that go backwards, and gives the wires of
`Y` that go forwards and those of `X` that go backwards. So does a diagram, which
is that of a symmetric traced category over the boxes read in this way
(`Signature.flat`), and the diagram of a term is that of its translation by the
Int-construction (`Term.flat`).

`follows_flat` is soundness: the translation of each axiom is an equation between
two-way terms, proved by computing diagrams.
-/

namespace DisCoLean.Graphical.Compact

open CategoryTheory TwoWay

universe u v

/-- The wires of an object term that go forwards and those that go backwards. -/
def Obj.flat {α : Type u} : Obj α → TwoWay α
  | .of a => (.of a, .unit)
  | .unit => TwoWay.unit
  | .tensor X Y => X.flat.tensor Y.flat
  | .dual X => X.flat.dual

/-- The boxes with their inputs and outputs in the direction of the wires. -/
def Signature.flat (S : Signature.{u, v}) : Graphical.Signature.{u, v} where
  Ob := S.Ob
  Box := S.Box
  dom b := .tensor (S.dom b).flat.1 (S.cod b).flat.2
  cod b := .tensor (S.cod b).flat.1 (S.dom b).flat.2

variable {S : Signature.{u, v}}

/-- The translation of a term to a two-way term. -/
def Term.flat : {X Y : Obj S.Ob} → Term S X Y → TwoWay.Hom S.flat X.flat Y.flat
  | _, _, .id X => (TwoWay.Hom.id S.flat X.flat :)
  | _, _, .comp f g => f.flat.comp g.flat
  | _, _, .tensor f g => f.flat.tensor g.flat
  | _, _, .assoc X Y Z => (TwoWay.Hom.assoc S.flat X.flat Y.flat Z.flat :)
  | _, _, .assocInv X Y Z => (TwoWay.Hom.assocInv S.flat X.flat Y.flat Z.flat :)
  | _, _, .leftUnitor X => (TwoWay.Hom.leftUnitor S.flat X.flat :)
  | _, _, .leftUnitorInv X => (TwoWay.Hom.leftUnitorInv S.flat X.flat :)
  | _, _, .rightUnitor X => (TwoWay.Hom.rightUnitor S.flat X.flat :)
  | _, _, .rightUnitorInv X => (TwoWay.Hom.rightUnitorInv S.flat X.flat :)
  | _, _, .braid X Y => (TwoWay.Hom.braid S.flat X.flat Y.flat :)
  | _, _, .unit X => (TwoWay.Hom.unit S.flat X.flat :)
  | _, _, .counit X => (TwoWay.Hom.counit S.flat X.flat :)
  | _, _, .box b => Graphical.Term.box (S := S.flat) b

/-- The diagrams of compact closed categories. -/
abbrev Diagram (S : Signature.{u, v}) (X Y : Obj S.Ob) : Type (max u v 1) :=
  Graphical.Diagram S.flat (.tensor X.flat.1 Y.flat.2) (.tensor Y.flat.1 X.flat.2)

/-- The diagram of a term. -/
def Term.diagram {X Y : Obj S.Ob} (f : Term S X Y) : Diagram S X Y :=
  Graphical.Term.diagram f.flat

/-! ### Soundness -/

section Soundness

  open TwoWay.Hom

  local notation "A" => arrows []
  local notation "X₀" => TwoWay.var 0
  local notation "X₁" => TwoWay.var 1
  local notation "X₂" => TwoWay.var 2
  local notation "X₃" => TwoWay.var 3

  /-- **The translation keeps the axioms**: symmetric traced categories give compact
  closed ones by the Int-construction. -/
  theorem follows_flat {X Y : Obj S.Ob} {f g : Term S X Y} (h : Follows f g) :
      Graphical.Follows f.flat g.flat := by
    induction h with
    | refl => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'
    | comp _ _ ih ih' => exact comp_congr ih ih'
    | tensor _ _ ih ih' => exact tensor_congr ih ih'
    | @id_comp X Y f =>
      let C := arrows [(0, 1)]
      let b := Hom.box [(0, 1)]
      have e := eval_eq (S := S.flat) [X.flat, Y.flat] [(0, 1)] (fun | 0 => f.flat)
        (comp (.id C X₀) (b 0)) (b 0) (by decide +kernel)
      exact Graphical.Free.of_eq.1 e
    | @comp_id X Y f =>
      let C := arrows [(0, 1)]
      let b := Hom.box [(0, 1)]
      have e := eval_eq (S := S.flat) [X.flat, Y.flat] [(0, 1)] (fun | 0 => f.flat)
        (comp (b 0) (.id C X₁)) (b 0) (by decide +kernel)
      exact Graphical.Free.of_eq.1 e
    | @comp_assoc W X Y Z f g h =>
      let C := arrows [(0, 1), (1, 2), (2, 3)]
      let b := Hom.box [(0, 1), (1, 2), (2, 3)]
      have e := eval_eq (S := S.flat) [W.flat, X.flat, Y.flat, Z.flat] [(0, 1), (1, 2), (2, 3)]
        (fun | 0 => f.flat | 1 => g.flat | 2 => h.flat)
        (comp (comp (b 0) (b 1)) (b 2)) (comp (b 0) (comp (b 1) (b 2))) (by decide +kernel)
      exact Graphical.Free.of_eq.1 e
    | tensor_id X Y =>
      exact Graphical.Free.of_eq.1 (eval_eq (S := S.flat) [X.flat, Y.flat] [] (fun b => b.elim0)
        (tensor (.id A X₀) (.id A X₁)) (.id A ((X₀).tensor X₁)) (by decide +kernel))
    | @tensor_comp X Y Z X' Y' Z' f g f' g' =>
      let C := arrows [(0, 1), (1, 2), (3, 4), (4, 5)]
      let b := Hom.box [(0, 1), (1, 2), (3, 4), (4, 5)]
      have e := eval_eq (S := S.flat) [X.flat, Y.flat, Z.flat, X'.flat, Y'.flat, Z'.flat] [(0, 1), (1, 2), (3, 4), (4, 5)]
        (fun | 0 => f.flat | 1 => g.flat | 2 => f'.flat | 3 => g'.flat)
        (comp (tensor (b 0) (b 2)) (tensor (b 1) (b 3)))
        (tensor (comp (b 0) (b 1)) (comp (b 2) (b 3))) (by decide +kernel)
      exact Graphical.Free.of_eq.1 e
    | assoc_inv X Y Z =>
      exact Graphical.Free.of_eq.1 (eval_eq (S := S.flat) [X.flat, Y.flat, Z.flat] [] (fun b => b.elim0)
        (comp (.assoc A X₀ X₁ X₂) (.assocInv A X₀ X₁ X₂)) (.id A _) (by decide +kernel))
    | inv_assoc X Y Z =>
      exact Graphical.Free.of_eq.1 (eval_eq (S := S.flat) [X.flat, Y.flat, Z.flat] [] (fun b => b.elim0)
        (comp (.assocInv A X₀ X₁ X₂) (.assoc A X₀ X₁ X₂)) (.id A _) (by decide +kernel))
    | leftUnitor_inv X =>
      exact Graphical.Free.of_eq.1 (eval_eq (S := S.flat) [X.flat] [] (fun b => b.elim0)
        (comp (.leftUnitor A X₀) (.leftUnitorInv A X₀)) (.id A _) (by decide +kernel))
    | inv_leftUnitor X =>
      exact Graphical.Free.of_eq.1 (eval_eq (S := S.flat) [X.flat] [] (fun b => b.elim0)
        (comp (.leftUnitorInv A X₀) (.leftUnitor A X₀)) (.id A _) (by decide +kernel))
    | rightUnitor_inv X =>
      exact Graphical.Free.of_eq.1 (eval_eq (S := S.flat) [X.flat] [] (fun b => b.elim0)
        (comp (.rightUnitor A X₀) (.rightUnitorInv A X₀)) (.id A _) (by decide +kernel))
    | inv_rightUnitor X =>
      exact Graphical.Free.of_eq.1 (eval_eq (S := S.flat) [X.flat] [] (fun b => b.elim0)
        (comp (.rightUnitorInv A X₀) (.rightUnitor A X₀)) (.id A _) (by decide +kernel))
    | @assoc_natural X Y X' Y' X'' Y'' f g h =>
      let C := arrows [(0, 1), (2, 3), (4, 5)]
      let b := Hom.box [(0, 1), (2, 3), (4, 5)]
      have e := eval_eq (S := S.flat) [X.flat, Y.flat, X'.flat, Y'.flat, X''.flat, Y''.flat] [(0, 1), (2, 3), (4, 5)]
        (fun | 0 => f.flat | 1 => g.flat | 2 => h.flat)
        (comp (tensor (tensor (b 0) (b 1)) (b 2)) (.assoc C X₁ X₃ (var 5)))
        (comp (.assoc C X₀ X₂ (var 4)) (tensor (b 0) (tensor (b 1) (b 2)))) (by decide +kernel)
      exact Graphical.Free.of_eq.1 e
    | @leftUnitor_natural X Y f =>
      let C := arrows [(0, 1)]
      let b := Hom.box [(0, 1)]
      have e := eval_eq (S := S.flat) [X.flat, Y.flat] [(0, 1)] (fun | 0 => f.flat)
        (comp (tensor (.id C TwoWay.unit) (b 0)) (.leftUnitor C X₁))
        (comp (.leftUnitor C X₀) (b 0)) (by decide +kernel)
      exact Graphical.Free.of_eq.1 e
    | @rightUnitor_natural X Y f =>
      let C := arrows [(0, 1)]
      let b := Hom.box [(0, 1)]
      have e := eval_eq (S := S.flat) [X.flat, Y.flat] [(0, 1)] (fun | 0 => f.flat)
        (comp (tensor (b 0) (.id C TwoWay.unit)) (.rightUnitor C X₁))
        (comp (.rightUnitor C X₀) (b 0)) (by decide +kernel)
      exact Graphical.Free.of_eq.1 e
    | pentagon W X Y Z =>
      exact Graphical.Free.of_eq.1 (eval_eq (S := S.flat) [W.flat, X.flat, Y.flat, Z.flat] [] (fun b => b.elim0)
        (comp (tensor (.assoc A X₀ X₁ X₂) (.id A X₃))
          (comp (.assoc A X₀ ((X₁).tensor X₂) X₃) (tensor (.id A X₀) (.assoc A X₁ X₂ X₃))))
        (comp (.assoc A ((X₀).tensor X₁) X₂ X₃) (.assoc A X₀ X₁ ((X₂).tensor X₃))) (by decide +kernel))
    | triangle X Y =>
      exact Graphical.Free.of_eq.1 (eval_eq (S := S.flat) [X.flat, Y.flat] [] (fun b => b.elim0)
        (comp (.assoc A X₀ TwoWay.unit X₁) (tensor (.id A X₀) (.leftUnitor A X₁)))
        (tensor (.rightUnitor A X₀) (.id A X₁)) (by decide +kernel))
    | @braid_natural X Y X' Y' f g =>
      let C := arrows [(0, 1), (2, 3)]
      let b := Hom.box [(0, 1), (2, 3)]
      have e := eval_eq (S := S.flat) [X.flat, Y.flat, X'.flat, Y'.flat] [(0, 1), (2, 3)]
        (fun | 0 => f.flat | 1 => g.flat)
        (comp (tensor (b 0) (b 1)) (.braid C X₁ X₃))
        (comp (.braid C X₀ X₂) (tensor (b 1) (b 0))) (by decide +kernel)
      exact Graphical.Free.of_eq.1 e
    | braid_braid X Y =>
      exact Graphical.Free.of_eq.1 (eval_eq (S := S.flat) [X.flat, Y.flat] [] (fun b => b.elim0)
        (comp (.braid A X₀ X₁) (.braid A X₁ X₀)) (.id A _) (by decide +kernel))
    | hexagon X Y Z =>
      exact Graphical.Free.of_eq.1 (eval_eq (S := S.flat) [X.flat, Y.flat, Z.flat] [] (fun b => b.elim0)
        (comp (.assoc A X₀ X₁ X₂) (comp (.braid A X₀ ((X₁).tensor X₂)) (.assoc A X₁ X₂ X₀)))
        (comp (tensor (.braid A X₀ X₁) (.id A X₂))
          (comp (.assoc A X₁ X₀ X₂) (tensor (.id A X₁) (.braid A X₀ X₂)))) (by decide +kernel))
    | hexagon_inv X Y Z =>
      exact Graphical.Free.of_eq.1 (eval_eq (S := S.flat) [X.flat, Y.flat, Z.flat] [] (fun b => b.elim0)
        (comp (.assocInv A X₀ X₁ X₂) (comp (.braid A ((X₀).tensor X₁) X₂) (.assocInv A X₂ X₀ X₁)))
        (comp (tensor (.id A X₀) (.braid A X₁ X₂))
          (comp (.assocInv A X₀ X₂ X₁) (tensor (.braid A X₀ X₂) (.id A X₁)))) (by decide +kernel))
    | unit_counit X =>
      exact Graphical.Free.of_eq.1 (eval_eq (S := S.flat) [X.flat] [] (fun b => b.elim0)
        (comp (tensor (.id A X₀) (.unit A X₀))
          (comp (.assocInv A X₀ (X₀).dual X₀) (tensor (.counit A X₀) (.id A X₀))))
        (comp (.rightUnitor A X₀) (.leftUnitorInv A X₀)) (by decide +kernel))
    | counit_unit X =>
      exact Graphical.Free.of_eq.1 (eval_eq (S := S.flat) [X.flat] [] (fun b => b.elim0)
        (comp (tensor (.unit A X₀) (.id A (X₀).dual))
          (comp (.assoc A (X₀).dual X₀ (X₀).dual) (tensor (.id A (X₀).dual) (.counit A X₀))))
        (comp (.leftUnitor A (X₀).dual) (.rightUnitorInv A (X₀).dual)) (by decide +kernel))

end Soundness

/-- Soundness: when an equation follows from the axioms, its diagrams are isomorphic. -/
theorem Follows.iso {X Y : Obj S.Ob} {f g : Term S X Y} (h : Follows f g) :
    Graphical.Diagram.Iso f.diagram g.diagram := (follows_flat h).iso

end DisCoLean.Graphical.Compact
