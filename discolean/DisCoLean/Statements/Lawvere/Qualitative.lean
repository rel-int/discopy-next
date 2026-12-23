import DisCoLean.Lawvere.Qualitative

/-! # The monoids `M(T)` and nodal categories

The definite statements of Lawvere, *Qualitative distinctions between some toposes of generalized
graphs* (1989), §III. -/

open CategoryTheory DisCoLean.Lawvere.Graphic DisCoLean.Lawvere.Qualitative

universe v u

namespace DisCoLean.Statements.Lawvere.Qualitative

/-- p. 286: `M(T)` has `T + 1` elements, satisfies `αβα = αβ`, and its constants are the elements
of `T`; p. 287: `M(2) = Δ₁`. -/
theorem mt (T : Type u) [Fintype T] [Nonempty T] :
    Fintype.card (MT T) = Fintype.card T + 1 ∧ IsGraphic (MT T) ∧
      (∀ x : MT T, IsConstant x ↔ x ≠ 1) ∧ Nonempty (MT (Fin 2) ≃* Delta1) :=
  ⟨MT.card, inferInstance, MT.isConstant_iff, ⟨MT.equivDelta1⟩⟩

/-- p. 288: `S^{M(T)}` has `2^T + 1` truth values, the subobjects of the generic figure `I`, and
`¬¬A = A` fails for exactly one of them, `A = T`. -/
theorem truth_values (T : Type u) [Finite T] [Nonempty T] :
    Nat.card {S : Set (MT T) // IsRightIdeal S} = 2 ^ Nat.card T + 1 ∧
      ∀ A : Set (MT T), IsRightIdeal A → (MT.neg (MT.neg A) = A ↔ A ≠ Set.range some) :=
  ⟨MT.card_rightIdeals, MT.neg_neg_iff⟩

/-- pp. 295–297: in a nodal category every map is an isomorphism or `P`-constant, the category of
elements of any presheaf on a nodal category is nodal, and every morphism of the reduction of a
nodal category is a monomorphism. -/
theorem nodal {C : Type u} [Category.{v} C] (P : ObjectProperty C) (hP : IsNodal P) :
    (∀ {X Y : C} (f : X ⟶ Y), IsIso f ∨ IsPConstant P f) ∧
      (∀ B : Cᵒᵖ ⥤ Type v, IsNodal (C := CostructuredArrow yoneda B) fun A => P A.left) ∧
      ∀ {X Y : Reduction C} (f : X ⟶ Y), Mono f :=
  ⟨hP.isIso_or, hP.elements, hP.mono_reduction⟩

end DisCoLean.Statements.Lawvere.Qualitative
