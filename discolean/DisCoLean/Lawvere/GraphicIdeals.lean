import DisCoLean.Lawvere.GraphicToposes
import DisCoLean.Lawvere.Localizations

/-! # The localizations of the applications of a graphic monoid

Proposition 16 of F. William Lawvere, *Display of graphics and their applications, as exemplified
by 2-categories and the Hegelian "taco"* (1989), and its corollary. A UIO with domain the right
actions of a small category `C`, a functor with both adjoints one of which is full and faithful,
is an essential localization of `Cᵒᵖ ⥤ Type v`, up to equivalence. So Proposition 16 is Kelly and
Lawvere's Theorem 4.4, `IsEssentialLocalization.exists_unique_ideal`, whose empty ideal gives the
terminal localization, the UIO `𝒜 ⥤ 1`.

For a graphic monoid `M`, a one-object category, its ideals are its left ideals, all idempotent,
in the same order, with intersections as infima and unions as suprema, so the lattice is
distributive as a lattice of sets; distributivity itself is not stated. The sheaves of the ideal
of a left ideal `S` are the applications `X` for which every map of applications `S ⟶ X` is
`s ↦ x s` for a unique `x`, `GraphicToposes.IsSheaf`. The corollary's formula for the
`S`-skeleton is not proved here.
-/

open CategoryTheory

open scoped RightActions

universe w v u

namespace DisCoLean.Lawvere.GraphicIdeals

open Graphic Localizations

/-- The empty ideal. -/
def bot (C : Type u) [Category.{v} C] : Ideal C where
  mem _ _ _ := False
  comp_left _ _ h := h
  comp_right _ _ h := h

/-- The empty ideal is idempotent. -/
theorem bot_idempotent (C : Type u) [Category.{v} C] : (bot C).Idempotent := fun _ _ _ h => h.elim

/-- Proposition 16: the empty ideal corresponds to the UIO `𝒜 ⥤ 1`, its sheaves being the
presheaves with exactly one element at each object. -/
theorem bot_isSheaf_iff {C : Type u} [Category.{v} C] (X : Cᵒᵖ ⥤ Type w) :
    (bot C).IsSheaf X ↔ ∀ A : C, Nonempty (X.obj (Opposite.op A)) ∧
      Subsingleton (X.obj (Opposite.op A)) := by
  constructor
  · intro h A
    obtain ⟨a, -, ha⟩ := h A (fun _ _ hf => hf.elim) fun _ _ _ _ hf => hf.elim
    exact ⟨⟨a⟩, ⟨fun b c => (ha b fun _ _ hf => hf.elim).trans
      (ha c fun _ _ hf => hf.elim).symm⟩⟩
  · intro h A _ _
    obtain ⟨⟨a⟩, hs⟩ := h A
    exact ⟨a, fun _ _ hf => hf.elim, fun b _ => hs.elim b a⟩

variable {M : Type u} [Monoid M] [IsGraphic M]

/-- The ideal of `M`, as a one-object category, made of a left ideal `S`. -/
def ideal (S : Set M) (hS : IsLeftIdeal S) : Ideal (SingleObj M) where
  mem _ _ f := (f : M) ∈ S
  comp_left f g hg := hS.isRightIdeal (g : M) (f : M) hg
  comp_right f g hf := hS (g : M) (f : M) hf

/-- The ideal of a left ideal is idempotent. -/
theorem ideal_idempotent (S : Set M) (hS : IsLeftIdeal S) : (ideal S hS).Idempotent :=
  fun _ _ f hf => ⟨SingleObj.star M, f, f, hf, hf, mul_self (f : M)⟩

/-- Every ideal of `M` is the ideal of a left ideal. -/
theorem eq_ideal (I : Ideal (SingleObj M)) :
    ∃ (S : Set M) (hS : IsLeftIdeal S), I = ideal S hS :=
  ⟨{m | I.mem (X := SingleObj.star M) (Y := SingleObj.star M) m},
    fun m s hs => I.comp_right (X := SingleObj.star M) (Y := SingleObj.star M)
      (Z := SingleObj.star M) s m hs,
    le_antisymm (fun _ _ _ h => h) fun _ _ _ h => h⟩

/-- The correspondence preserves and reflects the order. -/
theorem ideal_le_iff {S T : Set M} (hS : IsLeftIdeal S) (hT : IsLeftIdeal T) :
    ideal S hS ≤ ideal T hT ↔ S ⊆ T :=
  ⟨fun h m hm => h (X := SingleObj.star M) (Y := SingleObj.star M) m hm,
    fun h _ _ _ hf => h hf⟩

omit [IsGraphic M] in
/-- The intersection of two left ideals is a left ideal. -/
theorem inter_isLeftIdeal {S T : Set M} (hS : IsLeftIdeal S) (hT : IsLeftIdeal T) :
    IsLeftIdeal (S ∩ T) := fun m s hs => ⟨hS m s hs.1, hT m s hs.2⟩

/-- The infimum of two ideals of `M` is the ideal of the intersection of their left ideals. -/
theorem le_ideal_inter_iff {S T : Set M} (hS : IsLeftIdeal S) (hT : IsLeftIdeal T)
    (J : Ideal (SingleObj M)) :
    J ≤ ideal (S ∩ T) (inter_isLeftIdeal hS hT) ↔ J ≤ ideal S hS ∧ J ≤ ideal T hT :=
  ⟨fun h => ⟨fun _ _ f hf => (h f hf).1, fun _ _ f hf => (h f hf).2⟩,
    fun ⟨h, h'⟩ _ _ f hf => ⟨h f hf, h' f hf⟩⟩

omit [IsGraphic M] in
/-- The union of two left ideals is a left ideal. -/
theorem union_isLeftIdeal {S T : Set M} (hS : IsLeftIdeal S) (hT : IsLeftIdeal T) :
    IsLeftIdeal (S ∪ T) := fun m s hs =>
  hs.elim (fun h => Or.inl (hS m s h)) fun h => Or.inr (hT m s h)

/-- The supremum of two ideals of `M` is the ideal of the union of their left ideals. -/
theorem ideal_union_le_iff {S T : Set M} (hS : IsLeftIdeal S) (hT : IsLeftIdeal T)
    (J : Ideal (SingleObj M)) :
    ideal (S ∪ T) (union_isLeftIdeal hS hT) ≤ J ↔ ideal S hS ≤ J ∧ ideal T hT ≤ J :=
  ⟨fun h => ⟨fun _ _ f hf => h f (Or.inl hf), fun _ _ f hf => h f (Or.inr hf)⟩,
    fun ⟨h, h'⟩ _ _ f hf => hf.elim (h f) (h' f)⟩

/-- An application of `M` as a presheaf on `M`, a one-object category. -/
def presheaf (X : Type w) [MulAction Mᵐᵒᵖ X] : (SingleObj M)ᵒᵖ ⥤ Type w where
  obj _ := X
  map f := ↾fun x => x <• (f.unop : M)
  map_id _ := by ext x; exact one_smul _ x
  map_comp f g := by ext x; exact act_mul x (f.unop : M) (g.unop : M)

/-- The corollary of Proposition 16: an application is a sheaf for the ideal of a left ideal `S`
iff every map of applications `S ⟶ X` is `s ↦ x s` for a unique `x`. -/
theorem isSheaf_iff (S : Set M) (hS : IsLeftIdeal S) (X : Type w) [MulAction Mᵐᵒᵖ X] :
    (ideal S hS).IsSheaf (presheaf X) ↔ GraphicToposes.IsSheaf S X := by
  constructor
  · intro h f hf
    obtain ⟨x, hx, hu⟩ := h (SingleObj.star M) (fun _ s hs => f s hs)
      fun _ _ m s hs => hf s hs m _
    exact ⟨x, fun s hs => (hx (Z := SingleObj.star M) s hs).symm,
      fun y hy => hu y fun _ s hs => (hy s hs).symm⟩
  · intro h A f hf
    obtain ⟨x, hx, hu⟩ := h (fun s hs => f (Z := SingleObj.star M) s hs)
      fun s hs m _ => hf (Z := SingleObj.star M) (Z' := SingleObj.star M) m s hs
    exact ⟨x, fun _ s hs => (hx s hs).symm, fun y hy => hu y fun s hs => (hy s hs).symm⟩

end DisCoLean.Lawvere.GraphicIdeals
