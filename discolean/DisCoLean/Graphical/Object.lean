import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Object terms, their wires and the structural terms between them

The object terms `MonTerm(Σ₀)` of P. Selinger, *A survey of graphical languages
for monoidal categories* (arXiv:0908.3347), Section 3.1: the free `(⊗, I)`-algebra
on a set of object variables. An object term expands to its wires, one for each
of its variables. A structural term, built from the associators, the unitors and
the symmetry, permutes them.

The main results say that structural terms are the permutations of wires that
keep the labels:

* `Sym.eval_eq`: two structural terms with the same permutation are equal in
  every symmetric monoidal category;
* `Sym.exists_perm`: every permutation that keeps the labels is that of a
  structural term.

Both go by induction on the number of wires: `Sym.pull` moves one wire from
the front to its place, and every structural term is natural in it (`Sym.pull_eval`).
-/

namespace DisCoLean.Graphical

open CategoryTheory MonoidalCategory

universe u v w

/-- The object terms on a type of object variables. -/
inductive Obj (α : Type u) : Type u
  | of (a : α)
  | unit
  | tensor (X Y : Obj α)

namespace Obj

  variable {α : Type u}

  /-- The wires of an object term: one for each of its variables. -/
  def Wire : Obj α → Type
    | .of _ => Unit
    | .unit => Empty
    | .tensor X Y => X.Wire ⊕ Y.Wire

  /-- The variable that labels a wire. -/
  def label : (X : Obj α) → X.Wire → α
    | .of a, _ => a
    | .unit, p => p.elim
    | .tensor X Y, p => Sum.elim X.label Y.label p

  /-- The number of wires. -/
  def size : Obj α → ℕ
    | .of _ => 1
    | .unit => 0
    | .tensor X Y => X.size + Y.size

  /-- An object term with one of its wires replaced by the unit. -/
  def remove : (X : Obj α) → X.Wire → Obj α
    | .of _, _ => .unit
    | .unit, _ => .unit
    | .tensor X Y, .inl p => .tensor (X.remove p) Y
    | .tensor X Y, .inr q => .tensor X (Y.remove q)

  theorem size_remove : ∀ (X : Obj α) (p : X.Wire), (X.remove p).size + 1 = X.size
    | .of _, _ => rfl
    | .unit, p => p.elim
    | .tensor X Y, .inl p => by
      have := X.size_remove p
      simp only [remove, size]; omega
    | .tensor X Y, .inr q => by
      have := Y.size_remove q
      simp only [remove, size]; omega

  theorem isEmpty_of_size : ∀ {X : Obj α}, X.size = 0 → IsEmpty X.Wire
    | .of _, h => by simp [size] at h
    | .unit, _ => inferInstanceAs (IsEmpty Empty)
    | .tensor X Y, h => by
      simp only [size, Nat.add_eq_zero_iff] at h
      have := isEmpty_of_size h.1
      have := isEmpty_of_size h.2
      exact inferInstanceAs (IsEmpty (X.Wire ⊕ Y.Wire))

  theorem nonempty_of_size : ∀ {X : Obj α}, X.size ≠ 0 → Nonempty X.Wire
    | .of _, _ => ⟨()⟩
    | .unit, h => (h rfl).elim
    | .tensor X Y, h => by
      by_cases hX : X.size = 0
      · have hY : Y.size ≠ 0 := by simpa [size, hX] using h
        exact (nonempty_of_size hY).map .inr
      · exact (nonempty_of_size hX).map .inl

  /-- The wires that are left, among those there were. -/
  def incl : (X : Obj α) → (p : X.Wire) → (X.remove p).Wire → X.Wire
    | .of _, _, w => w.elim
    | .unit, _, w => w.elim
    | .tensor X _, .inl p, w => Sum.map (X.incl p) id w
    | .tensor _ Y, .inr q, w => Sum.map id (Y.incl q) w

  theorem incl_injective : ∀ (X : Obj α) (p : X.Wire), Function.Injective (X.incl p)
    | .of _, _ => fun w => w.elim
    | .unit, _ => fun w => w.elim
    | .tensor X _, .inl p => Sum.map_injective.2 ⟨X.incl_injective p, Function.injective_id⟩
    | .tensor _ Y, .inr q => Sum.map_injective.2 ⟨Function.injective_id, Y.incl_injective q⟩

  theorem incl_ne : ∀ (X : Obj α) (p : X.Wire) (w : (X.remove p).Wire), X.incl p w ≠ p
    | .of _, _, w => w.elim
    | .unit, _, w => w.elim
    | .tensor X _, .inl p, .inl w => fun h => X.incl_ne p w (Sum.inl_injective h)
    | .tensor _ _, .inl _, .inr _ => fun h => Sum.inr_ne_inl h
    | .tensor _ _, .inr _, .inl _ => fun h => Sum.inl_ne_inr h
    | .tensor _ Y, .inr q, .inr w => fun h => Y.incl_ne q w (Sum.inr_injective h)

  theorem exists_incl : ∀ (X : Obj α) (p r : X.Wire), r ≠ p → ∃ w, X.incl p w = r
    | .of _, _, _, h => (h rfl).elim
    | .unit, p, _, _ => p.elim
    | .tensor X _, .inl p, .inl r, h => by
      obtain ⟨w, hw⟩ := X.exists_incl p r fun e => h (congrArg Sum.inl e)
      exact ⟨.inl w, congrArg Sum.inl hw⟩
    | .tensor _ _, .inl _, .inr r, _ => ⟨.inr r, rfl⟩
    | .tensor _ _, .inr _, .inl r, _ => ⟨.inl r, rfl⟩
    | .tensor _ Y, .inr q, .inr r, h => by
      obtain ⟨w, hw⟩ := Y.exists_incl q r fun e => h (congrArg Sum.inr e)
      exact ⟨.inr w, congrArg Sum.inr hw⟩

  theorem label_incl : ∀ (X : Obj α) (p : X.Wire) (w : (X.remove p).Wire),
      X.label (X.incl p w) = (X.remove p).label w
    | .of _, _, w => w.elim
    | .unit, _, w => w.elim
    | .tensor X _, .inl p, .inl w => X.label_incl p w
    | .tensor _ _, .inl _, .inr _ => rfl
    | .tensor _ _, .inr _, .inl _ => rfl
    | .tensor _ Y, .inr q, .inr w => Y.label_incl q w

  /-- The object that an object term names, given one for each variable. -/
  def eval {D : Type v} [Category.{w} D] [MonoidalCategory D] (F : α → D) : Obj α → D
    | .of a => F a
    | .unit => 𝟙_ D
    | .tensor X Y => X.eval F ⊗ Y.eval F

end Obj

/-! ### The naturality of a wire at the front, in a symmetric monoidal category -/

section Front

  variable {D : Type v} [Category.{w} D] [MonoidalCategory D] [SymmetricCategory D]
    {A X X' Y Y' Z Z' : D}

  /-- A wire of the left factor, from the front. -/
  def inLeft (P : A ⊗ X' ⟶ X) (Y : D) : A ⊗ (X' ⊗ Y) ⟶ X ⊗ Y := (α_ A X' Y).inv ≫ P ▷ Y

  /-- A wire of the right factor, from the front. -/
  def inRight (X : D) (Q : A ⊗ Y' ⟶ Y) : A ⊗ (X ⊗ Y') ⟶ X ⊗ Y :=
    (α_ A X Y').inv ≫ (β_ A X).hom ▷ Y' ≫ (α_ X A Y').hom ≫ X ◁ Q

  omit [SymmetricCategory D] in
  theorem inLeft_whiskerLeft (P : A ⊗ X' ⟶ X) (f : Y ⟶ Z) :
      inLeft P Y ≫ X ◁ f = A ◁ (X' ◁ f) ≫ inLeft P Z := by
    simp only [inLeft, Category.assoc, ← whisker_exchange]; monoidal

  theorem inRight_whiskerLeft (Q : A ⊗ Y' ⟶ Y) (f : Y ⟶ Z) (f' : Y' ⟶ Z') (R : A ⊗ Z' ⟶ Z)
      (h : Q ≫ f = A ◁ f' ≫ R) : inRight X Q ≫ X ◁ f = A ◁ (X ◁ f') ≫ inRight X R := by
    have h' : A ◁ (X ◁ f') ≫ inRight X R = (α_ A X Y').inv ≫
        ((A ⊗ X) ◁ f' ≫ (β_ A X).hom ▷ Z') ≫ (α_ X A Z').hom ≫ X ◁ R := by
      simp only [inRight]; monoidal
    rw [h', whisker_exchange]
    simp only [inRight, Category.assoc, ← whiskerLeft_comp, h]; monoidal

  omit [SymmetricCategory D] in
  theorem inLeft_whiskerRight (P : A ⊗ X' ⟶ X) (f : X ⟶ Y) (f' : X' ⟶ Y') (R : A ⊗ Y' ⟶ Y)
      (h : P ≫ f = A ◁ f' ≫ R) : inLeft P Z ≫ f ▷ Z = A ◁ (f' ▷ Z) ≫ inLeft R Z := by
    simp only [inLeft, Category.assoc, ← comp_whiskerRight, h]; monoidal

  theorem inRight_whiskerRight (Q : A ⊗ Z' ⟶ Z) (f : X ⟶ Y) :
      inRight X Q ≫ f ▷ Z = A ◁ (f ▷ Z') ≫ inRight Y Q := by
    have h : A ◁ (f ▷ Z') ≫ inRight Y Q =
        (α_ A X Z').inv ≫ (A ◁ f ≫ (β_ A Y).hom) ▷ Z' ≫ (α_ Y A Z').hom ≫ Y ◁ Q := by
      simp only [inRight]; monoidal
    rw [h, BraidedCategory.braiding_naturality_right]
    simp only [inRight, Category.assoc, whisker_exchange]; monoidal

  omit [SymmetricCategory D] in
  theorem inLeft_assoc (P : A ⊗ X' ⟶ X) : inLeft (inLeft P Y) Z ≫ (α_ X Y Z).hom =
      A ◁ (α_ X' Y Z).hom ≫ inLeft P (Y ⊗ Z) := by
    simp only [inLeft]; monoidal

  theorem inMiddle_assoc (Q : A ⊗ Y' ⟶ Y) : inLeft (inRight X Q) Z ≫ (α_ X Y Z).hom =
      A ◁ (α_ X Y' Z).hom ≫ inRight X (inLeft Q Z) := by
    simp only [inLeft, inRight]; monoidal

  theorem inRight_assoc (R : A ⊗ Z' ⟶ Z) : inRight (X ⊗ Y) R ≫ (α_ X Y Z).hom =
      A ◁ (α_ X Y Z').hom ≫ inRight X (inRight Y R) := by
    simp only [inRight, BraidedCategory.braiding_tensor_right_hom]; monoidal

  theorem inRight_leftUnitor (Q : A ⊗ X' ⟶ X) : inRight (𝟙_ D) Q ≫ (λ_ X).hom =
      A ◁ (λ_ X').hom ≫ Q := by
    simp only [inRight, braiding_tensorUnit_right]; monoidal

  omit [SymmetricCategory D] in
  theorem inLeft_rightUnitor (P : A ⊗ X' ⟶ X) : inLeft P (𝟙_ D) ≫ (ρ_ X).hom =
      A ◁ (ρ_ X').hom ≫ P := by
    simp only [inLeft]; monoidal

  theorem inLeft_braid (P : A ⊗ X' ⟶ X) : inLeft P Y ≫ (β_ X Y).hom =
      A ◁ (β_ X' Y).hom ≫ inRight Y P := by
    simp only [inLeft, inRight, Category.assoc, BraidedCategory.braiding_naturality_left,
      BraidedCategory.braiding_tensor_left_hom]
    monoidal

  theorem inRight_braid (Q : A ⊗ Y' ⟶ Y) : inRight X Q ≫ (β_ X Y).hom =
      A ◁ (β_ X Y').hom ≫ inLeft Q X := by
    have h := inLeft_braid (Y := X) Q
    have h' : inRight X Q = A ◁ (β_ X Y').hom ≫ inLeft Q X ≫ (β_ Y X).hom := by
      rw [h, ← whiskerLeft_comp_assoc, SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp]
    rw [h', Category.assoc, Category.assoc, SymmetricCategory.symmetry, Category.comp_id]

  omit [SymmetricCategory D] in
  /-- Turn a naturality around, along inverses. -/
  theorem natural_inv {P : A ⊗ X' ⟶ X} {R : A ⊗ Y' ⟶ Y} (e : X ≅ Y) (e' : X' ≅ Y')
      (h : P ≫ e.hom = A ◁ e'.hom ≫ R) : R ≫ e.inv = A ◁ e'.inv ≫ P := by
    rw [Iso.comp_inv_eq, Category.assoc, h, ← whiskerLeft_comp_assoc, e'.inv_hom_id,
      whiskerLeft_id, Category.id_comp]

end Front

open Obj

/-- The structural terms: those of symmetric monoidal categories with no box. -/
inductive Sym {α : Type u} : Obj α → Obj α → Type u
  | id (X : Obj α) : Sym X X
  | comp {X Y Z : Obj α} (f : Sym X Y) (g : Sym Y Z) : Sym X Z
  | whiskerLeft (X : Obj α) {Y Z : Obj α} (f : Sym Y Z) : Sym (.tensor X Y) (.tensor X Z)
  | whiskerRight {X Y : Obj α} (f : Sym X Y) (Z : Obj α) : Sym (.tensor X Z) (.tensor Y Z)
  | assoc (X Y Z : Obj α) : Sym (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))
  | assocInv (X Y Z : Obj α) : Sym (.tensor X (.tensor Y Z)) (.tensor (.tensor X Y) Z)
  | leftUnitor (X : Obj α) : Sym (.tensor .unit X) X
  | leftUnitorInv (X : Obj α) : Sym X (.tensor .unit X)
  | rightUnitor (X : Obj α) : Sym (.tensor X .unit) X
  | rightUnitorInv (X : Obj α) : Sym X (.tensor X .unit)
  | braid (X Y : Obj α) : Sym (.tensor X Y) (.tensor Y X)

namespace Sym

  variable {α : Type u} {X Y Z : Obj α}

  /-- The permutation of wires of a structural term. -/
  def perm : {X Y : Obj α} → Sym X Y → X.Wire ≃ Y.Wire
    | _, _, .id _ => .refl _
    | _, _, .comp f g => f.perm.trans g.perm
    | _, _, .whiskerLeft X f => Equiv.sumCongr (.refl X.Wire) f.perm
    | _, _, .whiskerRight f Z => Equiv.sumCongr f.perm (.refl Z.Wire)
    | _, _, .assoc X Y Z => Equiv.sumAssoc X.Wire Y.Wire Z.Wire
    | _, _, .assocInv X Y Z => (Equiv.sumAssoc X.Wire Y.Wire Z.Wire).symm
    | _, _, .leftUnitor X => Equiv.emptySum Empty X.Wire
    | _, _, .leftUnitorInv X => (Equiv.emptySum Empty X.Wire).symm
    | _, _, .rightUnitor X => Equiv.sumEmpty X.Wire Empty
    | _, _, .rightUnitorInv X => (Equiv.sumEmpty X.Wire Empty).symm
    | _, _, .braid X Y => Equiv.sumComm X.Wire Y.Wire

  theorem label_perm : ∀ {X Y : Obj α} (f : Sym X Y) (p : X.Wire), Y.label (f.perm p) = X.label p
    | _, _, .id _, _ => rfl
    | _, _, .comp f g, p => (g.label_perm _).trans (f.label_perm p)
    | _, _, .whiskerLeft _ _, .inl _ => rfl
    | _, _, .whiskerLeft _ f, .inr p => f.label_perm p
    | _, _, .whiskerRight f _, .inl p => f.label_perm p
    | _, _, .whiskerRight _ _, .inr _ => rfl
    | _, _, .assoc _ _ _, .inl (.inl _) => rfl
    | _, _, .assoc _ _ _, .inl (.inr _) => rfl
    | _, _, .assoc _ _ _, .inr _ => rfl
    | _, _, .assocInv _ _ _, .inl _ => rfl
    | _, _, .assocInv _ _ _, .inr (.inl _) => rfl
    | _, _, .assocInv _ _ _, .inr (.inr _) => rfl
    | _, _, .leftUnitor _, .inl p => p.elim
    | _, _, .leftUnitor _, .inr _ => rfl
    | _, _, .leftUnitorInv _, _ => rfl
    | _, _, .rightUnitor _, .inl _ => rfl
    | _, _, .rightUnitor _, .inr p => p.elim
    | _, _, .rightUnitorInv _, _ => rfl
    | _, _, .braid _ _, .inl _ => rfl
    | _, _, .braid _ _, .inr _ => rfl

  /-- The inverse of a structural term. -/
  def inv : {X Y : Obj α} → Sym X Y → Sym Y X
    | _, _, .id X => .id X
    | _, _, .comp f g => .comp g.inv f.inv
    | _, _, .whiskerLeft X f => .whiskerLeft X f.inv
    | _, _, .whiskerRight f Z => .whiskerRight f.inv Z
    | _, _, .assoc X Y Z => .assocInv X Y Z
    | _, _, .assocInv X Y Z => .assoc X Y Z
    | _, _, .leftUnitor X => .leftUnitorInv X
    | _, _, .leftUnitorInv X => .leftUnitor X
    | _, _, .rightUnitor X => .rightUnitorInv X
    | _, _, .rightUnitorInv X => .rightUnitor X
    | _, _, .braid X Y => .braid Y X

  theorem perm_inv : ∀ {X Y : Obj α} (f : Sym X Y), f.inv.perm = f.perm.symm
    | _, _, .id _ => rfl
    | _, _, .comp f g => by simp only [inv, perm, f.perm_inv, g.perm_inv]; rfl
    | _, _, .whiskerLeft _ f => by simp only [inv, perm, f.perm_inv]; rfl
    | _, _, .whiskerRight f _ => by simp only [inv, perm, f.perm_inv]; rfl
    | _, _, .assoc _ _ _ => rfl
    | _, _, .assocInv _ _ _ => rfl
    | _, _, .leftUnitor _ => rfl
    | _, _, .leftUnitorInv _ => rfl
    | _, _, .rightUnitor _ => rfl
    | _, _, .rightUnitorInv _ => rfl
    | _, _, .braid _ _ => rfl

  /-- A structural term with one of its wires removed at both ends. -/
  def remove : {X Y : Obj α} → (f : Sym X Y) → (p : X.Wire) → Sym (X.remove p) (Y.remove (f.perm p))
    | _, _, .id X, p => .id (X.remove p)
    | _, _, .comp f g, p => .comp (f.remove p) (g.remove (f.perm p))
    | _, _, .whiskerLeft X f, .inl p => .whiskerLeft (X.remove p) f
    | _, _, .whiskerLeft X f, .inr p => .whiskerLeft X (f.remove p)
    | _, _, .whiskerRight f Z, .inl p => .whiskerRight (f.remove p) Z
    | _, _, .whiskerRight f Z, .inr p => .whiskerRight f (Z.remove p)
    | _, _, .assoc X Y Z, .inl (.inl p) => .assoc (X.remove p) Y Z
    | _, _, .assoc X Y Z, .inl (.inr p) => .assoc X (Y.remove p) Z
    | _, _, .assoc X Y Z, .inr p => .assoc X Y (Z.remove p)
    | _, _, .assocInv X Y Z, .inl p => .assocInv (X.remove p) Y Z
    | _, _, .assocInv X Y Z, .inr (.inl p) => .assocInv X (Y.remove p) Z
    | _, _, .assocInv X Y Z, .inr (.inr p) => .assocInv X Y (Z.remove p)
    | _, _, .leftUnitor _, .inl p => p.elim
    | _, _, .leftUnitor X, .inr p => .leftUnitor (X.remove p)
    | _, _, .leftUnitorInv X, p => .leftUnitorInv (X.remove p)
    | _, _, .rightUnitor X, .inl p => .rightUnitor (X.remove p)
    | _, _, .rightUnitor _, .inr p => p.elim
    | _, _, .rightUnitorInv X, p => .rightUnitorInv (X.remove p)
    | _, _, .braid X Y, .inl p => .braid (X.remove p) Y
    | _, _, .braid X Y, .inr p => .braid X (Y.remove p)

  theorem incl_remove : ∀ {X Y : Obj α} (f : Sym X Y) (p : X.Wire) (w : (X.remove p).Wire),
      Y.incl (f.perm p) ((f.remove p).perm w) = f.perm (X.incl p w)
    | _, _, .id _, _, _ => rfl
    | _, _, .comp f g, p, w => (g.incl_remove _ _).trans (congrArg g.perm (f.incl_remove p w))
    | _, _, .whiskerLeft _ _, .inl _, .inl _ => rfl
    | _, _, .whiskerLeft _ _, .inl _, .inr _ => rfl
    | _, _, .whiskerLeft _ _, .inr _, .inl _ => rfl
    | _, _, .whiskerLeft _ f, .inr p, .inr w => congrArg Sum.inr (f.incl_remove p w)
    | _, _, .whiskerRight f _, .inl p, .inl w => congrArg Sum.inl (f.incl_remove p w)
    | _, _, .whiskerRight _ _, .inl _, .inr _ => rfl
    | _, _, .whiskerRight _ _, .inr _, .inl _ => rfl
    | _, _, .whiskerRight _ _, .inr _, .inr _ => rfl
    | _, _, .assoc _ _ _, .inl (.inl _), .inl (.inl _) => rfl
    | _, _, .assoc _ _ _, .inl (.inl _), .inl (.inr _) => rfl
    | _, _, .assoc _ _ _, .inl (.inl _), .inr _ => rfl
    | _, _, .assoc _ _ _, .inl (.inr _), .inl (.inl _) => rfl
    | _, _, .assoc _ _ _, .inl (.inr _), .inl (.inr _) => rfl
    | _, _, .assoc _ _ _, .inl (.inr _), .inr _ => rfl
    | _, _, .assoc _ _ _, .inr _, .inl (.inl _) => rfl
    | _, _, .assoc _ _ _, .inr _, .inl (.inr _) => rfl
    | _, _, .assoc _ _ _, .inr _, .inr _ => rfl
    | _, _, .assocInv _ _ _, .inl _, .inl _ => rfl
    | _, _, .assocInv _ _ _, .inl _, .inr (.inl _) => rfl
    | _, _, .assocInv _ _ _, .inl _, .inr (.inr _) => rfl
    | _, _, .assocInv _ _ _, .inr (.inl _), .inl _ => rfl
    | _, _, .assocInv _ _ _, .inr (.inl _), .inr (.inl _) => rfl
    | _, _, .assocInv _ _ _, .inr (.inl _), .inr (.inr _) => rfl
    | _, _, .assocInv _ _ _, .inr (.inr _), .inl _ => rfl
    | _, _, .assocInv _ _ _, .inr (.inr _), .inr (.inl _) => rfl
    | _, _, .assocInv _ _ _, .inr (.inr _), .inr (.inr _) => rfl
    | _, _, .leftUnitor _, .inl p, _ => p.elim
    | _, _, .leftUnitor _, .inr _, .inl w => w.elim
    | _, _, .leftUnitor _, .inr _, .inr _ => rfl
    | _, _, .leftUnitorInv _, _, _ => rfl
    | _, _, .rightUnitor _, .inl _, .inl _ => rfl
    | _, _, .rightUnitor _, .inl _, .inr w => w.elim
    | _, _, .rightUnitor _, .inr p, _ => p.elim
    | _, _, .rightUnitorInv _, _, _ => rfl
    | _, _, .braid _ _, .inl _, .inl _ => rfl
    | _, _, .braid _ _, .inl _, .inr _ => rfl
    | _, _, .braid _ _, .inr _, .inl _ => rfl
    | _, _, .braid _ _, .inr _, .inr _ => rfl

  /-- Moving a wire from the front to its place. -/
  def pull {a : α} : (X : Obj α) → (p : X.Wire) → X.label p = a → Sym (.tensor (.of a) (X.remove p)) X
    | .of _, _, h => h ▸ .rightUnitor (.of _)
    | .unit, p, _ => p.elim
    | .tensor X Y, .inl p, h => .comp (.assocInv (.of a) (X.remove p) Y) (.whiskerRight (pull X p h) Y)
    | .tensor X Y, .inr q, h =>
      .comp (.assocInv (.of a) X (Y.remove q)) (.comp (.whiskerRight (.braid (.of a) X) (Y.remove q))
        (.comp (.assoc X (.of a) (Y.remove q)) (.whiskerLeft X (pull Y q h))))

  theorem perm_pull_inl {a : α} : ∀ (X : Obj α) (p : X.Wire) (h : X.label p = a),
      (pull X p h).perm (.inl ()) = p
    | .of _, _, h => by subst h; rfl
    | .unit, p, _ => p.elim
    | .tensor X _, .inl p, h => congrArg Sum.inl (perm_pull_inl X p h)
    | .tensor _ Y, .inr q, h => congrArg Sum.inr (perm_pull_inl Y q h)

  theorem perm_pull_inr {a : α} : ∀ (X : Obj α) (p : X.Wire) (h : X.label p = a)
      (w : (X.remove p).Wire), (pull X p h).perm (.inr w) = X.incl p w
    | .of _, _, _, w => w.elim
    | .unit, p, _, _ => p.elim
    | .tensor X _, .inl p, h, .inl w => congrArg Sum.inl (perm_pull_inr X p h w)
    | .tensor _ _, .inl _, _, .inr _ => rfl
    | .tensor _ _, .inr _, _, .inl _ => rfl
    | .tensor _ Y, .inr q, h, .inr w => congrArg Sum.inr (perm_pull_inr Y q h w)

  section Eval

    variable {D : Type v} [Category.{w} D] [MonoidalCategory D] [SymmetricCategory D] (F : α → D)

    /-- The morphism that a structural term names in a symmetric monoidal category. -/
    def eval : {X Y : Obj α} → Sym X Y → (X.eval F ⟶ Y.eval F)
      | _, _, .id X => 𝟙 (X.eval F)
      | _, _, .comp f g => f.eval ≫ g.eval
      | _, _, .whiskerLeft X f => X.eval F ◁ f.eval
      | _, _, .whiskerRight f Z => f.eval ▷ Z.eval F
      | _, _, .assoc X Y Z => (α_ (X.eval F) (Y.eval F) (Z.eval F)).hom
      | _, _, .assocInv X Y Z => (α_ (X.eval F) (Y.eval F) (Z.eval F)).inv
      | _, _, .leftUnitor X => (λ_ (X.eval F)).hom
      | _, _, .leftUnitorInv X => (λ_ (X.eval F)).inv
      | _, _, .rightUnitor X => (ρ_ (X.eval F)).hom
      | _, _, .rightUnitorInv X => (ρ_ (X.eval F)).inv
      | _, _, .braid X Y => (β_ (X.eval F) (Y.eval F)).hom

    theorem eval_inv : ∀ {X Y : Obj α} (f : Sym X Y),
        f.eval F ≫ f.inv.eval F = 𝟙 _ ∧ f.inv.eval F ≫ f.eval F = 𝟙 _
      | _, _, .id _ => by simp [inv, eval]
      | _, _, .comp f g => by
        obtain ⟨hf, hf'⟩ := f.eval_inv
        obtain ⟨hg, hg'⟩ := g.eval_inv
        constructor
        · simp only [inv, eval, Category.assoc]; rw [reassoc_of% hg, hf]
        · simp only [inv, eval, Category.assoc]; rw [reassoc_of% hf', hg']
      | _, _, .whiskerLeft X f => by
        obtain ⟨hf, hf'⟩ := f.eval_inv
        exact ⟨(whiskerLeft_comp _ _ _).symm.trans ((congrArg _ hf).trans (whiskerLeft_id _ _)),
          (whiskerLeft_comp _ _ _).symm.trans ((congrArg _ hf').trans (whiskerLeft_id _ _))⟩
      | _, _, .whiskerRight f Z => by
        obtain ⟨hf, hf'⟩ := f.eval_inv
        exact ⟨(comp_whiskerRight _ _ _).symm.trans
            ((congrArg (· ▷ Z.eval F) hf).trans (id_whiskerRight _ _)),
          (comp_whiskerRight _ _ _).symm.trans
            ((congrArg (· ▷ Z.eval F) hf').trans (id_whiskerRight _ _))⟩
      | _, _, .assoc _ _ _ => by simp [inv, eval, Obj.eval]
      | _, _, .assocInv _ _ _ => by simp [inv, eval, Obj.eval]
      | _, _, .leftUnitor _ => by simp [inv, eval, Obj.eval]
      | _, _, .leftUnitorInv _ => by simp [inv, eval, Obj.eval]
      | _, _, .rightUnitor _ => by simp [inv, eval, Obj.eval]
      | _, _, .rightUnitorInv _ => by simp [inv, eval, Obj.eval]
      | _, _, .braid _ _ => by simp [inv, eval, Obj.eval]

    instance {X Y : Obj α} (f : Sym X Y) : IsIso (f.eval F) :=
      ⟨f.inv.eval F, f.eval_inv F⟩

    /-- Structural terms are natural in each wire. -/
    theorem pull_eval {a : α} : ∀ {X Y : Obj α} (f : Sym X Y) (p : X.Wire) (h : X.label p = a),
        (pull X p h).eval F ≫ f.eval F =
          F a ◁ (f.remove p).eval F ≫ (pull Y (f.perm p) ((f.label_perm p).trans h)).eval F := by
      intro X Y f
      induction f with
      | id X =>
        intro p h
        exact (Category.comp_id _).trans
          ((congrArg (· ≫ _) (whiskerLeft_id _ _)).trans (Category.id_comp _)).symm
      | comp f g ihf ihg =>
        intro p h
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ g.eval F) (ihf p h)).trans ?_
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) (ihg _ _)).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        exact congrArg (· ≫ _) (whiskerLeft_comp _ _ _).symm
      | whiskerLeft X f ih =>
        rintro (p | p) h
        · exact inLeft_whiskerLeft _ _
        · exact inRight_whiskerLeft _ _ _ _ (ih p h)
      | whiskerRight f Z ih =>
        rintro (p | p) h
        · exact inLeft_whiskerRight _ _ _ _ (ih p h)
        · exact inRight_whiskerRight _ _
      | assoc X Y Z =>
        rintro ((p | p) | p) h
        · exact inLeft_assoc _
        · exact inMiddle_assoc _
        · exact inRight_assoc _
      | assocInv X Y Z =>
        rintro (p | (p | p)) h
        · exact natural_inv (α_ _ _ _) (α_ _ _ _) (inLeft_assoc _)
        · exact natural_inv (α_ _ _ _) (α_ _ _ _) (inMiddle_assoc _)
        · exact natural_inv (α_ _ _ _) (α_ _ _ _) (inRight_assoc _)
      | leftUnitor X =>
        rintro (p | p) h
        · exact p.elim
        · exact inRight_leftUnitor _
      | leftUnitorInv X => exact fun p h => natural_inv (λ_ _) (λ_ _) (inRight_leftUnitor _)
      | rightUnitor X =>
        rintro (p | p) h
        · exact inLeft_rightUnitor _
        · exact p.elim
      | rightUnitorInv X => exact fun p h => natural_inv (ρ_ _) (ρ_ _) (inLeft_rightUnitor _)
      | braid X Y =>
        rintro (p | p) h
        · exact inLeft_braid _
        · exact inRight_braid _

    /-- An object term with no wire is the unit. -/
    def _root_.DisCoLean.Graphical.Obj.isoUnit : (X : Obj α) → X.size = 0 → (X.eval F ≅ 𝟙_ D)
      | .of _, h => (Nat.one_ne_zero h).elim
      | .unit, _ => Iso.refl _
      | .tensor X Y, h => (X.isoUnit (Nat.add_eq_zero_iff.1 h).1 ⊗ᵢ
          Y.isoUnit (Nat.add_eq_zero_iff.1 h).2) ≪≫ λ_ (𝟙_ D)

    theorem size_eq : ∀ {X Y : Obj α}, Sym X Y → X.size = Y.size
      | _, _, .id _ => rfl
      | _, _, .comp f g => f.size_eq.trans g.size_eq
      | _, _, .whiskerLeft X f => congrArg (X.size + ·) f.size_eq
      | _, _, .whiskerRight f Z => congrArg (· + Z.size) f.size_eq
      | _, _, .assoc _ _ _ => Nat.add_assoc _ _ _
      | _, _, .assocInv _ _ _ => (Nat.add_assoc _ _ _).symm
      | _, _, .leftUnitor _ => Nat.zero_add _
      | _, _, .leftUnitorInv _ => (Nat.zero_add _).symm
      | _, _, .rightUnitor _ => rfl
      | _, _, .rightUnitorInv _ => rfl
      | _, _, .braid _ _ => Nat.add_comm _ _

    /-- With no wire there is one structural term, up to the axioms. -/
    theorem eval_isoUnit : ∀ {X Y : Obj α} (f : Sym X Y) (hX : X.size = 0) (hY : Y.size = 0),
        f.eval F ≫ (Y.isoUnit F hY).hom = (X.isoUnit F hX).hom := by
      intro X Y f
      induction f with
      | id X => exact fun _ _ => Category.id_comp _
      | comp f g ihf ihg =>
        intro hX hZ
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ihg (f.size_eq ▸ hX) hZ)).trans (ihf hX _))
      | whiskerLeft X f ih =>
        intro h h'
        have := ih (Nat.add_eq_zero_iff.1 h).2 (Nat.add_eq_zero_iff.1 h').2
        change X.eval F ◁ f.eval F ≫ (_ ⊗ₘ _) ≫ _ = (_ ⊗ₘ _) ≫ _
        rw [whiskerLeft_comp_tensorHom_assoc, this]
      | whiskerRight f Z ih =>
        intro h h'
        have := ih (Nat.add_eq_zero_iff.1 h).1 (Nat.add_eq_zero_iff.1 h').1
        change f.eval F ▷ Z.eval F ≫ (_ ⊗ₘ _) ≫ _ = (_ ⊗ₘ _) ≫ _
        rw [whiskerRight_comp_tensorHom_assoc, this]
      | assoc X Y Z =>
        intro h h'
        change (α_ _ _ _).hom ≫ (_ ⊗ₘ ((_ ⊗ₘ _) ≫ _)) ≫ _ = (((_ ⊗ₘ _) ≫ _) ⊗ₘ _) ≫ _
        simp only [tensorHom_def]; monoidal
      | assocInv X Y Z =>
        intro h h'
        change (α_ _ _ _).inv ≫ (((_ ⊗ₘ _) ≫ _) ⊗ₘ _) ≫ _ = (_ ⊗ₘ ((_ ⊗ₘ _) ≫ _)) ≫ _
        simp only [tensorHom_def]; monoidal
      | leftUnitor X =>
        intro h h'
        change (λ_ _).hom ≫ _ = (𝟙 _ ⊗ₘ _) ≫ _
        simp only [tensorHom_def]; monoidal
      | leftUnitorInv X =>
        intro h h'
        change (λ_ _).inv ≫ (𝟙 _ ⊗ₘ _) ≫ _ = _
        simp only [tensorHom_def]; monoidal
      | rightUnitor X =>
        intro h h'
        change (ρ_ _).hom ≫ _ = (_ ⊗ₘ 𝟙 _) ≫ _
        simp only [tensorHom_def]; monoidal
      | rightUnitorInv X =>
        intro h h'
        change (ρ_ _).inv ≫ (_ ⊗ₘ 𝟙 _) ≫ _ = _
        simp only [tensorHom_def]; monoidal
      | braid X Y =>
        intro h h'
        change (β_ _ _).hom ≫ (_ ⊗ₘ _) ≫ _ = (_ ⊗ₘ _) ≫ _
        rw [← BraidedCategory.braiding_naturality_assoc, braiding_tensorUnit_left]
        monoidal

    /-- **Structural terms are determined by their permutation of wires.** -/
    theorem eval_eq {X Y : Obj α} (f g : Sym X Y) (h : f.perm = g.perm) : f.eval F = g.eval F := by
      generalize hn : X.size = n
      induction n generalizing X Y with
      | zero =>
        have hY := f.size_eq ▸ hn
        rw [← cancel_mono (Y.isoUnit F hY).hom, f.eval_isoUnit F hn hY, g.eval_isoUnit F hn hY]
      | succ n ih =>
        obtain ⟨p⟩ := X.nonempty_of_size (hn ▸ Nat.succ_ne_zero n)
        have key : ∀ (k : Sym X Y) (q : Y.Wire) (hq : k.perm p = q), ∃ k' : Sym (X.remove p) (Y.remove q),
            (∀ w, Y.incl q (k'.perm w) = k.perm (X.incl p w)) ∧
            (pull X p rfl).eval F ≫ k.eval F = F (X.label p) ◁ k'.eval F ≫
              (pull Y q (hq ▸ k.label_perm p)).eval F := by
          rintro k _ rfl
          exact ⟨k.remove p, k.incl_remove p, k.pull_eval F p rfl⟩
        obtain ⟨f', hf, ef⟩ := key f _ rfl
        obtain ⟨g', hg, eg⟩ := key g (f.perm p) (h ▸ rfl)
        have : f'.eval F = g'.eval F := ih f' g'
          (Equiv.ext fun w => Y.incl_injective _ (by rw [hf, hg, h]))
          (Nat.succ_injective ((X.size_remove p).trans hn))
        rw [← cancel_epi ((pull X p rfl).eval F), ef, eg, this]

  end Eval

  /-- The structural terms between object terms with no wire. -/
  def ofUnit : (X : Obj α) → X.size = 0 → Sym .unit X
    | .of _, h => (Nat.one_ne_zero h).elim
    | .unit, _ => .id _
    | .tensor X Y, h => .comp (.leftUnitorInv .unit) (.comp
        (.whiskerRight (ofUnit X (Nat.add_eq_zero_iff.1 h).1) .unit)
        (.whiskerLeft X (ofUnit Y (Nat.add_eq_zero_iff.1 h).2)))

  /-- **Every permutation of wires that keeps the labels is that of a structural term.** -/
  theorem exists_perm {X Y : Obj α} (e : X.Wire ≃ Y.Wire) (h : ∀ p, Y.label (e p) = X.label p) :
      ∃ f : Sym X Y, f.perm = e := by
    generalize hn : X.size = n
    induction n generalizing X Y with
    | zero =>
      have := isEmpty_of_size hn
      have hY : Y.size = 0 := by
        by_contra hY
        obtain ⟨q⟩ := Y.nonempty_of_size hY
        exact isEmptyElim (e.symm q)
      exact ⟨.comp (ofUnit X hn).inv (ofUnit Y hY), Equiv.ext fun p => isEmptyElim p⟩
    | succ n ih =>
      obtain ⟨p⟩ := X.nonempty_of_size (hn ▸ Nat.succ_ne_zero n)
      have h1 : ∀ w, ∃ w', Y.incl (e p) w' = e (X.incl p w) := fun w =>
        Y.exists_incl _ _ fun hw => X.incl_ne p w (e.injective hw)
      have h2 : ∀ w', ∃ w, X.incl p w = e.symm (Y.incl (e p) w') := fun w' =>
        X.exists_incl _ _ fun hw => Y.incl_ne _ w' (e.symm_apply_eq.1 hw)
      choose t ht using h1
      choose s hs using h2
      let e' : (X.remove p).Wire ≃ (Y.remove (e p)).Wire :=
        ⟨t, s, fun w => X.incl_injective p (by rw [hs, ht, e.symm_apply_apply]),
          fun w => Y.incl_injective _ (by rw [ht, hs, e.apply_symm_apply])⟩
      obtain ⟨f', hf⟩ := ih e' (fun w => by
        rw [← Y.label_incl, ← X.label_incl]; exact (congrArg Y.label (ht w)).trans (h _))
        (Nat.succ_injective ((X.size_remove p).trans hn))
      refine ⟨.comp (pull X p rfl).inv (.comp (.whiskerLeft _ f') (pull Y (e p) (h p))), ?_⟩
      suffices H : (Sym.comp (.whiskerLeft _ f') (pull Y (e p) (h p))).perm =
          (pull X p rfl).perm.trans e by
        change (pull X p rfl).inv.perm.trans _ = e
        rw [H, perm_inv, ← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans]
      ext (⟨⟩ | w)
      · change (pull Y _ _).perm (.inl ()) = e ((pull X p rfl).perm (.inl ()))
        rw [perm_pull_inl, perm_pull_inl]
      · change (pull Y _ _).perm (.inr (f'.perm w)) = e ((pull X p rfl).perm (.inr w))
        rw [perm_pull_inr, perm_pull_inr, hf]; exact ht w

end Sym

end DisCoLean.Graphical
