import DisCoLean.Graphical.Symmetric.Coherence

/-!
# Diagrams up to moves

Coherence for products and biproducts holds up to manipulations of diagrams: P. Selinger,
*A survey of graphical languages for monoidal categories* (arXiv:0908.3347), Section 6.1.
A manipulation is given by a relation `M` between terms of symmetric monoidal categories,
the left and the right side of each picture.

* `Moves M d e`, the diagrams `d` and `e` are related by isomorphisms and by replacing,
  inside a diagram, the left side of a picture of `M` by its right side or conversely;
* `Upto M f g`, the equation `f = g` follows from the axioms of symmetric monoidal
  categories and the equations of `M`;
* `upto_iff_moves`, the two are the same on the diagrams of terms;
* `Mod M`, the terms up to `Upto M`, a symmetric monoidal category.
-/

namespace DisCoLean.Graphical

open CategoryTheory MonoidalCategory

universe u v

/-- A morphism beside a wire is one beside the same wire on the other side. -/
theorem whisker_eq {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
    {A B X X' Y Z : D} (b : A ⟶ Z ⊗ (X ⊗ X')) (f : X ⟶ Y) (a : Z ⊗ (Y ⊗ X') ⟶ B) :
    b ≫ (Z ◁ (f ▷ X')) ≫ a = (b ≫ (Z ◁ (β_ X X').hom) ≫ (α_ Z X' X).inv) ≫ ((Z ⊗ X') ◁ f) ≫
      (α_ Z X' Y).hom ≫ (Z ◁ (β_ X' Y).hom) ≫ a := by
  have h : f ▷ X' = (β_ X X').hom ≫ (X' ◁ f) ≫ (β_ X' Y).hom := by
    rw [← BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry, Category.comp_id]
  rw [h]
  simp only [MonoidalCategory.whiskerLeft_comp, tensor_whiskerLeft, Category.assoc,
    Iso.inv_hom_id_assoc]

/-- A relation between terms of symmetric monoidal categories. -/
abbrev Pictures (S : Signature.{u, v}) :=
  ∀ ⦃X Y : Obj S.Ob⦄, Symmetric.Term S X Y → Symmetric.Term S X Y → Prop

variable {S : Signature.{u, v}} (M : Pictures S)

/-- A term inside another one, beside the wires of `Z`. -/
def Symmetric.Term.inside {A B X Y : Obj S.Ob} (f : Symmetric.Term S X Y) (Z : Obj S.Ob)
    (before : Symmetric.Term S A (.tensor Z X)) (after : Symmetric.Term S (.tensor Z Y) B) :
    Symmetric.Term S A B :=
  .comp before (.comp (.tensor (.id Z) f) after)

/-- Two diagrams are equal up to isomorphism and the moves of `M`, inside a diagram. -/
inductive Moves : {X Y : Obj S.Ob} → Diagram S X Y → Diagram S X Y → Prop
  | iso {X Y} {d e : Diagram S X Y} : d.Iso e → Moves d e
  | symm {X Y} {d e : Diagram S X Y} : Moves d e → Moves e d
  | trans {X Y} {d e f : Diagram S X Y} : Moves d e → Moves e f → Moves d f
  | move {A B X Y Z} {l r : Symmetric.Term S X Y} (h : M l r)
      (before : Symmetric.Term S A (.tensor Z X)) (after : Symmetric.Term S (.tensor Z Y) B) :
      Moves (l.inside Z before after).diagram (r.inside Z before after).diagram

/-- The equation `f = g` follows from the axioms of symmetric monoidal categories and
the equations of `M`. -/
inductive Upto : {X Y : Obj S.Ob} → Symmetric.Term S X Y → Symmetric.Term S X Y → Prop
  | of {X Y} {f g : Symmetric.Term S X Y} : Symmetric.Follows f g → Upto f g
  | move {X Y} {f g : Symmetric.Term S X Y} : M f g → Upto f g
  | symm {X Y} {f g : Symmetric.Term S X Y} : Upto f g → Upto g f
  | trans {X Y} {f g h : Symmetric.Term S X Y} : Upto f g → Upto g h → Upto f h
  | comp {X Y Z} {f f' : Symmetric.Term S X Y} {g g' : Symmetric.Term S Y Z} :
      Upto f f' → Upto g g' → Upto (.comp f g) (.comp f' g')
  | tensor {X Y X' Y'} {f f' : Symmetric.Term S X Y} {g g' : Symmetric.Term S X' Y'} :
      Upto f f' → Upto g g' → Upto (.tensor f g) (.tensor f' g')

namespace Symmetric.Term

  open Symmetric.Free

  variable {A B X Y Z X' Y' W : Obj S.Ob}

  theorem inside_comp (before : Term S A (.tensor Z X)) (after : Term S (.tensor Z W) B)
      (f : Term S X Y) (g : Term S Y W) :
      Follows ((comp f g).inside Z before after) (f.inside Z before (.comp (.tensor (.id Z) g) after)) ∧
      Follows ((comp f g).inside Z before after) (g.inside Z (.comp before (.tensor (.id Z) f)) after) := by
    have h : Follows (.tensor (.id Z) (.comp f g)) (.comp (.tensor (.id Z) f) (.tensor (.id Z) g)) :=
      .trans (.tensor (.symm (.id_comp _)) (.refl _)) (.symm (.tensor_comp _ _ _ _))
    have h₁ : Follows ((comp f g).inside Z before after) _ :=
      .comp (.refl _) (.trans (.comp h (.refl _)) (.comp_assoc _ _ _))
    exact ⟨h₁, .trans h₁ (.symm (.comp_assoc _ _ _))⟩

  theorem inside_right (before : Term S A (.tensor Z (.tensor X X')))
      (after : Term S (.tensor Z (.tensor X Y')) B) (g : Term S X' Y') :
      Follows ((tensor (.id X) g).inside Z before after)
        (g.inside (.tensor Z X) (.comp before (.assocInv Z X X')) (.comp (.assoc Z X Y') after)) := by
    refine of_eq.1 ?_
    change of before ≫ (ob Z ◁ ob X ◁ of g) ≫ of after =
      (of before ≫ (α_ (ob Z) (ob X) (ob X')).inv) ≫ ((ob Z ⊗ ob X) ◁ of g) ≫
        (α_ (ob Z) (ob X) (ob Y')).hom ≫ of after
    simp

  theorem inside_left (before : Term S A (.tensor Z (.tensor X X')))
      (after : Term S (.tensor Z (.tensor Y X')) B) (f : Term S X Y) :
      Follows ((tensor f (.id X')).inside Z before after)
        (f.inside (.tensor Z X')
          (.comp before (.comp (.tensor (.id Z) (.braid X X')) (.assocInv Z X' X)))
          (.comp (.assoc Z X' Y) (.comp (.tensor (.id Z) (.braid X' Y)) after))) := by
    exact of_eq.1 (whisker_eq (of before) (of f) (of after))

  theorem inside_unit (f : Term S X Y) :
      Follows (f.inside .unit (.leftUnitorInv X) (.leftUnitor Y)) f :=
    .trans (.comp (.refl _) (.leftUnitor_natural _)) (.trans (.symm (.comp_assoc _ _ _))
      (.trans (.comp (.inv_leftUnitor _) (.refl _)) (.id_comp _)))

end Symmetric.Term

variable {M}

namespace Upto

  variable {X Y : Obj S.Ob}

  theorem moves_inside {f g : Symmetric.Term S X Y} (h : Upto M f g) :
      ∀ {A B Z : Obj S.Ob} (before : Symmetric.Term S A (.tensor Z X))
        (after : Symmetric.Term S (.tensor Z Y) B),
        Moves M (f.inside Z before after).diagram (g.inside Z before after).diagram := by
    induction h with
    | of h =>
      exact fun _ _ => .iso (Symmetric.Follows.iso (.comp (.refl _) (.comp (.tensor (.refl _) h) (.refl _))))
    | move h => exact fun before after => .move h before after
    | symm _ ih => exact fun before after => .symm (ih before after)
    | trans _ _ ih ih' => exact fun before after => .trans (ih before after) (ih' before after)
    | comp _ _ ih ih' =>
      intro A B Z before after
      exact .trans (.iso (Symmetric.Term.inside_comp before after _ _).1.iso) (.trans (ih _ _)
        (.trans (.iso ((Symmetric.Term.inside_comp before after _ _).1.symm.trans
          (Symmetric.Term.inside_comp before after _ _).2).iso) (.trans (ih' _ _)
          (.iso (Symmetric.Term.inside_comp before after _ _).2.symm.iso))))
    | @tensor X Y X' Y' f f' g g' _ _ ih ih' =>
      intro A B Z before after
      have h (f : Symmetric.Term S X Y) (g : Symmetric.Term S X' Y') : Symmetric.Follows (.tensor f g)
          (.comp (.tensor f (.id X')) (.tensor (.id Y) g)) :=
        .symm (.trans (.tensor_comp _ _ _ _) (.tensor (.comp_id _) (.id_comp _)))
      have k {f g : Symmetric.Term S (.tensor X X') (.tensor Y Y')} (h : Symmetric.Follows f g) :
          Moves M (f.inside Z before after).diagram (g.inside Z before after).diagram :=
        .iso (Symmetric.Follows.iso (.comp (.refl _) (.comp (.tensor (.refl _) h) (.refl _))))
      have c := fun f g => Symmetric.Term.inside_comp before after
        (.tensor (X := X) (Y := Y) f (.id X')) (.tensor (.id Y) (X' := X') (Y' := Y') g)
      refine .trans (k (h f g)) (.trans (.iso ((c f g).1.trans (Symmetric.Term.inside_left _ _ f)).iso) ?_)
      refine .trans (ih _ _) (.trans (.iso ((Symmetric.Term.inside_left _ _ f').symm.trans
        ((c f' g).1.symm.trans ((c f' g).2.trans (Symmetric.Term.inside_right _ _ g)))).iso) ?_)
      exact .trans (ih' _ _) (.trans (.iso ((Symmetric.Term.inside_right _ _ g').symm.trans
        (c f' g').2.symm).iso) (.symm (k (h f' g'))))

  theorem moves {f g : Symmetric.Term S X Y} (h : Upto M f g) : Moves M f.diagram g.diagram :=
    .trans (.iso f.inside_unit.symm.iso) (.trans (h.moves_inside _ _) (.iso g.inside_unit.iso))

end Upto

/-- A move goes from the diagram of a term to the diagram of a term. -/
theorem Moves.upto {X Y : Obj S.Ob} {d e : Diagram S X Y} (h : Moves M d e) :
    (∀ f g : Symmetric.Term S X Y, f.diagram.Iso d → g.diagram.Iso e → Upto M f g) ∧
    ((∃ f : Symmetric.Term S X Y, f.diagram.Iso d) ↔ ∃ g : Symmetric.Term S X Y, g.diagram.Iso e) := by
  induction h with
  | iso h =>
    exact ⟨fun f g hf hg => .of ((Symmetric.follows_iff_iso f g).2 (hf.trans (h.trans hg.symm))),
      fun ⟨f, hf⟩ => ⟨f, hf.trans h⟩, fun ⟨g, hg⟩ => ⟨g, hg.trans h.symm⟩⟩
  | symm _ ih => exact ⟨fun f g hf hg => .symm (ih.1 g f hg hf), ih.2.symm⟩
  | trans _ _ ih ih' =>
    refine ⟨fun f g hf hg => ?_, ih.2.trans ih'.2⟩
    obtain ⟨t, ht⟩ := ih.2.1 ⟨f, hf⟩
    exact .trans (ih.1 f t hf ht) (ih'.1 t g ht hg)
  | move h before after =>
    refine ⟨fun f g hf hg => ?_, fun _ => ⟨_, .refl _⟩, fun _ => ⟨_, .refl _⟩⟩
    refine .trans (.of ((Symmetric.follows_iff_iso f _).2 hf)) (.trans ?_
      (.of ((Symmetric.follows_iff_iso _ g).2 hg.symm)))
    exact .comp (.of (.refl _)) (.comp (.tensor (.of (.refl _)) (.move h)) (.of (.refl _)))

/-- **Two terms are equal by the axioms and the equations of `M` if and only if their
diagrams are related by the moves of `M`.** -/
theorem upto_iff_moves {X Y : Obj S.Ob} (f g : Symmetric.Term S X Y) :
    Upto M f g ↔ Moves M f.diagram g.diagram :=
  ⟨Upto.moves, fun h => h.upto.1 f g (.refl _) (.refl _)⟩

/-! ### The category of terms up to moves -/

/-- The object terms, as the objects of the category of terms up to the equations of `M`. -/
def Mod (S : Signature.{u, v}) (_ : Pictures S) : Type u := Obj S.Ob

namespace Mod

  /-- Terms up to the axioms and the equations of `M`. -/
  @[instance_reducible]
  def setoid (M : Pictures S) (X Y : Obj S.Ob) : Setoid (Symmetric.Term S X Y) :=
    ⟨Upto M, fun _ => .of (.refl _), .symm, .trans⟩

  instance : Category (Mod S M) where
    Hom X Y := Quotient (setoid M X Y)
    id X := Quotient.mk _ (.id X)
    comp := Quotient.map₂ .comp fun _ _ h _ _ h' => .comp h h'
    id_comp := by rintro _ _ ⟨f⟩; exact Quotient.sound (.of (.id_comp f))
    comp_id := by rintro _ _ ⟨f⟩; exact Quotient.sound (.of (.comp_id f))
    assoc := by rintro _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩; exact Quotient.sound (.of (.comp_assoc f g h))

  variable (M) in
  /-- The object of an object term. -/
  abbrev ob (X : Obj S.Ob) : Mod S M := X

  variable (M) in
  /-- The morphism of a term. -/
  def of {X Y : Obj S.Ob} (f : Symmetric.Term S X Y) : ob M X ⟶ ob M Y := Quotient.mk _ f

  theorem of_eq {X Y : Obj S.Ob} {f g : Symmetric.Term S X Y} : of M f = of M g ↔ Upto M f g :=
    ⟨Quotient.exact, fun h => Quotient.sound h⟩

  theorem of_follows {X Y : Obj S.Ob} {f g : Symmetric.Term S X Y} (h : Symmetric.Follows f g) :
      of M f = of M g := of_eq.2 (.of h)

  instance : MonoidalCategoryStruct (Mod S M) where
    tensorObj := Obj.tensor
    tensorUnit := Obj.unit
    tensorHom := Quotient.map₂ .tensor fun _ _ h _ _ h' => .tensor h h'
    whiskerLeft X _ _ := Quotient.map (.tensor (.id X)) fun _ _ h => .tensor (.of (.refl _)) h
    whiskerRight f Y :=
      Quotient.map (fun f => .tensor f (.id Y)) (fun _ _ h => .tensor h (.of (.refl _))) f
    associator X Y Z := ⟨of M (.assoc X Y Z), of M (.assocInv X Y Z),
      of_follows (.assoc_inv X Y Z), of_follows (.inv_assoc X Y Z)⟩
    leftUnitor X := ⟨of M (.leftUnitor X), of M (.leftUnitorInv X),
      of_follows (.leftUnitor_inv X), of_follows (.inv_leftUnitor X)⟩
    rightUnitor X := ⟨of M (.rightUnitor X), of M (.rightUnitorInv X),
      of_follows (.rightUnitor_inv X), of_follows (.inv_rightUnitor X)⟩

  instance : MonoidalCategory (Mod S M) := .ofTensorHom
    (id_tensorHom_id := fun X Y => of_follows (.tensor_id X Y))
    (id_tensorHom := by rintro _ _ _ ⟨f⟩; rfl)
    (tensorHom_id := by rintro _ _ ⟨f⟩ _; rfl)
    (tensorHom_comp_tensorHom := by
      rintro _ _ _ _ _ _ ⟨f⟩ ⟨f'⟩ ⟨g⟩ ⟨g'⟩; exact of_follows (.tensor_comp f g f' g'))
    (associator_naturality := by
      rintro _ _ _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩; exact of_follows (.assoc_natural f g h))
    (leftUnitor_naturality := by rintro _ _ ⟨f⟩; exact of_follows (.leftUnitor_natural f))
    (rightUnitor_naturality := by rintro _ _ ⟨f⟩; exact of_follows (.rightUnitor_natural f))
    (pentagon := fun W X Y Z => of_follows (.pentagon W X Y Z))
    (triangle := fun X Y => of_follows (.triangle X Y))

  instance : SymmetricCategory (Mod S M) where
    braiding X Y := ⟨of M (.braid X Y), of M (.braid Y X),
      of_follows (.braid_braid X Y), of_follows (.braid_braid Y X)⟩
    braiding_naturality_right := by
      rintro X _ _ ⟨f⟩; exact of_follows (.braid_natural (.id X) f)
    braiding_naturality_left := by
      rintro _ _ ⟨f⟩ Z; exact of_follows (.braid_natural f (.id Z))
    hexagon_forward X Y Z := of_follows (.hexagon X Y Z)
    hexagon_reverse X Y Z := of_follows (.hexagon_inv X Y Z)
    symmetry X Y := of_follows (.braid_braid X Y)

end Mod

end DisCoLean.Graphical
