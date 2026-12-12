import DisCoLean.Cat.Congruence
import DisCoLean.Cat.Functor

/-!
# Coherence: arrows are the free category

`eval` is the functor from the free category to arrows that sends a box to
itself, and `quote` reads an arrow back as the composite of its boxes. They
are inverse up to the relations, so `eval` presents an equivalence of
categories: full, faithful and essentially surjective.

Every level states its coherence this way, on typed terms and typed arrows.
Each of the three proofs is an induction that stays in them: on the relation
of arrows for `quote_congr`, on a typed term for `quote_map`
(`Free.Hom.induction`) and on a typed arrow for `map_quote`
(`Arrow.Hom.induction`).
-/

namespace DisCoLean.Cat

open CategoryTheory Extrinsic

variable {S : Signature}

/-- `cat` compares arrows of boxes on the nose. -/
instance : Congruence S.Box := ⟨fun _ _ => Empty⟩

instance : Congruence.Discrete S.Box where
  not_generator := ⟨fun h => Empty.elim h⟩

/-- A box, as a typed arrow. -/
def box (b : S.Box) : Hom (Arrow S.Box) (S.dom b) (S.cod b) := ⟨.box b, .box ⟨rfl, rfl⟩⟩

/-- Evaluate a term as an arrow: the functor that is the identity on boxes. -/
def eval (S : Signature) : ExtrinsicFunctor (Free S) (Arrow S.Box) :=
  (Functor.mk _root_.id box).toExtrinsicFunctor

namespace Arrow

  /-- An arrow is the composite of its boxes. -/
  def quote (f : Arrow S.Box) : Free S := f.inside.foldr (fun b t => .comp (.box b) t) (.id f.cod)

  namespace Hom

    variable {A B C : S.Ob}

    /-- A box then an arrow reads back as the box then the reading. -/
    theorem quote_cons_val (b : Extrinsic.Hom S.Box A B) (f : Hom S.Box B C) :
        (Hom.cons b f).val.quote = .comp (.box b.val) f.val.quote := by
      have e : f.val.quote = f.val.inside.foldr (fun b t => .comp (.box b) t) (.id C) := by
        rw [Arrow.quote, f.property.cod_eq]
      rw [e]
      rfl

    /-- Reading a typed arrow back, by induction on it: reading back keeps the
    typing. -/
    protected def quote (f : Hom S.Box A B) : Free.Hom S A B :=
      ⟨f.val.quote, by
        induction f using Hom.induction with
        | id X => exact .id X
        | cons b f ih =>
          rw [quote_cons_val]
          obtain ⟨b, rfl, rfl⟩ := b
          exact .comp (.box b) ih⟩

    @[simp] theorem quote_val (f : Hom S.Box A B) : f.quote.val = f.val.quote := rfl

    /-- Reading a composite back gives the composite, up to associativity: by
    induction on the first arrow. -/
    theorem quote_comp (f : Hom S.Box A B) (g : Hom S.Box B C) :
        (f.comp g).quote ≈ f.quote.comp g.quote := by
      induction f using Hom.induction with
      | id X =>
        rw [Hom.id_comp]
        exact .symm (.id_comp g.quote.property)
      | cons b f ih =>
        rw [Hom.cons_comp]
        show Free.Rel (Hom.cons b (f.comp g)).val.quote (.comp (Hom.cons b f).val.quote g.val.quote)
        rw [quote_cons_val, quote_cons_val]
        exact .trans (.comp_congr (.refl _) (ih g)) (.symm (.assoc _ _ _))

  end Hom

end Arrow

/-- A term is related to the reading of its evaluation, by induction on the
typed term. -/
theorem quote_eval {A B : S.Ob} (t : Free.Hom S A B) :
    Free.Rel ((eval S).map t).val.quote t.val := by
  induction t using Free.Hom.induction with
  | id A =>
    rw [show (eval S).map (Free.Hom.id A) = ExtrinsicCategory.id A from Functor.map_id A]
    exact .refl _
  | box b =>
    rw [show (eval S).map (Free.Hom.box b) = box b from Functor.map_box b]
    exact .comp_id (.box b)
  | comp f g ihf ihg =>
    rw [show (eval S).map (f.comp g) = ExtrinsicCategory.comp ((eval S).map f) ((eval S).map g)
      from Functor.map_comp f g]
    exact .trans (Arrow.Hom.quote_comp _ _) (.comp_congr ihf ihg)

/-- An arrow is the evaluation of its reading, by induction on the typed
arrow. -/
theorem eval_quote {A B : S.Ob} (f : Arrow.Hom S.Box A B) : (eval S).map f.quote = f := by
  induction f using Arrow.Hom.induction with
  | id X => exact Functor.map_id (F := Functor.mk _root_.id box) X
  | cons b f ih =>
    obtain ⟨b, rfl, rfl⟩ := b
    have hq : (Arrow.Hom.cons (⟨b, rfl, rfl⟩ : Hom S.Box (S.dom b) (S.cod b)) f).quote =
        (Free.Hom.box b).comp f.quote :=
      Subtype.ext (Arrow.Hom.quote_cons_val _ f)
    have e := Functor.map_comp (F := Functor.mk _root_.id box) (Free.Hom.box b) f.quote
    rw [Functor.map_box] at e
    exact (congrArg (Functor.map (Functor.mk _root_.id box)) hq).trans
      (e.trans ((congrArg (Arrow.Hom.comp (box b)) ih).trans (Arrow.Hom.ext rfl)))

/-- **Coherence for `cat`**: evaluation has an inverse up to the relations. -/
def coherence (S : Signature) : (eval S).Inverse where
  quote := Arrow.Hom.quote
  quote_congr h := Free.Rel.of_eq (congrArg Arrow.quote (Arrow.Rel.eq h))
  quote_map f := quote_eval f
  map_quote g := Arrow.Rel.of_eq (congrArg Subtype.val (eval_quote g))
  obj_surjective A := ⟨A, rfl⟩

/-- Arrows are the free category: `eval` is full, faithful and essentially
surjective. -/
theorem free (S : Signature) : (eval S).toFunctor.IsEquivalence := (coherence S).isEquivalence

end DisCoLean.Cat
