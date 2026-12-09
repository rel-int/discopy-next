import DisCoLean.Cat.Congruence
import DisCoLean.Cat.Functor

/-!
# Coherence: arrows are the free category

`eval` is the functor from the free category to arrows that sends a box to
itself, and `quote` reads an arrow back as the composite of its boxes. They
are inverse up to the relations, so `eval` presents an equivalence of
categories: full, faithful and essentially surjective.

Every level states its coherence this way. Each of the three proofs is an
induction on a judgement: on the relation of arrows for `quote_congr`, on the
typing of terms for `quote_map` and on the typing of arrows for `map_quote`.
-/

namespace DisCoLean.Cat

open CategoryTheory Extrinsic

variable {S : Signature}

/-- `cat` compares arrows of boxes on the nose. -/
instance : Congruence S.Box := ⟨fun _ _ => False⟩

instance : Congruence.Discrete S.Box := ⟨fun h => h⟩

/-- A box, as a typed arrow. -/
def box (b : S.Box) : Hom (Arrow S.Box) (S.dom b) (S.cod b) := ⟨.box b, .box ⟨rfl, rfl⟩⟩

/-- Evaluate a term as an arrow: the functor that is the identity on boxes. -/
def eval (S : Signature) : ExtrinsicFunctor (Free S) (Arrow S.Box) :=
  (Functor.mk _root_.id box).toExtrinsicFunctor

namespace Arrow

  /-- An arrow is the composite of its boxes. -/
  def quote (f : Arrow S.Box) : Free S := f.inside.foldr (fun b t => .comp (.box b) t) (.id f.cod)

  /-- Reading back keeps the typing, by induction on the derivation. -/
  theorem Typing.quote {f : Arrow S.Box} {A B : S.Ob} (h : f.Typing A B) : f.quote.Typing A B := by
    induction h with
    | id X => exact .id X
    | cons hb _ ih =>
      obtain ⟨rfl, rfl⟩ := hb
      exact .comp (.box _) ih

  /-- Reading a composite back gives the composite, up to associativity. -/
  theorem quote_append {bs cs : List S.Box} {X Y Z : S.Ob} (h : Typing ⟨bs, X, Y⟩ X Y)
      (h' : Typing ⟨cs, Y, Z⟩ Y Z) :
      Free.Rel (quote ⟨bs ++ cs, X, Z⟩) (.comp (quote ⟨bs, X, Y⟩) (quote ⟨cs, Y, Z⟩)) := by
    induction bs generalizing X with
    | nil =>
      cases h
      exact .symm (.id_comp h'.quote)
    | cons b bs ih =>
      cases h with
      | cons hb hbs => exact .trans (.comp_congr (.refl _) (ih hbs)) (.symm (.assoc _ _ _))

  /-- Reading a composite back gives the composite, up to associativity. -/
  theorem quote_comp {f g : Arrow S.Box} {A B C : S.Ob} (hf : f.Typing A B) (hg : g.Typing B C)
      (h : f.cod = g.dom) : Free.Rel (f.comp g h).quote (.comp f.quote g.quote) := by
    obtain ⟨bs, X, Y⟩ := f
    obtain ⟨cs, Y', Z⟩ := g
    have hX : X = A := hf.dom_eq
    have hY : Y = B := hf.cod_eq
    have hY' : Y' = B := hg.dom_eq
    have hZ : Z = C := hg.cod_eq
    subst hX hY hY' hZ
    exact quote_append hf hg

end Arrow

/-- A term is related to the reading of its evaluation, by induction on its
typing. -/
theorem quote_eval {t : Free S} {A B : S.Ob} (h : t.Typing A B) :
    Free.Rel ((eval S).map ⟨t, h⟩).val.quote t := by
  induction h with
  | id X =>
    rw [show (eval S).map ⟨.id X, .id X⟩ = ExtrinsicCategory.id X from
      Functor.apply_id X (.id X)]
    exact .refl _
  | box b =>
    rw [show (eval S).map ⟨.box b, .box b⟩ = box b from Functor.apply_box b (.box b)]
    exact .comp_id (.box b)
  | @comp f g A B C hf hg ihf ihg =>
    rw [show (eval S).map ⟨.comp f g, .comp hf hg⟩ =
      ExtrinsicCategory.comp ((eval S).map ⟨f, hf⟩) ((eval S).map ⟨g, hg⟩)
      from Functor.apply_comp hf hg (.comp hf hg)]
    have hf' := ((eval S).map ⟨f, hf⟩).property
    have hg' := ((eval S).map ⟨g, hg⟩).property
    exact .trans (Arrow.quote_comp hf' hg' (hf'.cod_eq.trans hg'.dom_eq.symm))
      (.comp_congr ihf ihg)

/-- An arrow is the evaluation of its reading, by induction on its typing. -/
theorem eval_quote {f : Arrow S.Box} {A B : S.Ob} (h : f.Typing A B) :
    ((eval S).map ⟨f.quote, h.quote⟩).val = f := by
  induction h with
  | id X => exact congrArg Subtype.val (Functor.apply_id X (.id X))
  | @cons b bs X Y Z hb hbs ih =>
    have hX : S.dom b = X := hb.1
    have hY : S.cod b = Y := hb.2
    subst hX hY
    have e := Functor.apply_comp (F := Functor.mk _root_.id box) (Free.Typing.box b) hbs.quote
      (Free.Typing.comp (.box b) hbs.quote)
    rw [Functor.apply_box] at e
    refine (congrArg Subtype.val e).trans ?_
    show Arrow.mk ([b] ++ ((eval S).map ⟨Arrow.quote ⟨bs, S.cod b, Z⟩, hbs.quote⟩).val.inside)
      (S.dom b) ((eval S).map ⟨Arrow.quote ⟨bs, S.cod b, Z⟩, hbs.quote⟩).val.cod = _
    rw [ih]
    rfl

/-- **Coherence for `cat`**: evaluation has an inverse up to the relations. -/
def coherence (S : Signature) : (eval S).Inverse where
  quote f := ⟨f.val.quote, f.property.quote⟩
  quote_congr h := Free.Rel.of_eq (congrArg Arrow.quote (Arrow.Rel.eq h))
  quote_map f := quote_eval f.property
  map_quote g := Arrow.Rel.of_eq (eval_quote g.property)
  obj_surjective A := ⟨A, rfl⟩

/-- Arrows are the free category: `eval` is full, faithful and essentially
surjective. -/
theorem free (S : Signature) : (eval S).toFunctor.IsEquivalence := (coherence S).isEquivalence

end DisCoLean.Cat
