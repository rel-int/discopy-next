import DisCoLean.Monoidal.Congruence
import DisCoLean.Monoidal.Functor

/-!
# Coherence: monoidal diagrams are the free monoidal category

`eval` is the functor from the free monoidal category to diagrams that sends a
box to itself, and `quote` reads a diagram back: a layer is the tensor of its
components and a diagram the composite of its layers. They are inverse up to
the relations, so `eval` presents an equivalence of categories, as `Cat.free`.

Each proof owed is an induction on a judgement: on the relation of diagrams
for `quote_congr`, an interchange being an instance of bifunctoriality, on the
typing of terms for `quote_map` and on the typing of diagrams for `map_quote`.
-/

namespace DisCoLean.Monoidal

open CategoryTheory Extrinsic

variable {S : Signature}

section coherence

  variable [DecidableEq S.Ob]

  /-- A box, as a typed diagram. -/
  def box (b : S.Box) : Hom (Diagram S (Ty S)) (S.dom b) (S.cod b) :=
    ⟨.box b, Diagram.Typing.box b⟩

  /-- Evaluate a term as a diagram: the functor that is the identity on boxes. -/
  def eval (S : Signature) [DecidableEq S.Ob] : ExtrinsicFunctor (Free S) (Diagram S (Ty S)) :=
    (Functor.mk (MonoidHom.id _) box).toExtrinsicFunctor

  omit [DecidableEq S.Ob] in
  /-- A type is an identity, a box is itself. -/
  def Layer.Component.quote : Layer.Component S (Ty S) → Free S
    | .plumbing X => .id X
    | .box b => .box b

  omit [DecidableEq S.Ob] in
  /-- A layer is the tensor of its components. -/
  def Layer.quote (l : Layer S (Ty S)) : Free S := l.inside.foldr (.tensor ·.quote ·) (.id 1)

  /-- A diagram is the composite of its layers. -/
  def Diagram.quote (f : Diagram S (Ty S)) : Free S :=
    f.inside.foldr (.comp ·.quote ·) (.id f.cod)

  omit [DecidableEq S.Ob] in
  theorem Layer.Component.Typing.quote {c : Layer.Component S (Ty S)} {X Y : Ty S}
      (h : c.Typing X Y) : c.quote.Typing X Y := by
    cases h with
    | plumbing X => exact .id X
    | box b => exact .box b

  omit [DecidableEq S.Ob] in
  theorem Layer.Typing.quote {l : Layer S (Ty S)} {X Y : Ty S} (h : l.Typing X Y) :
      l.quote.Typing X Y := by
    induction h with
    | nil => exact .id 1
    | cons hc _ ih => exact .tensor hc.quote ih

  /-- Reading back keeps the typing, by induction on the derivation. -/
  theorem Diagram.Typing.quote {f : Diagram S (Ty S)} {A B : Ty S} (h : Cat.Arrow.Typing f A B) :
      (Diagram.quote f).Typing A B := by
    induction h with
    | id X => exact .id X
    | cons hl _ ih => exact .comp hl.2.quote ih

  /-- **Coherence for monoidal diagrams**: evaluation has an inverse up to the
  relations. -/
  def coherence (S : Signature) [DecidableEq S.Ob] : (eval S).Inverse where
    quote f := ⟨Diagram.quote f.val, Diagram.Typing.quote f.property⟩
    quote_congr := sorry -- induction on `Arrow.Rel`: an interchange is `Free.Rel.tensor_comp`
    quote_map := sorry -- induction on `Free.Typing`: `quote` of `comp` and of `tensor`
    map_quote := sorry -- induction on `Arrow.Typing`: a layer of two boxes by `interchange`
    obj_surjective A := ⟨A, rfl⟩

  /-- Monoidal diagrams up to interchange are the free monoidal category:
  `eval` is full, faithful and essentially surjective. -/
  theorem free (S : Signature) [DecidableEq S.Ob] : (eval S).toFunctor.IsEquivalence :=
    (coherence S).isEquivalence

  /-- Both sides are monoidal categories of Mathlib. -/
  example : MonoidalCategory (Extrinsic.Cat (Free S)) := inferInstance
  example : MonoidalCategory (Extrinsic.Cat (Diagram S (Ty S))) := inferInstance

end coherence

end DisCoLean.Monoidal
