import DisCoLean.Mathlib.CategoryTheory.Extrinsic.Checker

/-!
# Arrows: the free category on typed generators

`cat.Arrow(inside, dom, cod)` is a list of boxes with a domain and a
codomain. Here the boxes are any raw arrows with a typing judgement, e.g. the
boxes of a `Cat.Signature` or the layers of a monoidal diagram, so that the
identity, the composition, the judgement and its checker are written once,
for every level of the hierarchy.

The data is raw: `Arrow.Typing` is what `Arrow.__init__` checks, an inductive
judgement, and `Arrow.typing_iff` says the checker decides it.
-/

namespace DisCoLean.Cat

open CategoryTheory Extrinsic

/-- `cat.Arrow(inside, dom, cod)`. -/
structure Arrow (Box : Type) {Ob : Type} [ExtrinsicQuiver Ob Box] where
  inside : List Box
  dom : Ob
  cod : Ob

namespace Arrow

  variable {Ob Box : Type} [ExtrinsicQuiver Ob Box]

  instance [DecidableEq Ob] [DecidableEq Box] : DecidableEq (Arrow Box) := fun f g =>
    decidable_of_iff (f.inside = g.inside ∧ f.dom = g.dom ∧ f.cod = g.cod) <| by
      cases f; cases g; simp

  /-- `Arrow.id`: the empty list of boxes. -/
  def id (X : Ob) : Arrow Box := ⟨[], X, X⟩

  /-- `Arrow.then`, which raises unless the arrows compose. -/
  def comp (f g : Arrow Box) (_composable : f.cod = g.dom) : Arrow Box :=
    ⟨f.inside ++ g.inside, f.dom, g.cod⟩

  /-- A box as an arrow, with the cyclic reference `box.inside == (box, )`. -/
  def box [Checker Box] (b : Box) : Arrow Box := ⟨[b], Checker.dom b, Checker.cod b⟩

  /-- `len(arrow)`. -/
  def length (f : Arrow Box) : Nat := f.inside.length

  /-- What `Arrow.__init__` checks: the identity, and a box then an arrow. -/
  inductive Typing : Arrow Box → Ob → Ob → Prop
    | id (X : Ob) : Typing ⟨[], X, X⟩ X X
    | cons {b : Box} {bs : List Box} {X Y Z : Ob} : ExtrinsicQuiver.Typing b X Y →
        Typing ⟨bs, Y, Z⟩ Y Z → Typing ⟨b :: bs, X, Z⟩ X Z

  instance quiver : ExtrinsicQuiver Ob (Arrow Box) := ⟨Typing⟩

  namespace Typing

    variable {f g : Arrow Box} {A B C X Y Z : Ob} {bs cs : List Box}

    theorem dom_eq (h : f.Typing A B) : f.dom = A := by cases h <;> rfl

    theorem cod_eq (h : f.Typing A B) : f.cod = B := by cases h <;> rfl

    /-- An arrow is typed by its own boundary. -/
    theorem self (h : f.Typing A B) : Typing ⟨f.inside, A, B⟩ A B := by
      obtain rfl := h.dom_eq
      obtain rfl := h.cod_eq
      exact h

    /-- A typed arrow is its boxes between its types. -/
    theorem eq_mk (h : f.Typing A B) : f = ⟨f.inside, A, B⟩ := by
      obtain ⟨bs, X, Y⟩ := f
      obtain rfl := h.dom_eq
      obtain rfl := h.cod_eq
      rfl

    /-- Every box of a typed arrow is typed. -/
    theorem forall_mem (h : Typing ⟨bs, X, Y⟩ X Y) :
        ∀ b ∈ bs, ∃ U V, ExtrinsicQuiver.Typing b U V := by
      induction bs generalizing X with
      | nil => simp
      | cons b bs ih =>
        cases h with
        | cons hb hbs =>
          intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · exact ⟨_, _, hb⟩
          · exact ih hbs c hc

    /-- A map of boxes that keeps their typing, along a map of objects, keeps
    the typing of arrows. -/
    theorem map {Ob' Box' : Type} [ExtrinsicQuiver Ob' Box'] (F : Ob → Ob') (w : Box → Box')
        (hw : ∀ {b : Box} {U V : Ob}, ExtrinsicQuiver.Typing b U V →
          ExtrinsicQuiver.Typing (w b) (F U) (F V))
        (h : Typing ⟨bs, X, Y⟩ X Y) : Typing ⟨bs.map w, F X, F Y⟩ (F X) (F Y) := by
      induction bs generalizing X with
      | nil => cases h; exact .id _
      | cons b bs ih => cases h with | cons hb hbs => exact .cons (hw hb) (ih hbs)

    /-- When a box has one type, so does a list of boxes that is not empty. -/
    theorem unique
        (hu : ∀ {b : Box} {U V U' V' : Ob}, ExtrinsicQuiver.Typing b U V →
          ExtrinsicQuiver.Typing b U' V' → U = U' ∧ V = V')
        {X' Y' : Ob} (hne : bs ≠ []) (h : Typing ⟨bs, X, Y⟩ X Y)
        (h' : Typing ⟨bs, X', Y'⟩ X' Y') : X = X' ∧ Y = Y' := by
      induction bs generalizing X X' with
      | nil => exact absurd rfl hne
      | cons b bs ih =>
        cases h with
        | cons hb hbs =>
          cases h' with
          | cons hb' hbs' =>
            obtain ⟨rfl, rfl⟩ := hu hb hb'
            refine ⟨rfl, ?_⟩
            by_cases hn : bs = []
            · subst hn
              cases hbs
              cases hbs'
              rfl
            · exact (ih hn hbs hbs').2

    /-- Two lists of boxes that meet compose. -/
    theorem append (hf : Typing ⟨bs, X, Y⟩ X Y) (hg : Typing ⟨cs, Y, Z⟩ Y Z) :
        Typing ⟨bs ++ cs, X, Z⟩ X Z := by
      induction bs generalizing X with
      | nil => cases hf; exact hg
      | cons b bs ih => cases hf with | cons hb hbs => exact .cons hb (ih hbs)

    /-- A typed list of boxes splits anywhere, at some object. -/
    theorem split (h : Typing ⟨bs ++ cs, X, Z⟩ X Z) :
        ∃ Y, Typing ⟨bs, X, Y⟩ X Y ∧ Typing ⟨cs, Y, Z⟩ Y Z := by
      induction bs generalizing X with
      | nil => exact ⟨X, .id X, h⟩
      | cons b bs ih =>
        cases h with
        | cons hb hbs =>
          obtain ⟨Y, hl, hr⟩ := ih hbs
          exact ⟨Y, .cons hb hl, hr⟩

    /-- The rule `cut`: typed arrows compose. -/
    theorem comp (hf : f.Typing A B) (hg : g.Typing B C) (h : f.cod = g.dom) :
        (f.comp g h).Typing A C := by
      obtain rfl := hf.dom_eq
      obtain rfl := hg.cod_eq
      exact append hf.self hg.self

    /-- A box that types is an arrow. -/
    theorem box [Checker Box] {b : Box} (h : ExtrinsicQuiver.Typing b X Y) :
        (Arrow.box b).Typing X Y := by
      obtain rfl := Checker.dom_eq h
      obtain rfl := Checker.cod_eq h
      exact .cons h (.id _)

  end Typing

  section check

    variable [Checker Box] [DecidableEq Ob]

    /-- One pass over the boxes: each checks and starts where the last one ends. -/
    def checkFrom : List Box → Ob → Ob → Bool
      | [], X, Z => decide (X = Z)
      | b :: bs, X, Z =>
        Checker.check b && decide (Checker.dom b = X) && checkFrom bs (Checker.cod b) Z

    theorem checkFrom_iff {bs : List Box} {X Z : Ob} :
        checkFrom bs X Z = true ↔ Typing ⟨bs, X, Z⟩ X Z := by
      induction bs generalizing X with
      | nil =>
        simp only [checkFrom, decide_eq_true_eq]
        exact ⟨fun h => h ▸ .id X, fun h => by cases h; rfl⟩
      | cons b bs ih =>
        simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq, ih]
        constructor
        · rintro ⟨⟨hb, rfl⟩, hbs⟩
          exact .cons (Checker.typing_of_check hb) hbs
        · intro h
          cases h with
          | cons hb hbs =>
            obtain rfl := Checker.cod_eq hb
            exact ⟨⟨Checker.check_eq hb, Checker.dom_eq hb⟩, hbs⟩

    /-- The checker of arrows, given one of boxes: decidable typing at every level. -/
    instance checker : Checker (Arrow Box) where
      dom := dom
      cod := cod
      check f := checkFrom f.inside f.dom f.cod
      typing_iff {f A B} := by
        constructor
        · intro h
          exact ⟨checkFrom_iff.2 (by obtain rfl := h.dom_eq; obtain rfl := h.cod_eq; exact h),
            h.dom_eq, h.cod_eq⟩
        · rintro ⟨h, rfl, rfl⟩
          exact checkFrom_iff.1 h

  end check

end Arrow

end DisCoLean.Cat
