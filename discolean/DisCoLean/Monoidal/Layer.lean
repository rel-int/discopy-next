import DisCoLean.Monoidal.Plumbing
import DisCoLean.Cat.Arrow

/-!
# Layers

`monoidal.Layer(*inside)` is a tensor of boxes and plumbing, written once for
every level: its components are the boxes of the signature and the plumbing
of the level. `Layer.normalise` is the canonical word that `Layer.__init__`
stores, `Layer.valid` what it accepts, and `Layer.Typing` the judgement that
a layer goes from a type to a type. A valid layer is a generator of the free
category `Cat.Arrow` of diagrams.
-/

namespace DisCoLean.Monoidal

open CategoryTheory Extrinsic

variable {S : Signature} {P : Type}

/-- A component of a layer, plumbing or a box: `Ty | Box` in `monoidal`. -/
inductive Layer.Component (S : Signature) (P : Type)
  | plumbing (p : P)
  | box (b : S.Box)

/-- `monoidal.Layer(*inside)`. -/
structure Layer (S : Signature) (P : Type) where
  inside : List (Layer.Component S P)

namespace Layer

  instance [DecidableEq S.Box] [DecidableEq P] : DecidableEq (Component S P)
    | .plumbing p, .plumbing q => decidable_of_iff (p = q) (by simp)
    | .box b, .box c => decidable_of_iff (b = c) (by simp)
    | .plumbing _, .box _ => isFalse (by simp)
    | .box _, .plumbing _ => isFalse (by simp)

  instance [DecidableEq S.Box] [DecidableEq P] : DecidableEq (Layer S P) := fun l m =>
    decidable_of_iff (l.inside = m.inside) (by cases l; cases m; simp)

  variable [Monoid P] [Plumbing S P]

  namespace Component

    def dom : Component S P → Ty S
      | .plumbing p => Plumbing.dom (S := S) p
      | .box b => S.dom b

    def cod : Component S P → Ty S
      | .plumbing p => Plumbing.cod (S := S) p
      | .box b => S.cod b

    /-- A type, as a component. -/
    def ty (X : Ty S) : Component S P := .plumbing (Plumbing.id (S := S) X)

    /-- A box, or plumbing other than a type: what `Layer.boxes` lists. -/
    def isBox : Component S P → Prop
      | .plumbing p => p ≠ Plumbing.id (S := S) (P := P) (Plumbing.dom (S := S) p)
      | .box _ => True

    instance [DecidableEq P] (c : Component S P) : Decidable c.isBox := by
      cases c <;> unfold isBox <;> infer_instance

    /-- A component goes from its domain to its codomain. -/
    inductive Typing : Component S P → Ty S → Ty S → Prop
      | plumbing (p : P) :
          Typing (.plumbing p) (Plumbing.dom (S := S) p) (Plumbing.cod (S := S) p)
      | box (b : S.Box) : Typing (.box b) (S.dom b) (S.cod b)

    theorem typing_iff {c : Component S P} {X Y : Ty S} :
        c.Typing X Y ↔ c.dom = X ∧ c.cod = Y := by
      constructor
      · intro h
        cases h <;> exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        cases c
        · exact .plumbing _
        · exact .box _

  end Component

  def dom (l : Layer S P) : Ty S := (l.inside.map Component.dom).prod
  def cod (l : Layer S P) : Ty S := (l.inside.map Component.cod).prod

  /-- `Layer.boxes`: the components that are not types. -/
  def boxes [DecidableEq P] (l : Layer S P) : List (Component S P) :=
    l.inside.filter (decide ·.isBox)

  /-- `Layer.normalise`: drop empty plumbing, tensor consecutive plumbing. -/
  def normalise [DecidableEq P] : List (Component S P) → List (Component S P)
    | [] => []
    | .box b :: cs => .box b :: normalise cs
    | .plumbing p :: cs =>
      if p = 1 then normalise cs else
      match normalise cs with
      | .plumbing q :: ds => .plumbing (p * q) :: ds
      | ds => .plumbing p :: ds

  /-- What `Layer.__init__` accepts: a normalised word with a box. -/
  def valid [DecidableEq P] (l : Layer S P) : Prop := normalise l.inside = l.inside ∧ l.boxes ≠ []

  instance [DecidableEq S.Box] [DecidableEq P] (l : Layer S P) : Decidable l.valid := by
    unfold valid; infer_instance

  /-- `Layer.tensor`. -/
  def tensor [DecidableEq P] (l m : Layer S P) : Layer S P := ⟨normalise (l.inside ++ m.inside)⟩

  /-- `X @ layer @ Y`. -/
  def whisker [DecidableEq P] (X : Ty S) (l : Layer S P) (Y : Ty S) : Layer S P :=
    ⟨normalise (.ty X :: l.inside ++ [.ty Y])⟩

  /-- A layer goes from the tensor of the domains of its components to that
  of their codomains. -/
  inductive Typing : Layer S P → Ty S → Ty S → Prop
    | nil : Typing ⟨[]⟩ 1 1
    | cons {c : Component S P} {cs : List (Component S P)} {X Y Z W : Ty S} :
        c.Typing X Y → Typing ⟨cs⟩ Z W → Typing ⟨c :: cs⟩ (X * Z) (Y * W)

  theorem typing_iff {l : Layer S P} {X Y : Ty S} : l.Typing X Y ↔ l.dom = X ∧ l.cod = Y := by
    constructor
    · intro h
      induction h with
      | nil => exact ⟨rfl, rfl⟩
      | cons hc _ ih =>
        obtain ⟨rfl, rfl⟩ := Component.typing_iff.1 hc
        obtain ⟨rfl, rfl⟩ := ih
        exact ⟨List.prod_cons, List.prod_cons⟩
    · rintro ⟨rfl, rfl⟩
      obtain ⟨cs⟩ := l
      induction cs with
      | nil => exact .nil
      | cons c cs ih =>
        have hc : c.Typing c.dom c.cod := Component.typing_iff.2 ⟨rfl, rfl⟩
        have h := Typing.cons hc ih
        have hd : dom (⟨c :: cs⟩ : Layer S P) = c.dom * dom ⟨cs⟩ := List.prod_cons
        have hcod : cod (⟨c :: cs⟩ : Layer S P) = c.cod * cod ⟨cs⟩ := List.prod_cons
        rw [hd, hcod]
        exact h

  variable [DecidableEq P]

  /-- A generator of diagrams: a layer `Layer.__init__` accepts, with its boundary. -/
  instance quiver : ExtrinsicQuiver (Ty S) (Layer S P) := ⟨fun l X Y => l.valid ∧ l.Typing X Y⟩

  /-- The checks of `Layer.__init__`. -/
  instance checker [DecidableEq S.Box] : Checker (Layer S P) where
    dom := dom
    cod := cod
    check l := decide l.valid
    typing_iff := ⟨fun h => ⟨decide_eq_true h.1, typing_iff.1 h.2⟩,
      fun h => ⟨of_decide_eq_true h.1, typing_iff.2 h.2⟩⟩

  /-- A box alone is a layer. -/
  theorem typing_box (b : S.Box) :
      ExtrinsicQuiver.Typing (⟨[.box b]⟩ : Layer S P) (S.dom b) (S.cod b) := by
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · simp [boxes, Component.isBox]
    · have h : Typing (P := P) _ _ _ := Typing.cons (.box b) .nil
      rwa [mul_one, mul_one] at h

end Layer

end DisCoLean.Monoidal
