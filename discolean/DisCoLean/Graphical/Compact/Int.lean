import DisCoLean.Graphical.Decide

/-!
# Two-way terms

The Int-construction of A. Joyal, R. Street and D. Verity, *Traced monoidal
categories* (1996), on the terms of symmetric traced categories. An object is a
pair of object terms, one for the wires that go forwards and one for those that
go backwards. A two-way term from `X` to `Y` is a term from `X.1 ⊗ Y.2` to
`Y.1 ⊗ X.2`, and two of them compose by joining the wires between them both ways.

`TwoWay.eval_eq` proves an equation between two-way terms by computing the
diagrams of its two sides, with a box for each morphism in it.
-/

namespace DisCoLean.Graphical

open CategoryTheory

universe u v

/-- The wires that go forwards and those that go backwards. -/
abbrev TwoWay (α : Type u) : Type u := Obj α × Obj α

/-- The two-way terms. -/
def TwoWay.Hom (S : Signature.{u, v}) (X Y : TwoWay S.Ob) : Type (max u v) :=
  Term S (.tensor X.1 Y.2) (.tensor Y.1 X.2)

namespace TwoWay

  variable {S : Signature.{u, v}}

  /-- The tensor of two-way objects, in each direction. -/
  abbrev tensor {α : Type u} (X Y : TwoWay α) : TwoWay α := (.tensor X.1 Y.1, .tensor X.2 Y.2)

  /-- The wires that go neither way. -/
  abbrev unit {α : Type u} : TwoWay α := (.unit, .unit)

  /-- The dual turns each wire around. -/
  abbrev dual {α : Type u} (X : TwoWay α) : TwoWay α := (X.2, X.1)

end TwoWay

namespace Term

  variable {S : Signature.{u, v}}

  /-- The swap of the last two of three object terms. -/
  def swapLast (X Y Z : Obj S.Ob) : Term S (.tensor (.tensor X Y) Z) (.tensor (.tensor X Z) Y) :=
    .comp (.assoc X Y Z) (.comp (.tensor (.id X) (.braid Y Z)) (.assocInv X Z Y))

  /-- The swap of the middle two of four object terms. -/
  def swapMiddle (W X Y Z : Obj S.Ob) :
      Term S (.tensor (.tensor W X) (.tensor Y Z)) (.tensor (.tensor W Y) (.tensor X Z)) :=
    .comp (.assocInv (.tensor W X) Y Z)
      (.comp (.tensor (swapLast W X Y) (.id Z)) (.assoc (.tensor W Y) X Z))

end Term

namespace TwoWay.Hom

  variable {S : Signature.{u, v}} {X Y Z X' Y' : TwoWay S.Ob}

  /-- Two terms, one in each direction. -/
  abbrev pair (f : Term S X.1 Y.1) (g : Term S Y.2 X.2) : Hom S X Y := Term.tensor f g

  variable (S) in
  /-- The identity, both ways. -/
  def id (X : TwoWay S.Ob) : Hom S X X := pair (.id X.1) (.id X.2)

  /-- The composition: the wires of `Y` are joined forwards by a composition, and
  backwards by a trace. -/
  def comp (f : Hom S X Y) (g : Hom S Y Z) : Hom S X Z :=
    Term.trace Y.2 (Term.comp (.swapLast X.1 Z.2 Y.2) (Term.comp (Term.tensor f (.id Z.2))
      (Term.comp (.swapLast Y.1 X.2 Z.2) (Term.comp (Term.tensor g (.id X.2))
        (.swapLast Z.1 Y.2 X.2)))))

  /-- The tensor, side by side. -/
  def tensor (f : Hom S X Y) (g : Hom S X' Y') : Hom S (X.tensor X') (Y.tensor Y') :=
    Term.comp (.swapMiddle X.1 X'.1 Y.2 Y'.2) (Term.comp (Term.tensor f g)
      (.swapMiddle Y.1 X.2 Y'.1 X'.2))

  theorem comp_congr {f f' : Hom S X Y} {g g' : Hom S Y Z} (hf : Follows f f') (hg : Follows g g') :
      Follows (f.comp g) (f'.comp g') :=
    .trace (.comp (.refl _) (.comp (.tensor hf (.refl _))
      (.comp (.refl _) (.comp (.tensor hg (.refl _)) (.refl _)))))

  theorem tensor_congr {f f' : Hom S X Y} {g g' : Hom S X' Y'} (hf : Follows f f')
      (hg : Follows g g') : Follows (f.tensor g) (f'.tensor g') :=
    .comp (.refl _) (.comp (.tensor hf hg) (.refl _))

  variable (S) in
  /-- The associator. -/
  def assoc (X Y Z : TwoWay S.Ob) : Hom S ((X.tensor Y).tensor Z) (X.tensor (Y.tensor Z)) :=
    pair (.assoc X.1 Y.1 Z.1) (.assocInv X.2 Y.2 Z.2)

  variable (S) in
  /-- The inverse of the associator. -/
  def assocInv (X Y Z : TwoWay S.Ob) : Hom S (X.tensor (Y.tensor Z)) ((X.tensor Y).tensor Z) :=
    pair (.assocInv X.1 Y.1 Z.1) (.assoc X.2 Y.2 Z.2)

  variable (S) in
  /-- The left unitor. -/
  def leftUnitor (X : TwoWay S.Ob) : Hom S (unit.tensor X) X :=
    pair (.leftUnitor X.1) (.leftUnitorInv X.2)

  variable (S) in
  /-- The inverse of the left unitor. -/
  def leftUnitorInv (X : TwoWay S.Ob) : Hom S X (unit.tensor X) :=
    pair (.leftUnitorInv X.1) (.leftUnitor X.2)

  variable (S) in
  /-- The right unitor. -/
  def rightUnitor (X : TwoWay S.Ob) : Hom S (X.tensor unit) X :=
    pair (.rightUnitor X.1) (.rightUnitorInv X.2)

  variable (S) in
  /-- The inverse of the right unitor. -/
  def rightUnitorInv (X : TwoWay S.Ob) : Hom S X (X.tensor unit) :=
    pair (.rightUnitorInv X.1) (.rightUnitor X.2)

  variable (S) in
  /-- The symmetry. -/
  def braid (X Y : TwoWay S.Ob) : Hom S (X.tensor Y) (Y.tensor X) :=
    pair (.braid X.1 Y.1) (.braid Y.2 X.2)

  variable (S) in
  /-- The unit `I → X* ⊗ X`: what comes back on `X` goes out on `X*`, and conversely. -/
  def unit (X : TwoWay S.Ob) : Hom S TwoWay.unit (X.dual.tensor X) :=
    Term.comp (Term.leftUnitor _) (Term.comp (Term.braid X.1 X.2) (Term.rightUnitorInv _))

  variable (S) in
  /-- The counit `X ⊗ X* → I`. -/
  def counit (X : TwoWay S.Ob) : Hom S (X.tensor X.dual) TwoWay.unit :=
    Term.comp (Term.rightUnitor _) (Term.comp (Term.braid X.1 X.2) (Term.leftUnitorInv _))

end TwoWay.Hom

/-! ### Equations between two-way terms -/

namespace TwoWay

  /-- A two-way object variable. -/
  abbrev var (i : ℕ) : TwoWay (ℕ × Bool) := (.of (i, true), .of (i, false))

  /-- The signature with a box for each two-way morphism that is listed, between two variables. -/
  abbrev arrows (l : List (ℕ × ℕ)) : Signature.{0, 0} where
    Ob := ℕ × Bool
    Box := Fin l.length
    dom b := .tensor (var (l.get b).1).1 (var (l.get b).2).2
    cod b := .tensor (var (l.get b).2).1 (var (l.get b).1).2

  /-- One of the listed morphisms. -/
  def Hom.box (l : List (ℕ × ℕ)) (b : Fin l.length) :
      Hom (arrows l) (var (l.get b).1) (var (l.get b).2) := Term.box (S := arrows l) b

  variable {S : Signature.{u, v}}

  /-- The object terms that variables stand for. -/
  def obs (O : List (TwoWay S.Ob)) (a : ℕ × Bool) : Free S :=
    match a with
    | (i, true) => (O.getD i unit).1
    | (i, false) => (O.getD i unit).2

  /-- **An equation between two-way terms, by computing the diagrams of its two sides.** -/
  theorem eval_eq (O : List (TwoWay S.Ob)) (l : List (ℕ × ℕ))
      (G : ∀ b : Fin l.length, Hom S (O.getD (l.get b).1 unit) (O.getD (l.get b).2 unit))
      {X Y : TwoWay (ℕ × Bool)} (t s : Hom (arrows l) X Y)
      (h : Term.check (S := arrows l) Fin.val t s = true) :
      Term.eval (S := arrows l) (obs O) (fun b => Free.of (G b)) t =
        Term.eval (S := arrows l) (obs O) (fun b => Free.of (G b)) s :=
    eval_eq_of_check (S := arrows l) Fin.val_injective _ _ t s h

end TwoWay

end DisCoLean.Graphical
