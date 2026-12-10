import DisCoLean.Rigid.Signature

/-!
# The free rigid category, as theory

`abc.RigidCategory` adds to `abc.MonoidalCategory` the cup and the cap of a
wire and the snake equations. The adjoints of a type, its cups and its caps
are defined from those of its wires by the axioms `cups_coherence` and
`caps_coherence`, which hold by construction, and the transposes of a term
from them.

The snake equations are stated of the wires, which generate those of the
types. The adjoints of a box, `Box.r` and `Box.l`, are not generators here: a
term has its transposes.
-/

namespace DisCoLean.Rigid

open Monoidal (Free Ty)
open FreeMonoid (of ofList toList)

variable {S : Monoidal.Signature} [Structure S]

/-- `Ty.r`: the right adjoints of the wires of a type, in reverse. -/
def r (X : Ty S) : Ty S := ofList ((toList X).map Structure.r).reverse

/-- `Ty.l`: the left adjoints of the wires of a type, in reverse. -/
def l (X : Ty S) : Ty S := ofList ((toList X).map Structure.r.symm).reverse

theorem r_of_mul (x : S.Ob) (X : Ty S) : r (of x * X) = r X * of (Structure.r x) := by
  apply FreeMonoid.toList.injective
  simp [r]

theorem l_of_mul (x : S.Ob) (X : Ty S) : l (of x * X) = l X * of (Structure.r.symm x) := by
  apply FreeMonoid.toList.injective
  simp [l]

/-- `X.r.l == X`. -/
theorem l_r (X : Ty S) : l (r X) = X := by
  apply FreeMonoid.toList.injective
  simp [l, r, List.map_reverse]

/-- `X.l.r == X`. -/
theorem r_l (X : Ty S) : r (l X) = X := by
  apply FreeMonoid.toList.injective
  simp [l, r, List.map_reverse]

/-- `Diagram.cups(X, X.r)`, by the axiom `cups_coherence`. -/
def cups : List S.Ob → Free S
  | [] => .id 1
  | x :: X => .comp (.tensor (.id (of x)) (.tensor (cups X) (.id (of (Structure.r x)))))
      (Structure.cup x)

/-- `Diagram.caps(X, X.l)`, by the axiom `caps_coherence`. -/
def caps : List S.Ob → Free S
  | [] => .id 1
  | x :: X => .comp (Structure.cap x)
      (.tensor (.id (of x)) (.tensor (caps X) (.id (of (Structure.r.symm x)))))

/-- The cups of a type go from the type and its right adjoint to the unit,
by induction on the type. -/
theorem typing_cups : ∀ X : List S.Ob, (cups X).Typing (ofList X * r (ofList X)) 1
  | [] => (Free.Typing.id 1).cast (by simp [r]) rfl
  | x :: X =>
    have h : (Free.tensor (.id (of x)) (.tensor (cups X) (.id (of (Structure.r x))))).Typing
        (of x * (ofList X * r (ofList X) * of (Structure.r x))) (of x * (1 * of (Structure.r x))) :=
      .tensor (.id _) (.tensor (typing_cups X) (.id _))
    (Free.Typing.comp (h.cast rfl (by rw [one_mul])) (Structure.typing_cup x)).cast
      (by rw [show ofList (x :: X) = of x * ofList X from rfl, r_of_mul]; simp only [mul_assoc])
      rfl

/-- The caps of a type go from the unit to the type and its left adjoint, by
induction on the type. -/
theorem typing_caps : ∀ X : List S.Ob, (caps X).Typing 1 (ofList X * l (ofList X))
  | [] => (Free.Typing.id 1).cast rfl (by simp [l])
  | x :: X =>
    have h : (Free.tensor (.id (of x)) (.tensor (caps X) (.id (of (Structure.r.symm x))))).Typing
        (of x * (1 * of (Structure.r.symm x)))
        (of x * (ofList X * l (ofList X) * of (Structure.r.symm x))) :=
      .tensor (.id _) (.tensor (typing_caps X) (.id _))
    (Free.Typing.comp (Structure.typing_cap x) (h.cast (by rw [one_mul]) rfl)).cast rfl
      (by rw [show ofList (x :: X) = of x * ofList X from rfl, l_of_mul]; simp only [mul_assoc])

/-- `Diagram.transpose`, on the right. -/
def transpose (f : Free S) (A B : Ty S) : Free S :=
  .comp (.tensor (caps (toList (r A))) (.id (r B)))
    (.comp (.tensor (.id (r A)) (.tensor f (.id (r B))))
      (.tensor (.id (r A)) (cups (toList B))))

/-- `Diagram.transpose`, on the left. -/
def transpose_left (f : Free S) (A B : Ty S) : Free S :=
  .comp (.tensor (.id (l B)) (caps (toList A)))
    (.comp (.tensor (.tensor (.id (l B)) f) (.id (l A)))
      (.tensor (cups (toList (l B))) (.id (l A))))

/-- The right transpose goes between the right adjoints, the other way. -/
theorem typing_transpose {f : Free S} {A B : Ty S} (hf : f.Typing A B) :
    (transpose f A B).Typing (r B) (r A) := by
  have h1 : (Free.tensor (caps (toList (r A))) (.id (r B))).Typing (1 * r B) (r A * A * r B) :=
    .tensor ((typing_caps (toList (r A))).cast rfl (by rw [FreeMonoid.ofList_toList, l_r]))
      (.id _)
  have h2 : (Free.tensor (.id (r A)) (.tensor f (.id (r B)))).Typing (r A * (A * r B))
      (r A * (B * r B)) := .tensor (.id _) (.tensor hf (.id _))
  have h3 : (Free.tensor (.id (r A)) (cups (toList B))).Typing (r A * (B * r B)) (r A * 1) :=
    .tensor (.id _) (typing_cups (toList B))
  exact (h1.comp ((h2.comp h3).cast (mul_assoc _ _ _).symm rfl)).cast (one_mul _) (mul_one _)

/-- The left transpose goes between the left adjoints, the other way. -/
theorem typing_transpose_left {f : Free S} {A B : Ty S} (hf : f.Typing A B) :
    (transpose_left f A B).Typing (l B) (l A) := by
  have h1 : (Free.tensor (.id (l B)) (caps (toList A))).Typing (l B * 1) (l B * (A * l A)) :=
    .tensor (.id _) (typing_caps (toList A))
  have h2 : (Free.tensor (.tensor (.id (l B)) f) (.id (l A))).Typing (l B * A * l A)
      (l B * B * l A) := .tensor (.tensor (.id _) hf) (.id _)
  have h3 : (Free.tensor (cups (toList (l B))) (.id (l A))).Typing (l B * B * l A) (1 * l A) :=
    .tensor ((typing_cups (toList (l B))).cast (by rw [FreeMonoid.ofList_toList, r_l]) rfl)
      (.id _)
  exact (h1.comp ((h2.comp h3).cast (mul_assoc _ _ _) rfl)).cast (mul_one _) (one_mul _)

/-- A constructor for each side of the axiom `snake_equations` of
`abc.RigidCategory`. -/
inductive Ax : Free S → Free S → Prop
  /-- `x @ caps(x.r, x) >> cups(x, x.r) @ x == id(x)`. -/
  | snake_right (x : S.Ob) :
      Ax (.comp (.tensor (.id (of x)) (Structure.cap (Structure.r x)))
        (.tensor (Structure.cup x) (.id (of x)))) (.id (of x))
  /-- `caps(x, x.l) @ x >> x @ cups(x.l, x) == id(x)`. -/
  | snake_left (x : S.Ob) :
      Ax (.comp (.tensor (Structure.cap x) (.id (of x)))
        (.tensor (.id (of x)) (Structure.cup (Structure.r.symm x)))) (.id (of x))

/-- An axiom relates two terms of the same type. -/
theorem Ax.typing {t u : Free S} (h : Ax t u) : ∃ A B, t.Typing A B ∧ u.Typing A B := by
  cases h with
  | snake_right x =>
    have hc : (Structure.cap (Structure.r x)).Typing 1 (of (Structure.r x) * of x) :=
      (Structure.typing_cap (Structure.r x)).cast rfl (by rw [Equiv.symm_apply_apply])
    have h : (Free.tensor (.id (of x)) (Structure.cap (Structure.r x))).Typing (of x * 1)
        (of x * (of (Structure.r x) * of x)) := .tensor (.id _) hc
    have h' : (Free.tensor (Structure.cup x) (.id (of x))).Typing
        (of x * of (Structure.r x) * of x) (1 * of x) := .tensor (Structure.typing_cup x) (.id _)
    exact ⟨of x, of x, (h.comp (h'.cast (mul_assoc _ _ _) rfl)).cast (mul_one _) (one_mul _),
      .id _⟩
  | snake_left x =>
    have hc : (Structure.cup (Structure.r.symm x)).Typing (of (Structure.r.symm x) * of x) 1 :=
      (Structure.typing_cup (Structure.r.symm x)).cast (by rw [Equiv.apply_symm_apply]) rfl
    have h : (Free.tensor (Structure.cap x) (.id (of x))).Typing (1 * of x)
        (of x * of (Structure.r.symm x) * of x) := .tensor (Structure.typing_cap x) (.id _)
    have h' : (Free.tensor (.id (of x)) (Structure.cup (Structure.r.symm x))).Typing
        (of x * (of (Structure.r.symm x) * of x)) (of x * 1) := .tensor (.id _) hc
    exact ⟨of x, of x, (h.comp (h'.cast (mul_assoc _ _ _).symm rfl)).cast (one_mul _) (mul_one _),
      .id _⟩

/-- The free rigid category: the terms of `abc.MonoidalCategory` on the
boxes, the cups and the caps, up to its axioms and the snake equations. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := ⟨Ax, Ax.typing⟩

end DisCoLean.Rigid
