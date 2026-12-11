import DisCoLean.Karoubi

/-!
# What is proved of the Karoubi envelope

Scott's theorem: in a cartesian closed category `C`, a reflexive object `U`,
i.e. one with `U ⟶[C] U` a retract of it, is a model of the untyped
λ-calculus, and the idempotents on `U` form a cartesian closed category, a
full subcategory `Retracts U` of the Karoubi envelope of `C`: the types as
retracts of the untyped universe. Its products are Church's pairs in `U`
coerced by the idempotents and its exponentials the functions in `U` coerced
by them. The definitions are restated by `rfl`, and `Audit.lean` covers this
file.

The Python counterpart is `discopy.karoubi.Retract`: Python's `object` plays
the role of `U` in the category of Python functions, with coercions such as
`bool` and `str` as its idempotents. Lean checks no Python: that instance is
an analogy the property matrix tests on sampled inputs, and no theorem here
is about it.
-/

namespace DisCoLean.Statements.Karoubi

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open _root_.DisCoLean.Karoubi _root_.DisCoLean.Karoubi.Retracts

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  {U : C} (R : Reflexive U)

/-! ## Definitions -/

/-- Application uncurries the function part of `U`, abstraction curries and
encodes. -/
theorem app_lam_def {X : C} (g : U ⊗ X ⟶ U) :
    app R = U ◁ R.r ≫ (ihom.ev U).app U ∧ lam R g = curry g ≫ R.s := ⟨rfl, rfl⟩

/-- The product of two retracts pairs their elements, and their exponential
coerces a function by the first on its input and the second on its output. -/
theorem prod_exp_def (P : Retraction (U ⊗ U) U) (a b : Retracts U) :
    (prod P a b).e = P.r ≫ (a.e ⊗ₘ b.e) ≫ P.s
    ∧ (exp R a b).e = lam R (a.e ▷ U ≫ app R ≫ b.e) := ⟨rfl, rfl⟩

/-! ## Theorems -/

/-- β: applying an abstraction substitutes the argument for the bound variable. -/
theorem beta {T X : C} (u : T ⟶ U) (v : T ⟶ X) (g : U ⊗ X ⟶ U) :
    lift u (v ≫ lam R g) ≫ app R = lift u v ≫ g := lift_lam_app R u v g

/-- Church's pairs make `U ⊗ U` a retract of `U`. -/
theorem pairs_retract : pairing R ≫ unpairing R = 𝟙 (U ⊗ U) := (pairs R).s_r

/-- Currying is a bijection between the morphisms from a product of retracts
and those into their exponential, natural in the variable it abstracts. -/
theorem curry_bijective (a b c : Retracts U) :
    Function.Bijective (curry' R (pairs R) (a := a) (b := b) (c := c)) :=
  (curryEquiv R (pairs R) a b c).bijective

include R in
/-- **Scott's theorem**: the retracts of a reflexive object in a cartesian
closed category are cartesian closed. -/
theorem retracts_cartesianClosed' :
    ∃ (_ : CartesianMonoidalCategory (Retracts U)), Nonempty (MonoidalClosed (Retracts U)) :=
  retracts_cartesianClosed R

end DisCoLean.Statements.Karoubi
