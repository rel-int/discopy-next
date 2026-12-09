/-
Copyright (c) 2026 nightmare6728. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: nightmare6728
-/
module

public import DisCoLean.Mathlib.CategoryTheory.Extrinsic.Basic

/-!
# Checkers of a typing judgement

The typing judgement of an `ExtrinsicQuiver` is a proposition. A program
computes it: a raw arrow knows its domain and its codomain, and a check says
whether it is well-formed. A `Checker` is that program, proved sound and
complete for the judgement, which is then decidable and functional.

## Main definitions

* `Extrinsic.Checker Ar`: the domain, the codomain and the check of a raw
  arrow, with `Typing f A B ↔ check f ∧ dom f = A ∧ cod f = B`.

## Main statements

* `Extrinsic.Checker.unique`: a raw arrow has at most one type.
* `Extrinsic.Checker.decidableTyping`: the judgement is decidable.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Extrinsic

open ExtrinsicQuiver (Typing)

/-- A sound and complete checker of the typing judgement of raw arrows. -/
class Checker {Ob : outParam (Type u)} (Ar : Type v) [ExtrinsicQuiver Ob Ar] where
  /-- The domain of a raw arrow. -/
  dom : Ar → Ob
  /-- The codomain of a raw arrow. -/
  cod : Ar → Ob
  /-- Whether a raw arrow is well-formed. -/
  check : Ar → Bool
  typing_iff {f : Ar} {A B : Ob} : Typing f A B ↔ check f = true ∧ dom f = A ∧ cod f = B

namespace Checker

variable {Ob : Type u} {Ar : Type v} [ExtrinsicQuiver Ob Ar] [Checker Ar] {f : Ar}
  {A B A' B' : Ob}

theorem dom_eq (h : Typing f A B) : dom f = A := (typing_iff.1 h).2.1

theorem cod_eq (h : Typing f A B) : cod f = B := (typing_iff.1 h).2.2

theorem check_eq (h : Typing f A B) : check f = true := (typing_iff.1 h).1

/-- A raw arrow that checks is typed by its own boundary. -/
theorem typing_of_check (h : check f = true) : Typing f (dom f) (cod f) :=
  typing_iff.2 ⟨h, rfl, rfl⟩

/-- A raw arrow has at most one type. -/
theorem unique (h : Typing f A B) (h' : Typing f A' B') : A = A' ∧ B = B' :=
  ⟨(dom_eq h).symm.trans (dom_eq h'), (cod_eq h).symm.trans (cod_eq h')⟩

/-- The typing judgement is decidable: run the checker. -/
instance decidableTyping [DecidableEq Ob] (f : Ar) (A B : Ob) : Decidable (Typing f A B) :=
  decidable_of_iff _ typing_iff.symm

end Checker
end CategoryTheory.Extrinsic
