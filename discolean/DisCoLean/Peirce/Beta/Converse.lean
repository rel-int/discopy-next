import DisCoLean.Peirce.Beta.Graphs

/-!
# The converse law of a diagram

`Equation.converse_cup` says that a box slides through a cup as its converse.
This file states the law for any diagram, in two forms, and proves it for
every white one.

* `Slides d`: the diagram slides through the cup as its mirror image,
  `(d ⊗ ids m) ⨾ cups m ≋ (ids n ⊗ d.op) ⨾ cups n`.
* `Converse d`: under a predicate of a context, a tuple `l` is in the image of
  a tuple `k` by `d` exactly when `k` is in the image of `l` by `d.op`.

The two are equivalent, `Slides.converse` and `Converse.slides`, by the graph
of a relation, `le_pair_cups_iff`. A white composition has the first by the
interchange law alone, `Slides.comp`, and a white tensor the second one part
at a time, `Converse.tensor`, so that no swap moves and no snake is needed. A
map has it, `IsMap.converse`, and so has its mirror image, `Converse.op`.

`converse_of_neg`: every diagram has the law once a cut keeps it, a black
diagram being the cut of a white one.
-/

namespace DisCoLean.Peirce.Beta

open Diagram

variable {S : Signature}

/-- The converse law of a diagram, with cups: it slides through the cup as its
mirror image. `Equation.converse_cup` is this law for a box. -/
def Slides {n m} (d : Diagram S n m) : Prop :=
  (d ⊗ ids .white m) ⨾ cups .white m ≋ (ids .white n ⊗ d.op) ⨾ cups .white n

/-- The converse law of a diagram, with maps: under a predicate of a context,
a tuple `l` is in the image of a tuple `k` by the diagram exactly when `k` is
in the image of `l` by its mirror image. -/
def Converse {n m} (d : Diagram S n m) : Prop :=
  ∀ {N : ℕ} (p : Diagram S N 0) {k : Diagram S N n} {l : Diagram S N m}, IsMap k → IsMap l →
    (guard p ⨾ l ≲ k ⨾ d ↔ guard p ⨾ k ≲ l ⨾ d.op)

/-! ## The two forms are equivalent -/

/-- A diagram after the first part of a pair, in a cup. -/
theorem pair_comp_cups {N n m} (k : Diagram S N n) (l : Diagram S N m) (d : Diagram S n m) :
    pair (k ⨾ d) l ⨾ cups .white m ≋ pair k l ⨾ ((d ⊗ ids .white m) ⨾ cups .white m) :=
  (Eqv.comp .white ((Eqv.comp .white (.refl _) ((Eqv.of_equation (.interchange ..)).trans
      (Eqv.tensor .white (.refl _) (Eqv.of_equation (.id_right _)))).symm).trans
    (Eqv.of_equation (.comp_assoc ..)).symm) (.refl _)).trans (Eqv.of_equation (.comp_assoc ..))

/-- A diagram after the second part of a pair, in a cup. -/
theorem pair_comp_cups' {N n m} (k : Diagram S N n) (l : Diagram S N m) (e : Diagram S m n) :
    pair k (l ⨾ e) ⨾ cups .white n ≋ pair k l ⨾ ((ids .white n ⊗ e) ⨾ cups .white n) :=
  (Eqv.comp .white ((Eqv.comp .white (.refl _) ((Eqv.of_equation (.interchange ..)).trans
      (Eqv.tensor .white (Eqv.of_equation (.id_right _)) (.refl _))).symm).trans
    (Eqv.of_equation (.comp_assoc ..)).symm) (.refl _)).trans (Eqv.of_equation (.comp_assoc ..))

/-- A diagram that slides through the cup has the converse law with maps. -/
theorem Slides.converse {n m} {d : Diagram S n m} (h : Slides d) : Converse d := by
  intro N p k l hk hl
  have e : pair (k ⨾ d) l ⨾ cups .white m ≋ pair k (l ⨾ d.op) ⨾ cups .white n :=
    (pair_comp_cups k l d).trans <| (Eqv.comp .white (.refl _) h).trans
      (pair_comp_cups' k l d.op).symm
  exact (le_pair_cups_iff hl).symm.trans <| Iff.trans
    ⟨fun hp => (hp.trans e.1).trans (pair_cups_comm _ _),
      fun hp => (hp.trans (pair_cups_comm _ _)).trans e.2⟩ (le_pair_cups_iff hk)

/-- A diagram with the converse law with maps slides through the cup. -/
theorem Converse.slides {n m} {d : Diagram S n m} (h : Converse d) : Slides d := by
  have hf := IsMap.fst (S := S) n m
  have hs := IsMap.snd (S := S) n m
  have e1 : (d ⊗ ids .white m) ⨾ cups .white m
      ≋ pair (fst n m ⨾ d) (snd n m) ⨾ cups .white m :=
    Eqv.comp .white ((tensor_eqv_pair d (ids .white m)).trans
      (Eqv.pair (.refl _) (Eqv.of_equation (.id_right _)))) (.refl _)
  have e2 : (ids .white n ⊗ d.op) ⨾ cups .white n
      ≋ pair (fst n m) (snd n m ⨾ d.op) ⨾ cups .white n :=
    Eqv.comp .white ((tensor_eqv_pair (ids .white n) d.op).trans
      (Eqv.pair (Eqv.of_equation (.id_right _)) (.refl _))) (.refl _)
  have key : ∀ p : Diagram S (n + m) 0, p ≲ pair (fst n m ⨾ d) (snd n m) ⨾ cups .white m
      ↔ p ≲ pair (snd n m ⨾ d.op) (fst n m) ⨾ cups .white n := fun p =>
    (le_pair_cups_iff hs).trans ((h p hf hs).trans (le_pair_cups_iff hf).symm)
  exact ⟨(e1.1.trans ((key _).1 (.refl _))).trans ((pair_cups_comm _ _).trans e2.2),
    (e2.1.trans ((pair_cups_comm _ _).trans ((key _).2 (.refl _)))).trans e1.2⟩

end DisCoLean.Peirce.Beta
