import DisCoLean.Peirce.Beta.Formula
import DisCoLean.Peirce.Beta.Wiring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Fin.VecNotation

/-!
# Diagrams to formulae and back

`toFormula` reads a diagram `n → m` as a formula on `n + m` variables, its
wires in then out, as `alpha.Diagram.to_formula` does: a box is an atom, a
generator in a black region a negation, a composition the existential of the
wires in the middle, a relative sum the universal of a disjunction, a tensor
a conjunction and a black tensor a disjunction, the copy, the merge, the wire
and the swap the equations of their wires. The Python merges the wires a
spider joins into one variable with `beta.Graph`, where the model states their
equality: the two formulae are equivalent, not equal.

`toDiagram` compiles a formula on `n` variables to a diagram `n → 0`, as
`beta.Formula.relation` does: a conjunction copies the context into both
sides, a negation is a cut, a disjunction `~(~p & ~q)` and an implication
Peirce's scroll `~(p & ~q)`, an existential a line of identity out of nothing
and a universal `~Exists(~…)`, an atom a box with its outputs bent back by
cups and an equation a cup. A cut swaps the two colours, so a double cut is
no cut. `ofFormula` bends the last `m` wires to outputs, as
`beta.Formula.to_diagram(cod=…)` does with caps.

Both preserve the semantics, so each round trip is the identity up to it.
-/

namespace DisCoLean.Peirce.Beta

variable {S : Signature} {α : Sort*}

namespace Diagram

variable {X : Type*} (M : Model S X)

/-- The formula of a white generator, on the variables of its wires in then
out. -/
def _root_.DisCoLean.Peirce.Beta.Generator.toFormula :
    (g : Generator S) → Formula S (g.dom + g.cod)
  | .box R => .rel R _root_.id
  | .cobox R => .rel R (Fin.append (Fin.natAdd _) (Fin.castAdd _))
  | .copy => .and (.eq (1 : Fin 3) 0) (.eq (2 : Fin 3) 0)
  | .discard => .top
  | .merge => .and (.eq (0 : Fin 3) 2) (.eq (1 : Fin 3) 2)
  | .start => .top
  | .empty => .top
  | .wire => .eq (1 : Fin 2) 0
  | .swap => .and (.eq (2 : Fin 4) 1) (.eq (3 : Fin 4) 0)

theorem _root_.DisCoLean.Peirce.Beta.Generator.realize_toFormula (g : Generator S)
    (x : Fin g.dom → X) (y : Fin g.cod → X) :
    g.toFormula.realize M (Fin.append x y) ↔ g.sem M x y := by
  cases g with
  | box R => simp [Generator.toFormula, Generator.sem, append_comp_castAdd, append_comp_natAdd]
  | cobox R =>
    simp only [Generator.toFormula, Generator.sem, Formula.realize_rel, append_comp_castAdd,
      append_comp_natAdd]
  | _ => exact Iff.rfl

/-- The formula of a diagram, on the variables of its wires in then out:
`alpha.Diagram.to_formula`, up to equivalence. -/
def toFormula : {n m : ℕ} → Diagram S n m → Formula S (n + m)
  | _, _, gen .white g => g.toFormula
  | _, _, gen .black g => .not g.toFormula
  | _, _, seq .white (n := n) (k := k) (m := m) c d => .exs k (.and
      (.rename (Fin.append (Fin.castAdd k ∘ Fin.castAdd m) (Fin.natAdd (n + m))) (toFormula c))
      (.rename (Fin.append (Fin.natAdd (n + m)) (Fin.castAdd k ∘ Fin.natAdd n)) (toFormula d)))
  | _, _, seq .black (n := n) (k := k) (m := m) c d => .not (.exs k (.not (.or
      (.rename (Fin.append (Fin.castAdd k ∘ Fin.castAdd m) (Fin.natAdd (n + m))) (toFormula c))
      (.rename (Fin.append (Fin.natAdd (n + m)) (Fin.castAdd k ∘ Fin.natAdd n)) (toFormula d)))))
  | _, _, prod .white (n := n) (m := m) (n' := n') (m' := m') c d rfl rfl => .and
      (.rename (Fin.append (Fin.castAdd (m + m') ∘ Fin.castAdd n')
        (Fin.natAdd (n + n') ∘ Fin.castAdd m')) (toFormula c))
      (.rename (Fin.append (Fin.castAdd (m + m') ∘ Fin.natAdd n)
        (Fin.natAdd (n + n') ∘ Fin.natAdd m)) (toFormula d))
  | _, _, prod .black (n := n) (m := m) (n' := n') (m' := m') c d rfl rfl => .or
      (.rename (Fin.append (Fin.castAdd (m + m') ∘ Fin.castAdd n')
        (Fin.natAdd (n + n') ∘ Fin.castAdd m')) (toFormula c))
      (.rename (Fin.append (Fin.castAdd (m + m') ∘ Fin.natAdd n)
        (Fin.natAdd (n + n') ∘ Fin.natAdd m)) (toFormula d))

theorem realize_toFormula {n m : ℕ} (d : Diagram S n m) (x : Fin n → X) (y : Fin m → X) :
    (toFormula d).realize M (Fin.append x y) ↔ sem M d x y := by
  induction d with
  | gen r g =>
    cases r
    · exact g.realize_toFormula M x y
    · exact not_congr (g.realize_toFormula M x y)
  | seq r c d ihc ihd =>
    cases r
    · simp only [toFormula, Formula.realize_exs, Formula.realize_and, Formula.realize_rename,
        comp_append, ← Function.comp_assoc, append_comp_castAdd, append_comp_natAdd, ihc, ihd,
        sem_comp]
    · simp only [toFormula, Formula.realize_exs, Formula.realize_or, Formula.realize_not,
        Formula.realize_rename, comp_append, ← Function.comp_assoc, append_comp_castAdd,
        append_comp_natAdd, ihc, ihd, sem_rs, not_exists, not_not]
  | prod r c d hn hm ihc ihd =>
    subst hn hm
    cases r
    · simp only [toFormula, Formula.realize_and, Formula.realize_rename, comp_append,
        ← Function.comp_assoc, append_comp_castAdd, append_comp_natAdd, ihc, ihd, sem_tensor]
    · simp only [toFormula, Formula.realize_or, Formula.realize_rename, comp_append,
        ← Function.comp_assoc, append_comp_castAdd, append_comp_natAdd, ihc, ihd, sem_par]

/-- Peirce's scroll `~(c & ~d)`, the implication: `beta.Formula.relation`. -/
def scroll {n : ℕ} (c d : Diagram S n 0) : Diagram S n 0 :=
  cut (comp (copy .white n) (tensor c (cut d)))

/-- A line of identity out of nothing beside the context, then `c`: the
existential `beta.Formula.quantified`. -/
def bind {n : ℕ} (c : Diagram S (n + 1) 0) : Diagram S n 0 :=
  comp (tensor (id .white n) (gen .white .start)) c

theorem sem_and {n : ℕ} (c d : Diagram S n 0) (x : Fin n → X) (y : Fin 0 → X) :
    sem M (comp (copy .white n) (tensor c d)) x y ↔ sem M c x (fun i => i.elim0)
      ∧ sem M d x (fun i => i.elim0) := by
  simp only [sem_comp, sem_copy, sem_tensor, exists_eq_left, append_comp_castAdd,
    append_comp_natAdd]
  rw [fun_zero (y ∘ _) (fun i => i.elim0), fun_zero (y ∘ _) (fun i => i.elim0)]

theorem sem_scroll {n : ℕ} (c d : Diagram S n 0) (x : Fin n → X) (y : Fin 0 → X) :
    sem M (scroll c d) x y ↔ (sem M c x (fun i => i.elim0) → sem M d x (fun i => i.elim0)) := by
  rw [scroll, sem_cut, sem_and, sem_cut]; tauto

theorem sem_bind {n : ℕ} (c : Diagram S (n + 1) 0) (x : Fin n → X) (y : Fin 0 → X) :
    sem M (bind c) x y ↔ ∃ a, sem M c (Fin.snoc x a) y := by
  simp only [bind, sem_comp, sem_tensor, sem_id, sem_gen, Region.read_white, Generator.sem,
    and_true]
  constructor
  · rintro ⟨z, h, hc⟩
    refine ⟨z (Fin.last n), ?_⟩
    convert hc
    funext i
    refine Fin.lastCases (by simp) (fun j => ?_) i
    simpa using (congrFun h j).symm
  · rintro ⟨a, h⟩
    exact ⟨_, funext fun i => by simp, h⟩

/-- The diagram of a formula, from the wires of its variables to nothing:
`beta.Formula.relation`. -/
def toDiagram : {n : ℕ} → Formula S n → Diagram S n 0
  | n, .top => discard .white n
  | n, .bottom => comp (discard .white n) (cut (id .white 0))
  | _, .rel R v => comp (select v) (comp (tensor (box R) (id .white _)) (cup .white _))
  | _, .eq i j => comp (select ![i, j]) (cup .white 1)
  | _, .not φ => cut (toDiagram φ)
  | n, .and φ ψ => comp (copy .white n) (tensor (toDiagram φ) (toDiagram ψ))
  | n, .or φ ψ => cut (comp (copy .white n) (tensor (cut (toDiagram φ)) (cut (toDiagram ψ))))
  | _, .implies φ ψ => scroll (toDiagram φ) (toDiagram ψ)
  | n, .iff φ ψ => comp (copy .white n)
      (tensor (scroll (toDiagram φ) (toDiagram ψ)) (scroll (toDiagram ψ) (toDiagram φ)))
  | _, .ex φ => bind (toDiagram φ)
  | _, .all φ => cut (bind (cut (toDiagram φ)))

theorem sem_toDiagram {n : ℕ} (φ : Formula S n) (x : Fin n → X) (y : Fin 0 → X) :
    sem M (toDiagram φ) x y ↔ φ.realize M x := by
  induction φ generalizing y with
  | top => simp [toDiagram]
  | bottom =>
    simp only [toDiagram, sem_comp, sem_discard, sem_cut, sem_id, true_and,
      Formula.realize_bottom, iff_false, not_exists, not_not]
    exact fun _ => fun_zero _ _
  | rel R v =>
    simp only [toDiagram, sem_comp, sem_select, sem_tensor, sem_box, sem_id, sem_cup,
      exists_eq_left, Formula.realize_rel]
    constructor
    · rintro ⟨w, ⟨hR, hid⟩, hcup⟩
      rwa [hcup, hid] at hR
    · intro h
      refine ⟨Fin.append (x ∘ v ∘ Fin.natAdd _) (x ∘ v ∘ Fin.natAdd _),
        ⟨?_, by rw [append_comp_natAdd]; rfl⟩, by rw [append_comp_castAdd, append_comp_natAdd]⟩
      rw [append_comp_castAdd]; exact h
  | eq i j =>
    simp only [toDiagram, sem_comp, sem_select, sem_cup, exists_eq_left, Formula.realize_eq]
    constructor
    · intro h; simpa using congrFun h 0
    · intro h; funext k; rw [Fin.fin_one_eq_zero k]; simpa using h
  | not φ ih => simp [toDiagram, ih]
  | and φ ψ ihφ ihψ => rw [toDiagram, sem_and, ihφ, ihψ]; rfl
  | or φ ψ ihφ ihψ =>
    rw [toDiagram, sem_cut, sem_and, sem_cut, sem_cut, ihφ, ihψ]
    simp only [Formula.realize_or]; tauto
  | implies φ ψ ihφ ihψ => rw [toDiagram, sem_scroll, ihφ, ihψ]; rfl
  | iff φ ψ ihφ ihψ =>
    rw [toDiagram, sem_and, sem_scroll, sem_scroll, ihφ, ihψ, Formula.realize_iff]; tauto
  | ex φ ih => rw [toDiagram, sem_bind]; simp [ih]
  | all φ ih => rw [toDiagram, sem_cut, sem_bind]; simp [ih]

/-- The diagram of a formula on `n + m` variables with the last `m` wires
bent to outputs: `beta.Formula.to_diagram(dom, cod)`, the context beside
caps, then the relation beside the identity. -/
def ofFormula {n m : ℕ} (φ : Formula S (n + m)) : Diagram S n m :=
  comp ((tensor (id .white n) (cap .white m)).cast rfl (Nat.add_assoc n m m).symm)
    ((tensor (toDiagram φ) (id .white m)).cast rfl (Nat.zero_add m))

theorem sem_ofFormula {n m : ℕ} (φ : Formula S (n + m)) (x : Fin n → X) (y : Fin m → X) :
    sem M (ofFormula φ) x y ↔ φ.realize M (Fin.append x y) := by
  simp only [ofFormula, sem_comp, sem_cast, sem_tensor, sem_id, sem_cap, sem_toDiagram]
  constructor
  · rintro ⟨z, ⟨hx, hcap⟩, hφ, hy⟩
    have ez : z ∘ Fin.castAdd m = Fin.append x y := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · have := congrFun hx i
        simp only [Function.comp_apply] at this ⊢
        rw [Fin.append_left]
        convert this using 2 <;> ext <;> simp
      · have h₁ := congrFun hcap i
        have h₂ := congrFun hy i
        simp only [Function.comp_apply] at h₁ h₂ ⊢
        rw [Fin.append_right]
        calc z (Fin.castAdd m (Fin.natAdd n i))
            = z (Fin.cast (Nat.add_assoc n m m).symm (Fin.natAdd n (Fin.castAdd m i))) := by
              congr 1
          _ = z (Fin.cast (Nat.add_assoc n m m).symm (Fin.natAdd n (Fin.natAdd m i))) := h₁
          _ = z (Fin.cast rfl (Fin.natAdd (n + m) i)) := by congr 1; ext; simp; omega
          _ = y i := by rw [← h₂]; congr 1; ext; simp
    rw [← ez]; exact hφ
  · intro h
    refine ⟨Fin.append (Fin.append x y) y, ⟨funext fun i => ?_, funext fun i => ?_⟩, ?_,
      funext fun i => ?_⟩
    · simp only [Function.comp_apply]
      rw [show Fin.cast (Nat.add_assoc n m m).symm (Fin.castAdd (m + m) i)
        = Fin.castAdd m (Fin.castAdd m i) from by ext; simp]
      simp
    · simp only [Function.comp_apply]
      rw [show Fin.cast (Nat.add_assoc n m m).symm (Fin.natAdd n (Fin.castAdd m i))
          = Fin.castAdd m (Fin.natAdd n i) from by ext; simp,
        show Fin.cast (Nat.add_assoc n m m).symm (Fin.natAdd n (Fin.natAdd m i))
          = Fin.natAdd (n + m) i from by ext; simp; omega]
      simp
    · simpa [append_comp_castAdd] using h
    · simp

/-- The round trip from a diagram: the diagram of its formula is equal to
it in every model. -/
theorem sem_ofFormula_toFormula {n m : ℕ} (d : Diagram S n m) (x : Fin n → X)
    (y : Fin m → X) : sem M (ofFormula (toFormula d)) x y ↔ sem M d x y := by
  rw [sem_ofFormula, realize_toFormula]

/-- The round trip from a formula: the formula of its diagram is equivalent
to it in every model. -/
theorem realize_toFormula_toDiagram {n : ℕ} (φ : Formula S n) (x : Fin n → X) :
    (toFormula (toDiagram φ)).realize M (Fin.append x (fun i => i.elim0)) ↔ φ.realize M x := by
  rw [realize_toFormula, sem_toDiagram]

end Diagram

end DisCoLean.Peirce.Beta
