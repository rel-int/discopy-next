import DisCoLean.Peirce.Beta.Diagram

/-!
# The diagrams on `n` wires

The syntactic sugar of Table 1 of Bonchi, Di Giorgio, Haydon and Sobociński
(arXiv:2401.07055), by induction on the number of wires, in a region of
either colour: the identity `id`, `copy`, `discard`, their mirror images
`merge` and `start`, the `cup` and the `cap`, i.e. `beta.Spider(a, b, x ** n)`
for the spiders `discopy.peirce.beta` uses, and `swapOne`, which moves the
last of `n + 1` wires to the first place. A wire is added on the right, so
that the types are those of `n + 1` by definition.

`select f` is the wiring of a function `f : Fin m → Fin n`, with each of the
`n` wires copied as many times as `f` names it: `beta.Formula.wiring`.
-/

namespace DisCoLean.Peirce.Beta

variable {S : Signature}

namespace Diagram

variable {X : Type*} (M : Model S X)

/-- The identity on `n` wires: the difference relation in a black region,
`beta.black_id`. -/
def id (r : Region) : (n : ℕ) → Diagram S n n
  | 0 => gen r .empty
  | n + 1 => prod r (id r n) (gen r .wire) rfl rfl

/-- The last of `n + 1` wires moved to the first place: the symmetry of `n`
wires and one. -/
def swapOne (r : Region) : (n : ℕ) → Diagram S (n + 1) (n + 1)
  | 0 => gen r .wire
  | n + 1 => seq r (prod r (id r n) (gen r .swap) rfl rfl)
      (prod r (swapOne r n) (gen r .wire) rfl rfl)

/-- The copy of `n` wires: `frobenius.Diagram.spiders(1, 2, typ)`. -/
def copy (r : Region) : (n : ℕ) → Diagram S n (n + n)
  | 0 => gen r .empty
  | n + 1 => seq r (prod r (copy r n) (gen r .copy) rfl rfl)
      (prod r (prod r (id r n) (swapOne r n) rfl rfl) (gen r .wire) rfl
        (show n + 1 + (n + 1) = n + (n + 1) + 1 by omega))

/-- The discard of `n` wires. -/
def discard (r : Region) : (n : ℕ) → Diagram S n 0
  | 0 => gen r .empty
  | n + 1 => prod r (discard r n) (gen r .discard) rfl rfl

/-- The merge of `n` wires, the mirror image of their copy. -/
def merge (r : Region) (n : ℕ) : Diagram S (n + n) n := dagger (copy r n)

/-- The start of `n` wires, lines of identity out of nothing: the mirror
image of their discard. -/
def start (r : Region) (n : ℕ) : Diagram S 0 n := dagger (discard r n)

/-- The cup of `n` wires. -/
def cup (r : Region) (n : ℕ) : Diagram S (n + n) 0 := seq r (merge r n) (discard r n)

/-- The cap of `n` wires. -/
def cap (r : Region) (n : ℕ) : Diagram S 0 (n + n) := seq r (start r n) (copy r n)

@[simp] theorem cut_id (r : Region) (n : ℕ) : cut (id r n : Diagram S n n) = id r.negative n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [id, ih]

@[simp] theorem cut_swapOne (r : Region) (n : ℕ) :
    cut (swapOne r n : Diagram S _ _) = swapOne r.negative n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [swapOne, ih]

@[simp] theorem cut_copy (r : Region) (n : ℕ) :
    cut (copy r n : Diagram S _ _) = copy r.negative n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copy, ih]

@[simp] theorem cut_discard (r : Region) (n : ℕ) :
    cut (discard r n : Diagram S _ _) = discard r.negative n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [discard, ih]

@[simp] theorem cut_merge (r : Region) (n : ℕ) :
    cut (merge r n : Diagram S _ _) = merge r.negative n := by
  simp [merge, ← dagger_cut]

@[simp] theorem cut_start (r : Region) (n : ℕ) :
    cut (start r n : Diagram S _ _) = start r.negative n := by
  simp [start, ← dagger_cut]

@[simp] theorem cut_cup (r : Region) (n : ℕ) :
    cut (cup r n : Diagram S _ _) = cup r.negative n := by simp [cup]

@[simp] theorem cut_cap (r : Region) (n : ℕ) :
    cut (cap r n : Diagram S _ _) = cap r.negative n := by simp [cap]

@[simp] theorem dagger_id (r : Region) (n : ℕ) : dagger (id r n : Diagram S n n) = id r n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [id, ih]; rfl

@[simp] theorem dagger_copy (r : Region) (n : ℕ) :
    dagger (copy r n : Diagram S _ _) = merge r n := rfl
@[simp] theorem dagger_merge (r : Region) (n : ℕ) :
    dagger (merge r n : Diagram S _ _) = copy r n := dagger_dagger _
@[simp] theorem dagger_discard (r : Region) (n : ℕ) :
    dagger (discard r n : Diagram S _ _) = start r n := rfl
@[simp] theorem dagger_start (r : Region) (n : ℕ) :
    dagger (start r n : Diagram S _ _) = discard r n := dagger_dagger _
@[simp] theorem dagger_cup (r : Region) (n : ℕ) :
    dagger (cup r n : Diagram S _ _) = cap r n := by simp [cup, cap]
@[simp] theorem dagger_cap (r : Region) (n : ℕ) :
    dagger (cap r n : Diagram S _ _) = cup r n := by simp [cup, cap]

/-! ## Their relations -/

@[simp] theorem castAdd_one {n : ℕ} (i : Fin n) : Fin.castAdd 1 i = i.castSucc := rfl

@[simp] theorem natAdd_zero_eq_last (m : ℕ) : Fin.natAdd m (0 : Fin 1) = Fin.last m := rfl

theorem fun_zero {α : Sort*} (y y' : Fin 0 → α) : y = y' := funext fun i => i.elim0

@[simp] theorem sem_id (n : ℕ) (x y : Fin n → X) :
    sem M (id .white n : Diagram S n n) x y ↔ y = x := by
  induction n with
  | zero => simp [id, Generator.sem, fun_zero y x]
  | succ n ih =>
    simp only [id, sem, ih, Region.read_white, Generator.sem]
    constructor
    · rintro ⟨h, hl⟩
      funext i
      refine Fin.lastCases hl (fun j => ?_) i
      exact congrFun h j
    · rintro rfl
      exact ⟨rfl, rfl⟩

/-- The black identity is the difference relation. -/
theorem sem_id_black (n : ℕ) (x y : Fin n → X) :
    sem M (id .black n : Diagram S n n) x y ↔ y ≠ x := by
  rw [show (id .black n : Diagram S n n) = cut (id .white n) by simp [Region.negative], sem_cut,
    sem_id]

@[simp] theorem sem_discard (n : ℕ) (x y) : sem M (discard .white n : Diagram S _ _) x y := by
  induction n with
  | zero => simp [discard, Generator.sem]
  | succ n ih => simp [discard, sem, ih, Generator.sem]

@[simp] theorem sem_start (n : ℕ) (x y) : sem M (start .white n : Diagram S _ _) x y := by
  rw [start, sem_dagger]; exact sem_discard M n y x

theorem natAdd_two_zero (n : ℕ) : Fin.natAdd n (0 : Fin 2) = (Fin.last n).castSucc := rfl
theorem natAdd_two_one (n : ℕ) : Fin.natAdd n (1 : Fin 2) = Fin.last (n + 1) := rfl
theorem castAdd_two {n : ℕ} (i : Fin n) : Fin.castAdd 2 i = i.castSucc.castSucc := rfl

/-- The symmetry of `n` wires and one puts the last value first. -/
theorem sem_swapOne (n : ℕ) (x y : Fin (n + 1) → X) :
    sem M (swapOne .white n : Diagram S _ _) x y ↔ y = Fin.cons (x (Fin.last n)) (Fin.init x) := by
  induction n with
  | zero =>
    simp only [swapOne, sem_gen, Region.read_white, Generator.sem]
    constructor
    · intro h; funext i; rw [Fin.fin_one_eq_zero i]; exact h
    · intro h; rw [h]; rfl
  | succ n ih =>
    simp only [swapOne, sem, ih, sem_id, Region.read_white, Generator.sem, Function.comp_apply,
      natAdd_two_zero, natAdd_two_one, natAdd_zero_eq_last, castAdd_one]
    constructor
    · rintro ⟨z, ⟨hid, h0, h1⟩, hy, hl⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · have := congrFun hy 0
        simpa [h0] using this
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · simpa [h1, Fin.init] using hl
        · have h₁ := congrFun hy j'.succ
          have h₂ := congrFun hid j'
          simp only [Function.comp_apply, castAdd_one, Fin.cons_succ, Fin.init, castAdd_two]
            at h₁ h₂
          simpa [Fin.init, h₂] using h₁
    · rintro rfl
      refine ⟨Fin.snoc (Fin.snoc (x ∘ Fin.castAdd 2) (x (Fin.last (n + 1))))
        (x (Fin.last n).castSucc), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · funext j; simp [castAdd_two]
      · simp
      · simp
      · funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp [Fin.init, castAdd_two]
      · simp [Fin.init]

/-- Two indices of the same value are equal. -/
macro "fin_eq" : tactic =>
  `(tactic| (apply Fin.ext; first | (simp; done) | (simp; omega) | omega))

theorem append_of_lt {α : Sort*} {a b : ℕ} (u : Fin a → α) (v : Fin b → α) (i : Fin (a + b))
    (h : i.val < a) : Fin.append u v i = u ⟨i, h⟩ := by
  exact (congrArg (Fin.append u v) (show i = Fin.castAdd b ⟨i, h⟩ from rfl)).trans
    (Fin.append_left u v ⟨i, h⟩)

theorem append_of_ge {α : Sort*} {a b : ℕ} (u : Fin a → α) (v : Fin b → α) (i : Fin (a + b))
    (h : a ≤ i.val) : Fin.append u v i = v ⟨i - a, by omega⟩ := by
  exact (congrArg (Fin.append u v)
    (show i = Fin.natAdd a ⟨i - a, by omega⟩ from Fin.ext (by simp; omega))).trans
    (Fin.append_right u v ⟨i - a, by omega⟩)

theorem sem_copy (n : ℕ) (x : Fin n → X) (y) :
    sem M (copy .white n : Diagram S _ _) x y ↔ y = Fin.append x x := by
  induction n with
  | zero => simp [copy, Generator.sem, fun_zero y (Fin.append x x)]
  | succ n ih =>
    simp only [copy, sem, sem_prod_white, ih, sem_id, sem_swapOne, Region.read_white, Generator.sem,
      Function.comp_apply, natAdd_two_zero, natAdd_two_one, natAdd_zero_eq_last, castAdd_one]
    constructor
    · rintro ⟨z, ⟨hc, h0, h1⟩, ⟨hid, hsw⟩, hl⟩
      have hc' := fun i => congrFun hc i
      have hid' := fun i => congrFun hid i
      have hsw' := fun i => congrFun hsw i
      simp only [Function.comp_apply] at hc' hid' hsw'
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · have := hsw' 0
          rw [Fin.cons_zero] at this
          exact (congrArg y (by fin_eq)).trans (this.trans ((congrArg z (by fin_eq)).trans h0))
        · have h₂ := hc' (Fin.castAdd n j')
          rw [Fin.append_left] at h₂
          exact (congrArg y (by fin_eq)).trans ((hid' j').trans
            ((congrArg z (by fin_eq)).trans h₂))
      · rw [Fin.append_right]
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · exact (congrArg y (by fin_eq)).trans (hl.trans ((congrArg z (by fin_eq)).trans h1))
        · have h₁ := hsw' j'.succ
          rw [Fin.cons_succ] at h₁
          have h₂ := hc' (Fin.natAdd n j')
          rw [Fin.append_right] at h₂
          exact (congrArg y (by fin_eq)).trans (h₁.trans ((congrArg z (by fin_eq)).trans h₂))
    · rintro rfl
      refine ⟨Fin.append (Fin.append (x ∘ Fin.castSucc) (x ∘ Fin.castSucc))
        (fun _ : Fin 2 => x (Fin.last n)), ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · funext i; exact Fin.append_left _ _ i
      · rw [append_of_ge _ _ _ (by simp)]
      · rw [append_of_ge _ _ _ (by simp)]
      · funext i
        simp only [Function.comp_apply]
        rw [append_of_lt _ _ _ (by simp; omega), append_of_lt _ _ _ (by simp; omega),
          append_of_lt _ _ _ (by simp)]
        exact congrArg x (by fin_eq)
      · funext i
        simp only [Function.comp_apply]
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [Fin.cons_zero, append_of_lt _ _ _ (by simp), append_of_ge _ _ _ (by simp)]
          exact congrArg x (by fin_eq)
        · rw [Fin.cons_succ]
          simp only [Fin.init, Function.comp_apply]
          rw [append_of_ge _ _ _ (by simp), append_of_lt _ _ _ (by simp),
            append_of_ge _ _ _ (by simp)]
          exact congrArg x (by fin_eq)
      · rw [append_of_ge _ _ _ (by simp), append_of_ge _ _ _ (by simp)]
        exact congrArg x (by fin_eq)

theorem sem_merge (n : ℕ) (x : Fin (n + n) → X) (y) :
    sem M (merge .white n : Diagram S _ _) x y ↔ x = Fin.append y y := by
  rw [merge, sem_dagger, sem_copy]

theorem append_comp_castAdd {α : Sort*} {n m : ℕ} (x : Fin n → α) (y : Fin m → α) :
    Fin.append x y ∘ Fin.castAdd m = x := funext fun i => Fin.append_left x y i

theorem append_comp_natAdd {α : Sort*} {n m : ℕ} (x : Fin n → α) (y : Fin m → α) :
    Fin.append x y ∘ Fin.natAdd n = y := funext fun i => Fin.append_right x y i

theorem append_inj {α : Sort*} {n m : ℕ} {a c : Fin n → α} {b d : Fin m → α} :
    Fin.append a b = Fin.append c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by rw [← append_comp_castAdd a b, h, append_comp_castAdd],
      by rw [← append_comp_natAdd a b, h, append_comp_natAdd]⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem eq_append_iff {α : Sort*} {n m : ℕ} (z : Fin (n + m) → α) (a : Fin n → α)
    (b : Fin m → α) : z = Fin.append a b ↔ z ∘ Fin.castAdd m = a ∧ z ∘ Fin.natAdd n = b := by
  constructor
  · rintro rfl; exact ⟨append_comp_castAdd a b, append_comp_natAdd a b⟩
  · rintro ⟨rfl, rfl⟩
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem sem_cup (n : ℕ) (x : Fin (n + n) → X) (y) :
    sem M (cup .white n : Diagram S _ _) x y ↔ x ∘ Fin.castAdd n = x ∘ Fin.natAdd n := by
  simp only [cup, sem, sem_merge, sem_discard, and_true]
  constructor
  · rintro ⟨z, rfl⟩; rw [append_comp_castAdd, append_comp_natAdd]
  · intro h; exact ⟨x ∘ Fin.castAdd n, (eq_append_iff _ _ _).2 ⟨rfl, h.symm⟩⟩

theorem sem_cap (n : ℕ) (x : Fin 0 → X) (y : Fin (n + n) → X) :
    sem M (cap .white n : Diagram S _ _) x y ↔ y ∘ Fin.castAdd n = y ∘ Fin.natAdd n := by
  rw [← dagger_cup, sem_dagger, sem_cup]

theorem comp_append {α β : Sort*} {n m : ℕ} (f : β → α) (u : Fin n → β) (v : Fin m → β) :
    f ∘ Fin.append u v = Fin.append (f ∘ u) (f ∘ v) := by
  funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem cut_white_eq {n m : ℕ} {c : Region → Diagram S n m}
    (h : ∀ r, cut (c r) = c r.negative) : c .black = cut (c .white) := (h .white).symm

theorem sem_copy_black (n : ℕ) (x : Fin n → X) (y) :
    sem M (copy .black n : Diagram S _ _) x y ↔ y ≠ Fin.append x x := by
  rw [cut_white_eq (c := fun r => copy r n) (fun r => cut_copy r n), sem_cut, sem_copy]

theorem sem_merge_black (n : ℕ) (x : Fin (n + n) → X) (y) :
    sem M (merge .black n : Diagram S _ _) x y ↔ x ≠ Fin.append y y := by
  rw [cut_white_eq (c := fun r => merge r n) (fun r => cut_merge r n), sem_cut, sem_merge]

@[simp] theorem sem_discard_black (n : ℕ) (x y) :
    ¬ sem M (discard .black n : Diagram S _ _) x y := by
  rw [cut_white_eq (c := fun r => discard r n) (fun r => cut_discard r n), sem_cut]
  exact not_not_intro (sem_discard M n x y)

@[simp] theorem sem_start_black (n : ℕ) (x y) :
    ¬ sem M (start .black n : Diagram S _ _) x y := by
  rw [cut_white_eq (c := fun r => start r n) (fun r => cut_start r n), sem_cut]
  exact not_not_intro (sem_start M n x y)

/-! ## The wiring of a function -/

/-- The wire `i` of `n`, every other one discarded. -/
def proj : {n : ℕ} → Fin n → Diagram S n 1
  | n + 1, i =>
      if h : i = Fin.last n then tensor (discard .white n) (gen .white .wire)
      else tensor (proj (i.castPred h)) (discard .white 1)

@[simp] theorem sem_proj {n : ℕ} (i : Fin n) (x : Fin n → X) (y : Fin 1 → X) :
    sem M (proj i : Diagram S _ _) x y ↔ y 0 = x i := by
  induction n generalizing y with
  | zero => exact i.elim0
  | succ n ih =>
    unfold proj
    split_ifs with h
    · subst h
      simp only [sem_tensor, sem_discard, true_and, sem_gen, Region.read_white, Generator.sem]
      rfl
    · simp only [sem_tensor, sem_discard, and_true]
      rw [ih]
      simp

/-- The wires `f 0, …, f (m - 1)` of `n`, each copied as many times as it is
named and discarded if it is not: `beta.Formula.wiring`, built here one
output at a time. -/
def select {n : ℕ} : {m : ℕ} → (Fin m → Fin n) → Diagram S n m
  | 0, _ => discard .white n
  | _ + 1, f => comp (copy .white n) (tensor (select (f ∘ Fin.castSucc)) (proj (f (Fin.last _))))

@[simp] theorem sem_select {n m : ℕ} (f : Fin m → Fin n) (x : Fin n → X) (y : Fin m → X) :
    sem M (select f : Diagram S _ _) x y ↔ y = x ∘ f := by
  induction m with
  | zero => simp only [select, sem_discard, true_iff]; funext i; exact i.elim0
  | succ m ih =>
    simp only [select, sem_comp, sem_copy, sem_tensor, ih, sem_proj, exists_eq_left,
      Function.comp_def, Fin.append_left, Fin.append_right]
    constructor
    · rintro ⟨h₁, h₂⟩
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using h₂
      · simpa using congrFun h₁ j
    · rintro rfl
      exact ⟨rfl, by simp⟩

end Diagram

end DisCoLean.Peirce.Beta
