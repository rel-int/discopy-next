import DisCoLean.Peirce.Beta.Signature

/-!
# Constants and their erasure

A constant is a relation symbol `k : 0 → 1`. `Signature.addConst S K` adds
one for each `k : K` to a signature, and `Diagram.erase f` is the erasure of
Definition G.5 of Bonchi, Di Giorgio, Haydon and Sobociński
(arXiv:2401.07055): the constants that `f : K → Option K'` sends to `none`
are read from one more wire into the diagram, its context, the last one, and
the others are renamed. `sem_erase` says so in a model: the erasure of `c`
holds of `x` and the value `a` of the context when `c` does of `x`, every
erased constant read as `a`.
-/

namespace DisCoLean.Peirce.Beta

/-- A signature with constants `k : 0 → 1` added, one for each `k : K`. -/
@[reducible] def Signature.addConst (S : Signature) (K : Type) : Signature where
  Rel := S.Rel ⊕ K
  dom := Sum.elim S.dom fun _ => 0
  cod := Sum.elim S.cod fun _ => 1

variable {S : Signature} {K K' : Type}

namespace Diagram

/-- The wiring of a function in a region: `select` on a white page and its
photographic negative on a black one. -/
def wiring : Region → {n m : ℕ} → (Fin m → Fin n) → Diagram S n m
  | .white, _, _, f => select f
  | .black, _, _, f => cut (select f)

@[simp] theorem cut_wiring (r : Region) {n m : ℕ} (f : Fin m → Fin n) :
    cut (wiring r f : Diagram S n m) = wiring r.negative f := by
  cases r <;> simp [wiring, Region.negative]

/-- The context, the last of `n + 1` wires, once more. -/
def again (n : ℕ) : Fin (n + 1 + 1) → Fin (n + 1) := Fin.snoc _root_.id (Fin.last n)

/-- The context, the last of `N + 1` wires, after each of the two sides of a
tensor. -/
def share {n n' N : ℕ} (hn : N = n + n') : Fin (n + 1 + (n' + 1)) → Fin (N + 1) :=
  Fin.append (Fin.snoc (Fin.castSucc ∘ Fin.cast hn.symm ∘ Fin.castAdd n') (Fin.last N))
    (Fin.snoc (Fin.castSucc ∘ Fin.cast hn.symm ∘ Fin.natAdd n) (Fin.last N))

theorem share_castAdd_last {n n' N : ℕ} (hn : N = n + n') :
    share hn (Fin.castAdd (n' + 1) (Fin.last n)) = Fin.last N := by
  simp only [share, Fin.append_left, Fin.snoc_last]

theorem share_castAdd_castSucc {n n' N : ℕ} (hn : N = n + n') (i : Fin n) :
    share hn (Fin.castAdd (n' + 1) i.castSucc)
      = Fin.castSucc (Fin.cast hn.symm (Fin.castAdd n' i)) := by
  simp only [share, Fin.append_left, Fin.snoc_castSucc, Function.comp_apply]

theorem share_natAdd_last {n n' N : ℕ} (hn : N = n + n') :
    share hn (Fin.natAdd (n + 1) (Fin.last n')) = Fin.last N := by
  simp only [share, Fin.append_right, Fin.snoc_last]

theorem share_natAdd_castSucc {n n' N : ℕ} (hn : N = n + n') (i : Fin n') :
    share hn (Fin.natAdd (n + 1) i.castSucc)
      = Fin.castSucc (Fin.cast hn.symm (Fin.natAdd n i)) := by
  simp only [share, Fin.append_right, Fin.snoc_castSucc, Function.comp_apply]

/-- Some values with one more, the context. -/
theorem exists_snoc {α : Type*} {k : ℕ} (z : Fin k → α) (a : α) :
    ∃ w : Fin (k + 1) → α, Fin.init w = z ∧ w (Fin.last k) = a :=
  ⟨Fin.snoc (α := fun _ => α) z a, Fin.init_snoc _ _, Fin.snoc_last _ _⟩

/-- The erasure of a constant: the context wire if `f` erases it, and
otherwise its new name, which discards the context. -/
def eraseBox (r : Region) : Option K' → Diagram (S.addConst K') 1 1
  | none => gen r .wire
  | some κ =>
    prod r (gen r (.box (Sum.inr κ) : Generator (S.addConst K'))) (gen r .discard) rfl rfl

/-- The erasure of the converse of a constant: the cup of its wire and the
context if `f` erases it. -/
def eraseCobox (r : Region) : Option K' → Diagram (S.addConst K') 2 0
  | none => seq r (gen r .merge) (gen r .discard)
  | some κ =>
    prod r (gen r (.cobox (Sum.inr κ) : Generator (S.addConst K'))) (gen r .discard) rfl rfl

/-- The erasure of a generator: a constant that `f` erases is the context
wire, every other generator discards it. -/
def eraseGen (f : K → Option K') (r : Region) :
    (g : Generator (S.addConst K)) → Diagram (S.addConst K') (g.dom + 1) g.cod
  | .box (Sum.inl R) =>
      prod r (gen r (.box (Sum.inl R) : Generator (S.addConst K'))) (gen r .discard) rfl rfl
  | .box (Sum.inr κ) => eraseBox r (f κ)
  | .cobox (Sum.inl R) =>
      prod r (gen r (.cobox (Sum.inl R) : Generator (S.addConst K'))) (gen r .discard) rfl rfl
  | .cobox (Sum.inr κ) => eraseCobox r (f κ)
  | .copy => prod r (gen r .copy) (gen r .discard) rfl rfl
  | .discard => prod r (gen r .discard) (gen r .discard) rfl rfl
  | .merge => prod r (gen r .merge) (gen r .discard) rfl rfl
  | .start => prod r (gen r .start) (gen r .discard) rfl rfl
  | .empty => prod r (gen r .empty) (gen r .discard) rfl rfl
  | .wire => prod r (gen r .wire) (gen r .discard) rfl rfl
  | .swap => prod r (gen r .swap) (gen r .discard) rfl rfl

/-- The erasure of the constants that `f` sends to `none`, Definition G.5:
they are read from one more wire into the diagram, the context, which a
composition and a tensor copy to both sides. -/
def erase (f : K → Option K') :
    {n m : ℕ} → Diagram (S.addConst K) n m → Diagram (S.addConst K') (n + 1) m
  | _, _, gen r g => eraseGen f r g
  | _, _, seq r c d =>
      seq r (wiring r (again _))
        (seq r (prod r (erase f c) (gen r .wire) rfl rfl) (erase f d))
  | _, _, prod r c d hn hm =>
      seq r (wiring r (share hn)) (prod r (erase f c) (erase f d) rfl hm)

theorem cut_eraseBox (r : Region) (o : Option K') :
    cut (eraseBox r o : Diagram (S.addConst K') 1 1) = eraseBox r.negative o := by
  cases o <;> rfl

theorem cut_eraseCobox (r : Region) (o : Option K') :
    cut (eraseCobox r o : Diagram (S.addConst K') 2 0) = eraseCobox r.negative o := by
  cases o <;> rfl

theorem cut_eraseGen (f : K → Option K') (r : Region) (g : Generator (S.addConst K)) :
    cut (eraseGen f r g) = eraseGen f r.negative g := by
  rcases g with (R | κ) | (R | κ) | _ | _ | _ | _ | _ | _ | _
  case box.inr => exact cut_eraseBox r (f κ)
  case cobox.inr => exact cut_eraseCobox r (f κ)
  all_goals rfl

/-- The erasure of a cut is the cut of the erasure. -/
theorem erase_cut (f : K → Option K') {n m : ℕ} (c : Diagram (S.addConst K) n m) :
    erase f (cut c) = cut (erase f c) := by
  induction c with
  | gen r g => simp [erase, cut_eraseGen]
  | seq r c d ihc ihd => simp [erase, ihc, ihd]
  | prod r c d hn hm ihc ihd => simp [erase, ihc, ihd]

end Diagram

/-- The model that reads the constants `f` erases as the value `a`, and every
other symbol as the model `N` does. -/
def Model.pull {X : Type*} (N : Model (S.addConst K') X) (f : K → Option K') (a : X) :
    Model (S.addConst K) X where
  rel
    | Sum.inl R, x, y => N.rel (Sum.inl R) x y
    | Sum.inr κ, x, y =>
      match f κ with
      | none => y (0 : Fin 1) = a
      | some κ' => N.rel (Sum.inr κ') x y

namespace Diagram

variable {X : Type*}

theorem sem_wiring {S : Signature} (M : Model S X) (r : Region) {n m : ℕ} (g : Fin m → Fin n)
    (x : Fin n → X) (y : Fin m → X) : sem M (wiring r g) x y ↔ r.read (y = x ∘ g) := by
  cases r
  · exact sem_select M g x y
  · simp [wiring]

/-- A generator beside a discarded wire, the context. -/
theorem sem_gen_discard {S : Signature} (M : Model S X) (r : Region) (g : Generator S)
    (x : Fin (g.dom + 1) → X) (y : Fin g.cod → X) :
    sem M (prod r (gen r g) (gen r .discard) rfl rfl) x y ↔ r.read (g.sem M (Fin.init x) y) := by
  cases r
  · exact and_iff_left trivial
  · exact or_iff_left (fun h => h trivial)

theorem init_comp_snoc {α : Sort*} {n k : ℕ} (x : Fin (k + 1) → α) (g : Fin n → Fin k)
    (i : Fin (k + 1)) : Fin.init (x ∘ Fin.snoc (α := fun _ => Fin (k + 1)) (Fin.castSucc ∘ g) i)
      = Fin.init x ∘ g := by
  funext j; simp [Fin.init]

variable (N : Model (S.addConst K') X) (f : K → Option K')

theorem sem_eraseGen (r : Region) (g : Generator (S.addConst K)) (x : Fin (g.dom + 1) → X)
    (y : Fin g.cod → X) :
    sem N (eraseGen f r g) x y
      ↔ r.read (g.sem (N.pull f (x (Fin.last _))) (Fin.init x) y) := by
  rcases g with (R | κ) | (R | κ) | _ | _ | _ | _ | _ | _ | _
  case box.inr =>
    simp only [eraseGen, Generator.sem, Model.pull]
    cases f κ with
    | none => exact Iff.rfl
    | some κ' => exact sem_gen_discard N r (.box (Sum.inr κ')) x y
  case cobox.inr =>
    simp only [eraseGen, Generator.sem, Model.pull]
    cases f κ with
    | none =>
      cases r
      · simp only [eraseCobox, sem, Region.read_white, Generator.sem, and_true]
        exact ⟨fun ⟨z, h₀, h₁⟩ => h₀.trans h₁.symm, fun h => ⟨fun _ => x 1, h, rfl⟩⟩
      · simp only [eraseCobox, sem, Region.read_black, Generator.sem, not_true, or_false]
        exact ⟨fun h h' => h (fun _ => x 1) ⟨h', rfl⟩, fun h z ⟨h₀, h₁⟩ => h (h₀.trans h₁.symm)⟩
    | some κ' => exact sem_gen_discard N r (.cobox (Sum.inr κ')) x y
  case box.inl => exact sem_gen_discard N r (.box (Sum.inl R)) x y
  case cobox.inl => exact sem_gen_discard N r (.cobox (Sum.inl R)) x y
  case copy => exact sem_gen_discard N r .copy x y
  case discard => exact sem_gen_discard N r .discard x y
  case merge => exact sem_gen_discard N r .merge x y
  case start => exact sem_gen_discard N r .start x y
  case empty => exact sem_gen_discard N r .empty x y
  case wire => exact sem_gen_discard N r .wire x y
  case swap => exact sem_gen_discard N r .swap x y

/-- The erasure of a diagram holds of some values and a context `a` when the
diagram does of the values, every constant that `f` erases read as `a`. -/
theorem sem_erase {n m : ℕ} (c : Diagram (S.addConst K) n m) (x : Fin (n + 1) → X)
    (y : Fin m → X) :
    sem N (erase f c) x y ↔ sem (N.pull f (x (Fin.last n))) c (Fin.init x) y := by
  induction c with
  | gen r g => exact sem_eraseGen N f r g x y
  | seq r c d ihc ihd =>
    have hx : (x ∘ again _) ∘ Fin.castAdd 1 = x := by
      funext i; simp [again]
    have hl : (x ∘ again _) (Fin.last _) = x (Fin.last _) := by simp [again]
    cases r
    · simp only [erase, sem, sem_wiring, Region.read_white, Generator.sem, exists_eq_left, ihc,
        ihd, hx]
      constructor
      · rintro ⟨z, ⟨hc, hz⟩, hd⟩
        rw [show z (Fin.last _) = x (Fin.last _) from hz.trans hl] at hd
        exact ⟨Fin.init z, hc, hd⟩
      · rintro ⟨z, hc, hd⟩
        obtain ⟨w, rfl, hw⟩ := exists_snoc z (x (Fin.last _))
        exact ⟨w, ⟨hc, hw.trans hl.symm⟩, by rw [hw]; exact hd⟩
    · simp only [erase, sem, sem_wiring, Region.read_black, Generator.sem, ihc, ihd]
      constructor
      · intro h v
        rcases h _ with h | h
        · exact (h rfl).elim
        · obtain ⟨w, rfl, hw⟩ := exists_snoc v (x (Fin.last _))
          have hv := h w
          rw [hx] at hv
          rcases hv with (hc | hne) | hd
          · exact Or.inl hc
          · exact (hne (hw.trans hl.symm)).elim
          · right; rw [hw] at hd; exact hd
      · intro h z
        by_cases hz : z = x ∘ again _
        · subst hz
          right; intro w
          rw [hx]
          by_cases hw : w (Fin.last _) = x (Fin.last _)
          · rcases h (Fin.init w) with hc | hd
            · exact Or.inl (Or.inl hc)
            · right; rw [hw]; exact hd
          · exact Or.inl (Or.inr fun h' => hw (h'.trans hl))
        · exact Or.inl hz
  | prod r c d hn hm ihc ihd =>
    subst hn hm
    have h₁ : ((x ∘ share rfl) ∘ Fin.castAdd _) (Fin.last _) = x (Fin.last _) :=
      congrArg x (share_castAdd_last rfl)
    have h₂ : Fin.init ((x ∘ share rfl) ∘ Fin.castAdd _) = Fin.init x ∘ Fin.castAdd _ :=
      funext fun i => congrArg x (share_castAdd_castSucc rfl i)
    have h₃ : ((x ∘ share rfl) ∘ Fin.natAdd _) (Fin.last _) = x (Fin.last _) :=
      congrArg x (share_natAdd_last rfl)
    have h₄ : Fin.init ((x ∘ share rfl) ∘ Fin.natAdd _) = Fin.init x ∘ Fin.natAdd _ :=
      funext fun i => congrArg x (share_natAdd_castSucc rfl i)
    cases r
    · simp only [erase, sem, sem_wiring, Region.read_white, exists_eq_left, ihc, ihd]
      rw [h₁, h₂, h₃, h₄]
    · simp only [erase, sem, sem_wiring, Region.read_black, ihc, ihd]
      constructor
      · intro h
        rcases h _ with h | h
        · exact (h rfl).elim
        · rw [h₁, h₂, h₃, h₄] at h; exact h
      · intro h z
        by_cases hz : z = x ∘ share rfl
        · subst hz; right; rw [h₁, h₂, h₃, h₄]; exact h
        · exact Or.inl hz

end Diagram

end DisCoLean.Peirce.Beta
