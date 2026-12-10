import DisCoLean.Peirce.Beta.Calculus

/-!
# The completeness of the calculus of neo-Peircean relations

Theorem 3.2 of Bonchi, Di Giorgio, Haydon and Sobociński (arXiv:2401.07055),
by Henkin's construction, §8 and Appendix G of the paper: the elements of the
model are the constants of a theory, the diagrams `0 → 1`, and a diagram
`c : n → m` holds of two vectors of constants `x` and `y` when the theory
derives the closed diagram `vec x ⨾ c ⨾ (vec y)†`.

`vec t` is the vector of the constants `t 0, …, t (n - 1)`, their tensor: the
paper decomposes a map `0 → n` into such a vector (Proposition G.1), here a
vector is what the model is built from. The last constant is on the right, as
the last wire of `id` is. `close x c y` is the closed diagram, the sentence
`c(x, y)` of first-order logic.
-/

namespace DisCoLean.Peirce.Beta

variable {S : Signature}

namespace Diagram

variable {I : Theory S} {n m : ℕ}

/-- The vector of the constants `t 0, …, t (n - 1)`, their tensor. -/
def vec : {n : ℕ} → (Fin n → Diagram S 0 1) → Diagram S 0 n
  | 0, _ => empty .white
  | _ + 1, t => prod .white (vec (t ∘ Fin.castSucc)) (t (Fin.last _)) rfl rfl

/-- A vector of constants holds of the values each of its constants holds
of. -/
theorem sem_vec {X : Type*} (M : Model S X) (t : Fin n → Diagram S 0 1) (x : Fin 0 → X)
    (y : Fin n → X) : sem M (vec t) x y ↔ ∀ i, sem M (t i) x fun _ => y i := by
  induction n with
  | zero => simp [vec, Generator.sem]
  | succ n ih =>
    show sem M (vec (t ∘ Fin.castSucc)) (x ∘ Fin.castAdd 0) (y ∘ Fin.castAdd 1)
      ∧ sem M (t (Fin.last n)) (x ∘ Fin.natAdd 0) (y ∘ Fin.natAdd n) ↔ _
    have hy : y ∘ Fin.natAdd n = fun _ : Fin 1 => y (Fin.last n) :=
      funext fun j => by rw [Fin.fin_one_eq_zero j]; rfl
    rw [fun_zero (x ∘ Fin.castAdd 0) x, fun_zero (x ∘ Fin.natAdd 0) x, ih, hy]
    exact ⟨fun ⟨h, hl⟩ i => Fin.lastCases hl h i, fun h => ⟨fun j => h j.castSucc, h _⟩⟩

/-- The vector is monotone in each of its constants. -/
theorem vec_le {t t' : Fin n → Diagram S 0 1} (h : ∀ i, t i ≲[I] t' i) :
    vec t ≲[I] vec t' := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact .prod .white rfl rfl (ih fun i => h i.castSucc) (h (Fin.last n))

theorem vec_equiv {t t' : Fin n → Diagram S 0 1} (h : ∀ i, t i ≈[I] t' i) :
    vec t ≈[I] vec t' :=
  ⟨vec_le fun i => (h i).1, vec_le fun i => (h i).2⟩

theorem append_comp_castSucc {α : Sort*} (a : Fin n → α) (b : Fin (m + 1) → α) :
    (fun i : Fin (n + m) => Fin.append a b i.castSucc) = Fin.append a (b ∘ Fin.castSucc) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact (Fin.append_left a b j).trans (Fin.append_left a _ j).symm
  · exact (Fin.append_right a b j.castSucc).trans (Fin.append_right a (b ∘ Fin.castSucc) j).symm

/-- The vector of two lists of constants is the tensor of their vectors. -/
theorem vec_append (a : Fin n → Diagram S 0 1) (b : Fin m → Diagram S 0 1) :
    vec (Fin.append a b) ≈[I] prod .white (vec a) (vec b) rfl rfl := by
  induction m with
  | zero =>
    have h : (Fin.append a b : Fin n → Diagram S 0 1) = a :=
      funext fun i => Fin.append_left a b i
    exact (Equiv.of_eq (congrArg vec h)).trans (Equiv.equation (.prod_empty (vec a))).symm
  | succ m ih =>
    have h : vec (Fin.append a b) = prod .white (vec (Fin.append a (b ∘ Fin.castSucc)))
        (b (Fin.last m)) rfl rfl := by
      show prod .white (vec fun i : Fin (n + m) => Fin.append a b i.castSucc)
        (Fin.append a b (Fin.last (n + m))) rfl rfl = _
      rw [append_comp_castSucc]
      exact congrArg (fun k => prod .white _ k rfl rfl) (Fin.append_right a b (Fin.last m))
    refine (Equiv.of_eq h).trans ((Equiv.prod .white rfl rfl (ih _) (.refl _)).trans ?_)
    exact Equiv.equation
      (.prod_assoc (vec a) (vec (b ∘ Fin.castSucc)) (b (Fin.last m)) rfl rfl rfl rfl)

/-- A diagram closed by two vectors of constants, on its wires in and on its
wires out: the sentence `c(x, y)`. -/
def close (x : Fin n → Diagram S 0 1) (c : Diagram S n m) (y : Fin m → Diagram S 0 1) :
    Diagram S 0 0 :=
  vec x ⨾ c ⨾ (vec y).dagger

/-- Closing is monotone in the diagram and in each constant. -/
theorem close_le {x x' : Fin n → Diagram S 0 1} {c c' : Diagram S n m}
    {y y' : Fin m → Diagram S 0 1} (hx : ∀ i, x i ≲[I] x' i) (hc : c ≲[I] c')
    (hy : ∀ j, y j ≲[I] y' j) : close x c y ≲[I] close x' c' y' :=
  .seq .white (.seq .white (vec_le hx) hc) (vec_le hy).dagger

theorem close_equiv {x x' : Fin n → Diagram S 0 1} {c c' : Diagram S n m}
    {y y' : Fin m → Diagram S 0 1} (hx : ∀ i, x i ≈[I] x' i) (hc : c ≈[I] c')
    (hy : ∀ j, y j ≈[I] y' j) : close x c y ≈[I] close x' c' y' :=
  ⟨close_le (fun i => (hx i).1) hc.1 fun j => (hy j).1,
    close_le (fun i => (hx i).2) hc.2 fun j => (hy j).2⟩

/-- The mirror image of a closed diagram closes the mirror image, the two
vectors exchanged. -/
theorem close_dagger (x : Fin n → Diagram S 0 1) (c : Diagram S n m)
    (y : Fin m → Diagram S 0 1) : (close x c y).dagger ≈[I] close y c.dagger x := by
  have h : (close x c y).dagger = vec y ⨾ (c.dagger ⨾ (vec x).dagger) := by
    simp [close]
  exact (Equiv.of_eq h).trans (Equiv.equation (.seq_assoc _ _ _)).symm

/-- A theory derives a closed diagram when it derives its mirror image. -/
theorem le_close_dagger (x : Fin n → Diagram S 0 1) (c : Diagram S n m)
    (y : Fin m → Diagram S 0 1) :
    (empty .white ≲[I] close y c.dagger x) ↔ (empty .white ≲[I] close x c y) := by
  have h : ∀ {n m : ℕ} (x : Fin n → Diagram S 0 1) (c : Diagram S n m)
      (y : Fin m → Diagram S 0 1), (empty .white ≲[I] close x c y) →
      (empty .white ≲[I] close y c.dagger x) :=
    fun x c y h => h.dagger.trans (close_dagger x c y).1
  exact ⟨fun h' => by simpa using h y c.dagger x h', h x c y⟩

end Diagram

end DisCoLean.Peirce.Beta
