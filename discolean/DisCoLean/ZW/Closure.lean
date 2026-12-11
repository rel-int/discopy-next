import DisCoLean.ZW.Natural

/-!
# The closure of the normal forms under the generators

What `complete_of_closure` asks for, one generator at a time: a generator
applied at any position to a state in normal form is a state in normal form.

A morphism after the first wire of a controlled state acts on the two branches
of its first node, when the merge is natural in it (`Ctrl.shift`). So the
controlled states are closed under a layer of such a morphism once they are
closed under it on their first wires (`Ctrl.layer`), by induction on the
position.

The swap is the first generator: `closedUnder_swap`, from the swap of the first
two wires (`plus_cons_cons_swap`). It depends on the equation `CopyW`.
-/

namespace DisCoLean.ZW

universe u

open CategoryTheory

variable {R : Type u} [CommRing R]

namespace Hom

variable {i j k l i' j' N K I J : ℕ}

/-- A morphism on the tail of a `|0⟩` branch. -/
theorem zeroCons_comp {n n' : ℕ} (a : Hom R 1 n) (L : Hom R n n') :
    zeroCons a ≫ tensor (idn 1) L (Nat.add_comm n 1) (Nat.add_comm n' 1) = zeroCons (a ≫ L) := by
  unfold zeroCons
  rw [tensor_comp, Category.comp_id]

/-- A morphism on the tail of a copy branch. -/
theorem copyCons_comp {n n' : ℕ} (b : Hom R 1 n) (L : Hom R n n') :
    copyCons b ≫ tensor (idn 1) L (Nat.add_comm n 1) (Nat.add_comm n' 1) = copyCons (b ≫ L) := by
  unfold copyCons
  rw [Category.assoc, tensor_comp, Category.comp_id]

/-- The controlled states are closed under a morphism after their first wire,
when they are closed under it and the merge is natural in it. -/
theorem Ctrl.shift {n n' : ℕ} {L : Hom R n n'} (hL : MergeHom L)
    (H : ∀ {x : Hom R 1 n}, Ctrl x → Ctrl (x ≫ L)) {x : Hom R 1 (n + 1)} (hx : Ctrl x) :
    Ctrl (x ≫ tensor (idn 1) L (Nat.add_comm n 1) (Nat.add_comm n' 1)) := by
  cases hx with
  | succ ha hb =>
    rw [((mergeHom_idn 1).tensor hL (Nat.add_comm n 1) (Nat.add_comm n' 1)).plus, zeroCons_comp,
      copyCons_comp]
    exact Ctrl.succ (H ha) (H hb)

/-- A layer with one more wire on its left is a layer beside a wire. -/
theorem layer_succ (a : ℕ) (x : Hom R i j) (b : ℕ) (hI : I = a + 1 + i) (hJ : J = a + 1 + j)
    (h1 : N = I + b) (h2 : K = J + b) :
    layer (a + 1) x b hI hJ h1 h2
      = tensor (idn 1) (layer a x b (I := a + i) (J := a + j) (N := a + i + b) (K := a + j + b)
          rfl rfl rfl rfl) (by omega) (by omega) := by
  subst hI hJ h1 h2
  unfold layer
  rw [tensor_idn_congr (Nat.add_comm a 1) x, idn_add_tensor 1 a x,
    tensor_assoc (idn 1) (tensor (idn a) x rfl rfl) (idn b)]

/-- The controlled states are closed under a swap of their first two wires. -/
theorem Ctrl.swap_head (hK : CopyW R) {n : ℕ} {x : Hom R 1 (n + 1 + 1)} (hx : Ctrl x)
    (h : n + 1 + 1 = 2 + n) : Ctrl (x ≫ tensor swap (idn n) h h) := by
  cases hx with
  | succ ha hb =>
    cases ha with
    | succ h00 h01 =>
      cases hb with
      | succ h10 h11 =>
        rw [plus_cons_cons_swap hK]
        exact Ctrl.succ (Ctrl.succ h00 h10) (Ctrl.succ h01 h11)

/-- The controlled states are closed under a layer of a morphism the merge is
natural in, when they are closed under it on their first wires. -/
theorem Ctrl.layer {g : Hom R i j} (hg : MergeHom g)
    (H : ∀ (b : ℕ) {N K : ℕ} (h1 : N = i + b) (h2 : K = j + b) {x : Hom R 1 N},
      Ctrl x → Ctrl (x ≫ tensor g (idn b) h1 h2)) :
    ∀ (a b : ℕ) {N K I J : ℕ} (hI : I = a + i) (hJ : J = a + j) (h1 : N = I + b) (h2 : K = J + b)
      {x : Hom R 1 N}, Ctrl x → Ctrl (x ≫ Hom.layer a g b hI hJ h1 h2)
  | 0, b, N, K, I, J, hI, hJ, h1, h2, x, hx => by
    obtain rfl : I = i := by omega
    obtain rfl : J = j := by omega
    unfold Hom.layer
    rw [unit_tensor]
    exact H b h1 h2 hx
  | a + 1, b, N, K, I, J, hI, hJ, h1, h2, x, hx => by
    obtain rfl : N = a + i + b + 1 := by omega
    obtain rfl : K = a + j + b + 1 := by omega
    rw [layer_succ]
    exact Ctrl.shift (hg.layer a b rfl rfl rfl rfl)
      (fun hy => Ctrl.layer hg H a b rfl rfl rfl rfl hy) hx

/-- The controlled states are closed under a swap at any position. -/
theorem Ctrl.swap (hK : CopyW R) (a b : ℕ) {N K I J : ℕ} (hI : I = a + 2) (hJ : J = a + 2)
    (h1 : N = I + b) (h2 : K = J + b) {x : Hom R 1 N} (hx : Ctrl x) :
    Ctrl (x ≫ Hom.layer a swap b hI hJ h1 h2) := by
  refine Ctrl.layer mergeHom_swap ?_ a b hI hJ h1 h2 hx
  intro b N K h1 h2 x hx
  obtain rfl : N = b + 1 + 1 := by omega
  obtain rfl : K = b + 1 + 1 := by omega
  exact hx.swap_head hK h1

/-- The states in normal form are closed under a swap at any position. -/
theorem closedUnder_swap (hK : CopyW R) : ClosedUnder (Gen.swap : Gen R 2 2) := by
  intro N K I J a b hI hJ h1 h2 s hs
  obtain ⟨x, hx, rfl⟩ := hs
  exact ⟨_, hx.swap hK a b hI hJ h1 h2, Category.assoc _ _ _⟩

end Hom
end DisCoLean.ZW
