import DisCoLean.Peirce.Beta.Translation
import Mathlib.Tactic.Tauto

/-!
# The calculus of neo-Peircean relations

The axioms of NPR, Fig. 9 of Bonchi, Di Giorgio, Haydon and Sobociński
(arXiv:2401.07055), as the laws of `beta.Model` state them: on one wire `x`,
with the boxes `a`, `b`, `c`, `d : x → x` any diagrams. The black structure
is the white one seen through a cut, as in `discopy.peirce.beta`: the black
identity `~id`, the relative sum `~(~c >> ~d)` and the black tensor
`~(~c @ ~d)`, and the linear adjoint `~c[::-1]` of a relation is the cut of its
mirror image, bent with a cup and a cap. An equation of the paper is two
inclusions.

`Le` is the precongruence they generate, the syntactic inclusion `≲` of the
paper: closed under composition and tensor, and reversed by a cut, since a cut
is primitive here where the paper defines the complement. `Le.sound` is
Proposition 6.7: an inclusion it derives holds in every model.
-/

namespace DisCoLean.Peirce.Beta

variable {S : Signature}

namespace Diagram

/-- The spiders on one wire. -/
def cp : Diagram S 1 2 := spider 1 2 1
def mg : Diagram S 2 1 := spider 2 1 1
def dc : Diagram S 1 0 := spider 1 0 1
def st : Diagram S 0 1 := spider 0 1 1
def sw : Diagram S 2 2 := swap 1 1
def cap1 : Diagram S 0 2 := spider 0 2 1
def cup1 : Diagram S 2 0 := spider 2 0 1

/-- `x @ f`, the wire `x` on the left. -/
def xl {n m : ℕ} (f : Diagram S n m) : Diagram S (1 + n) (1 + m) := tensor (id 1) f

/-- `f @ x`, the wire `x` on the right. -/
def xr {n m : ℕ} (f : Diagram S n m) : Diagram S (n + 1) (m + 1) := tensor f (id 1)

/-- The black identity, the difference relation: `beta.black_id`. -/
def bid (n : ℕ) : Diagram S n n := cut (id n)

/-- The relative sum, the black composition: `alpha.Diagram.relative_sum`. -/
def rs {n k m : ℕ} (c : Diagram S n k) (d : Diagram S k m) : Diagram S n m :=
  cut (comp (cut c) (cut d))

/-- The black tensor: `alpha.Diagram.par`. -/
def par {n m n' m' : ℕ} (c : Diagram S n m) (d : Diagram S n' m') :
    Diagram S (n + n') (m + m') :=
  cut (tensor (cut c) (cut d))

/-- The intersection of two relations on one wire: `beta.Diagram.conjunction`. -/
def conj (c d : Diagram S 1 1) : Diagram S 1 1 := comp cp (comp (tensor c d) mg)

/-- The mirror image of a relation on one wire, bent with a cap and a cup. -/
def mirror (c : Diagram S 1 1) : Diagram S 1 1 :=
  comp (xr cap1 : Diagram S 1 3) (comp (xr (xl c) : Diagram S 3 3) (xl cup1 : Diagram S 3 1))

/-- The linear adjoint, the complement of the mirror image:
`beta.linear_adjoint`. -/
def ladj (c : Diagram S 1 1) : Diagram S 1 1 := cut (mirror c)

/-- The inequations of Fig. 9, those its equations give in both directions
listed in `Equation`, each named after its law of `beta.Model`. -/
inductive Axiom : {n m : ℕ} → Diagram S n m → Diagram S n m → Prop
  | discard_counit : Axiom (comp st dc) (id 0)
  | copy_counit : Axiom (comp mg cp) (id 2)
  | discard_unit : Axiom (id 1) (comp dc st)
  | copy_unit : Axiom (id 1) (comp cp mg)
  | copy_naturality (c : Diagram S 1 1) : Axiom (comp c cp) (comp cp (tensor c c))
  | discard_naturality (c : Diagram S 1 1) : Axiom (comp c dc) dc
  | black_start_counit : Axiom (rs (cut dc) (cut st)) (bid 1)
  | black_merge_counit : Axiom (rs (cut cp) (cut mg)) (bid 1)
  | black_start_unit : Axiom (bid 0) (rs (cut st) (cut dc))
  | black_merge_unit : Axiom (par (bid 1) (bid 1)) (rs (cut mg) (cut cp))
  | black_copy_naturality (c : Diagram S 1 1) :
      Axiom (rs (cut cp) (par c c)) (rs c (cut cp))
  | black_discard_naturality (c : Diagram S 1 1) : Axiom (cut dc) (rs c (cut dc))
  | linear_distributivity_left (a b c : Diagram S 1 1) :
      Axiom (comp a (rs b c)) (rs (comp a b) c)
  | linear_distributivity_right (a b c : Diagram S 1 1) :
      Axiom (comp (rs a b) c) (rs a (comp b c))
  | swap_white_unit : Axiom (id 2) (rs sw (cut sw))
  | swap_white_counit : Axiom (comp (cut sw) sw) (bid 2)
  | swap_black_unit : Axiom (id 2) (rs (cut sw) sw)
  | swap_black_counit : Axiom (comp sw (cut sw)) (bid 2)
  | box_white_unit (c : Diagram S 1 1) : Axiom (id 1) (rs c (ladj c))
  | box_white_counit (c : Diagram S 1 1) : Axiom (comp (ladj c) c) (bid 1)
  | box_black_unit (c : Diagram S 1 1) : Axiom (id 1) (rs (cut c) (ladj (cut c)))
  | box_black_counit (c : Diagram S 1 1) : Axiom (comp (ladj (cut c)) (cut c)) (bid 1)
  | white_par_identity : Axiom (id 2) (par (id 1) (id 1))
  | black_tensor_identity : Axiom (tensor (bid 1) (bid 1)) (bid 2)
  | white_linear_strength_left (a b c d : Diagram S 1 1) :
      Axiom (tensor (rs a b) (rs c d)) (rs (tensor a c) (par b d))
  | black_linear_strength_left (a b c d : Diagram S 1 1) :
      Axiom (comp (par a c) (tensor b d)) (par (comp a b) (comp c d))
  | white_linear_strength_right (a b c d : Diagram S 1 1) :
      Axiom (tensor (rs a b) (rs c d)) (rs (par a c) (tensor b d))
  | black_linear_strength_right (a b c d : Diagram S 1 1) :
      Axiom (comp (tensor a c) (par b d)) (par (comp a b) (comp c d))
  | copy_black_merge_unit : Axiom (id 1) (rs cp (cut mg))
  | copy_black_merge_counit : Axiom (comp (cut mg) cp) (bid 2)
  | discard_black_start_unit : Axiom (id 1) (rs dc (cut st))
  | discard_black_start_counit : Axiom (comp (cut st) dc) (bid 0)
  | black_copy_merge_unit : Axiom (id 1) (rs (cut cp) mg)
  | black_copy_merge_counit : Axiom (comp mg (cut cp)) (bid 2)
  | black_discard_start_unit : Axiom (id 1) (rs (cut dc) st)
  | black_discard_start_counit : Axiom (comp st (cut dc)) (bid 0)
  | merge_black_copy_unit : Axiom (id 2) (rs mg (cut cp))
  | merge_black_copy_counit : Axiom (comp (cut cp) mg) (bid 1)
  | start_black_discard_unit : Axiom (id 0) (rs st (cut dc))
  | start_black_discard_counit : Axiom (comp (cut dc) st) (bid 1)
  | black_merge_copy_unit : Axiom (id 2) (rs (cut mg) cp)
  | black_merge_copy_counit : Axiom (comp cp (cut mg)) (bid 1)
  | black_start_discard_unit : Axiom (id 0) (rs (cut st) dc)
  | black_start_discard_counit : Axiom (comp dc (cut st)) (bid 1)

/-- The equations of Fig. 9, and those of the cut of `beta.Model`. -/
inductive Equation : {n m : ℕ} → Diagram S n m → Diagram S n m → Prop
  | copy_associativity : Equation (comp cp (xl cp)) (comp cp (xr cp))
  | copy_unitality : Equation (comp cp (xl dc)) (id 1)
  | copy_commutativity : Equation (comp cp sw) cp
  | merge_associativity : Equation (comp (xl mg) mg) (comp (xr mg) mg)
  | merge_unitality : Equation (comp (xl st) mg) (id 1)
  | merge_commutativity : Equation (comp sw mg) mg
  | frobenius_law :
      Equation (comp (xr cp) (xl mg)) (comp (xl cp) (xr mg))
  | speciality : Equation (comp cp mg) (id 1)
  | black_copy_associativity :
      Equation (rs (cut cp) (par (bid 1) (cut cp) : Diagram S 2 3)) (rs (cut cp) (par (cut cp) (bid 1) : Diagram S 2 3))
  | black_copy_unitality : Equation (rs (cut cp) (par (bid 1) (cut dc) : Diagram S 2 1)) (bid 1)
  | black_copy_commutativity : Equation (rs (cut cp) (cut sw)) (cut cp)
  | black_merge_associativity :
      Equation (rs (par (bid 1) (cut mg) : Diagram S 3 2) (cut mg)) (rs (par (cut mg) (bid 1) : Diagram S 3 2) (cut mg))
  | black_merge_unitality : Equation (rs (par (bid 1) (cut st) : Diagram S 1 2) (cut mg)) (bid 1)
  | black_merge_commutativity : Equation (rs (cut sw) (cut mg)) (cut mg)
  | black_frobenius_law : Equation (rs (par (cut cp) (bid 1) : Diagram S 2 3) (par (bid 1) (cut mg) : Diagram S 3 2))
      (rs (par (bid 1) (cut cp) : Diagram S 2 3) (par (cut mg) (bid 1) : Diagram S 3 2))
  | black_speciality : Equation (rs (cut cp) (cut mg)) (bid 1)
  | linear_frobenius_black_white : Equation (comp (xr (cut cp)) (xl mg))
      (comp (xl cp) (xr (cut mg)))
  | linear_frobenius_white_black : Equation (comp (xr cp) (xl (cut mg)))
      (comp (xl (cut cp)) (xr mg))
  | black_linear_frobenius_white_black : Equation (rs (par cp (bid 1) : Diagram S 2 3) (par (bid 1) (cut mg) : Diagram S 3 2))
      (rs (par (bid 1) (cut cp) : Diagram S 2 3) (par mg (bid 1) : Diagram S 3 2))
  | black_linear_frobenius_black_white : Equation (rs (par (cut cp) (bid 1) : Diagram S 2 3) (par (bid 1) mg : Diagram S 3 2))
      (rs (par (bid 1) cp : Diagram S 2 3) (par (cut mg) (bid 1) : Diagram S 3 2))
  | double_cut (c : Diagram S 1 1) : Equation (cut (cut c)) c
  | de_morgan (a b : Diagram S 1 1) :
      Equation (cut (conj a b)) (cut (conj (cut (cut a)) (cut (cut b))))

/-- Syntactic inclusion `≲`, the precongruence the axioms generate. -/
inductive Le : {n m : ℕ} → Diagram S n m → Diagram S n m → Prop
  | refl {n m : ℕ} (c : Diagram S n m) : Le c c
  | trans {n m : ℕ} {c d e : Diagram S n m} : Le c d → Le d e → Le c e
  | comp {n k m : ℕ} {c c' : Diagram S n k} {d d' : Diagram S k m} :
      Le c c' → Le d d' → Le (comp c d) (comp c' d')
  | tensor {n m n' m' : ℕ} {c c' : Diagram S n m} {d d' : Diagram S n' m'} :
      Le c c' → Le d d' → Le (tensor c d) (tensor c' d')
  | cut {n m : ℕ} {c d : Diagram S n m} : Le c d → Le (cut d) (cut c)
  | ax {n m : ℕ} {c d : Diagram S n m} : Axiom c d → Le c d
  | eq {n m : ℕ} {c d : Diagram S n m} : Equation c d → Le c d
  | eq_symm {n m : ℕ} {c d : Diagram S n m} : Equation c d → Le d c

/-! ## Soundness -/

variable {X : Type*} (M : Model S X)

/-- A relation on one wire, between two values. -/
def rel1 (c : Diagram S 1 1) (p q : X) : Prop := sem M c (fun _ => p) (fun _ => q)

theorem sem_one (c : Diagram S 1 1) (u v : Fin 1 → X) : sem M c u v ↔ rel1 M c (u 0) (v 0) := by
  unfold rel1
  have hu : u = fun _ => u 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  have hv : v = fun _ => v 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  rw [← hu, ← hv]

theorem fin2 {p : Fin 2 → Prop} : (∀ i, p i) ↔ p 0 ∧ p 1 :=
  ⟨fun h => ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i => by
    rcases i with ⟨_ | _ | i, hi⟩
    · exact h0
    · exact h1
    · omega⟩

theorem fin1 {p : Fin 1 → Prop} : (∀ i, p i) ↔ p 0 :=
  ⟨fun h => h 0, fun h i => by rw [Fin.fin_one_eq_zero i]; exact h⟩

theorem fin0 {p : Fin 0 → Prop} : (∀ i, p i) ↔ True := ⟨fun _ => trivial, fun _ i => i.elim0⟩

theorem fin3 {p : Fin (2 * 1) → Prop} : (∀ i, p i) ↔ p 0 ∧ p 1 := fin2

@[simp] theorem modNat_one' {k : ℕ} (q : Fin (k * 1)) : Fin.modNat q = 0 := Subsingleton.elim _ _

@[simp] theorem cons_two {k : ℕ} (a b c : X) (f : Fin k → X) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin (k + 3) → X) 2 = c := rfl

/-- Unfold a diagram on one wire into first-order logic on its values. -/
macro "npr" : tactic => `(tactic| (
  (try simp only [cp, mg, dc, st, sw, cap1, cup1, xl, xr, bid, rs, par, conj, ladj, mirror,
    sem_comp, sem_tensor,
    sem_cut, sem_id, sem_spider, sem_swap, funext_iff, fin0, fin1, fin2, fin3,
    modNat_one', Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Function.comp_apply, Fin.cons_zero, Fin.cons_succ] at *)
  <;> (try simp only [sem_one] at *)
  <;> (try simp [cons_two, Fin.castAdd, Fin.natAdd, Fin.castLE, Fin.append, Fin.addCases, Fin.subNat] at *)
  <;> first | tauto | grind))

theorem Axiom.sound {n m : ℕ} {c d : Diagram S n m} (h : Axiom c d) (x : Fin n → X)
    (y : Fin m → X) : sem M c x y → sem M d x y := by
  cases h <;> intro hc <;> npr

theorem Equation.sound {n m : ℕ} {c d : Diagram S n m} (h : Equation c d) (x : Fin n → X)
    (y : Fin m → X) : sem M c x y ↔ sem M d x y := by
  cases h <;> constructor <;> intro hc <;> npr

/-- Syntactic inclusion is sound, Proposition 6.7: what it derives holds in
every model. -/
theorem Le.sound {n m : ℕ} {c d : Diagram S n m} (h : Le c d) (x : Fin n → X)
    (y : Fin m → X) : sem M c x y → sem M d x y := by
  induction h with
  | refl => exact _root_.id
  | trans _ _ ih₁ ih₂ => exact fun h => ih₂ _ _ (ih₁ _ _ h)
  | comp _ _ ihc ihd => exact fun ⟨z, h₁, h₂⟩ => ⟨z, ihc _ _ h₁, ihd _ _ h₂⟩
  | tensor _ _ ihc ihd => exact fun ⟨h₁, h₂⟩ => ⟨ihc _ _ h₁, ihd _ _ h₂⟩
  | cut _ ih => exact fun h h' => h (ih _ _ h')
  | ax h => exact h.sound M _ _
  | eq h => exact (h.sound M _ _).1
  | eq_symm h => exact (h.sound M _ _).2

end Diagram

end DisCoLean.Peirce.Beta
