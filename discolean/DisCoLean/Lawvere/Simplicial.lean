import DisCoLean.Lawvere.Boundaries
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Tactic.Linarith

/-! # The Leibniz rule for simplicial sets

The second corollary of Lawvere, *Intrinsic co-Heyting boundaries and the Leibniz rule in certain
toposes* (1991): the simplex category has neither products nor coproducts, yet every monotone map
`u : [n] → [k]` factors as a split mono followed by a split epi, here through `[k] ×ₗₑₓ [n]`
numbered `j (n + 1) + i`, by `i ↦ (u i, i)` and `(j, i) ↦ j`. So in simplicial sets the
co-Heyting boundary of a cartesian product obeys the Leibniz rule. -/

open CategoryTheory Simplicial

open scoped Heyting

universe w

namespace DisCoLean.Lawvere.Simplicial

open Boundaries

/-- Every map of the simplex category factors as a split mono followed by a split epi. -/
theorem splitFactorisation : SplitFactorisation SimplexCategory := by
  intro a b u
  let N := a.len + 1
  let f := u.toOrderHom
  let E := b.len * N + a.len
  have hf : ∀ i, (f i : ℕ) * N + i < E + 1 := fun i => by
    have := (f i).2; have := i.2
    simp only [E, N] at *
    nlinarith
  let mf : Fin (a.len + 1) →o Fin (E + 1) :=
    ⟨fun i => ⟨f i * N + i, hf i⟩, fun i i' h => by
      have := Nat.mul_le_mul_right N (Fin.le_def.1 (f.monotone h))
      exact Fin.le_def.2 (by simp only; have := Fin.le_def.1 h; omega)⟩
  have hdiv : ∀ i, ((f i : ℕ) * N + i) / N = f i := fun i => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt i.2, zero_add]
  have hmod : ∀ i, ((f i : ℕ) * N + i) % N = i := fun i => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
  have mf_le : ∀ i i', mf i ≤ mf i' → i ≤ i' := fun i i' h => by
    by_contra hlt
    push Not at hlt
    have h' : mf i' ≤ mf i := mf.monotone hlt.le
    have : mf i = mf i' := le_antisymm h h'
    have := congrArg (fun t : Fin (E + 1) => (t : ℕ) % N) this
    change ((f i : ℕ) * N + i) % N = ((f i' : ℕ) * N + i') % N at this
    rw [hmod, hmod] at this
    exact absurd (Fin.ext this) hlt.ne'
  let pf : Fin (E + 1) →o Fin (b.len + 1) :=
    ⟨fun t => ⟨t / N, by
      have := t.2
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
      simp only [E, N] at *
      nlinarith⟩, fun t t' h => Fin.le_def.2 (Nat.div_le_div_right (Fin.le_def.1 h))⟩
  let sf : Fin (b.len + 1) →o Fin (E + 1) :=
    ⟨fun j => ⟨j * N, by
      have := j.2
      simp only [E, N] at *
      nlinarith⟩, fun j j' h => Fin.le_def.2 (Nat.mul_le_mul_right _ (Fin.le_def.1 h))⟩
  let rf : Fin (E + 1) →o Fin (a.len + 1) :=
    ⟨fun t => (Finset.univ.filter (fun i => mf i ≤ t)).sup id, fun t t' h =>
      Finset.sup_mono fun i hi =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.trans h⟩⟩
  refine ⟨⦋E⦌, SimplexCategory.Hom.mk mf, SimplexCategory.Hom.mk pf,
    IsSplitMono.mk' ⟨SimplexCategory.Hom.mk rf, ?_⟩, IsSplitEpi.mk' ⟨SimplexCategory.Hom.mk sf, ?_⟩,
    ?_⟩
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    change rf (mf i) = i
    refine le_antisymm (Finset.sup_le fun i' hi' => mf_le _ _ (Finset.mem_filter.1 hi').2) ?_
    exact Finset.le_sup (f := id) (s := Finset.univ.filter (fun i' => mf i' ≤ mf i)) (b := i)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl (mf i)⟩)
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
    change pf (sf j) = j
    exact Fin.ext (Nat.mul_div_cancel _ (Nat.succ_pos _))
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    change pf (mf i) = f i
    exact Fin.ext (hdiv i)

/-- Second corollary: in the topos of simplicial sets, `∂(A × B) = ∂A × B ⊔ A × ∂B` for the
co-Heyting boundaries in `X × Y`, `X` and `Y`. -/
theorem boundary_prod {X Y : SimplexCategoryᵒᵖ ⥤ Type w} (A : Subfunctor X) (B : Subfunctor Y) :
    ∂ (prod A B) = prod (∂ A) B ⊔ prod A (∂ B) :=
  Boundaries.boundary_prod splitFactorisation A B

end DisCoLean.Lawvere.Simplicial
