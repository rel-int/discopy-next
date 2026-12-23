import DisCoLean.Graphical.Diagram
import Mathlib.Tactic.Abel

/-!
# Soundness: an equation that follows from the axioms holds of the diagrams

Each axiom of symmetric traced categories is an isomorphism between diagrams. For
those of symmetric monoidal categories we follow each wire; those of the trace
come from `DisCoLean.Graphical.Wiring`.
-/

namespace DisCoLean.Graphical.Diagram

open Wiring

universe u v

variable {S : Signature.{u, v}} {W X Y Z X' Y' Z' X'' Y'' A A' B B' C D : Obj S.Ob}

/-! ### Isomorphism is a congruence -/

theorem dom_trans {a b c : S.Box} (h : a = b) (k : b = c) (w : (S.dom a).Wire) :
    k ▸ (h ▸ w : (S.dom b).Wire) = (h.trans k ▸ w : (S.dom c).Wire) := by subst h; subst k; rfl

theorem cod_trans {a b c : S.Box} (h : a = b) (k : b = c) (w : (S.cod a).Wire) :
    k ▸ (h ▸ w : (S.cod b).Wire) = (h.trans k ▸ w : (S.cod c).Wire) := by subst h; subst k; rfl

theorem mapIn_mapIn {N N' N'' : Type} {b : N → S.Box} {b' : N' → S.Box} {b'' : N'' → S.Box}
    (σ : N → N') (h : ∀ n, b n = b' (σ n)) (τ : N' → N'') (k : ∀ n, b' n = b'' (τ n))
    (p : X.Wire ⊕ In S b) :
    mapIn τ k (mapIn σ h p) = mapIn (τ ∘ σ) (fun n => (h n).trans (k (σ n))) p := by
  rcases p with x | ⟨n, w⟩
  · rfl
  · exact congrArg Sum.inr (congrArg (Sigma.mk _) (dom_trans _ _ w))

theorem mapOut_mapOut {N N' N'' : Type} {b : N → S.Box} {b' : N' → S.Box} {b'' : N'' → S.Box}
    (σ : N → N') (h : ∀ n, b n = b' (σ n)) (τ : N' → N'') (k : ∀ n, b' n = b'' (τ n))
    (p : X.Wire ⊕ Out S b) :
    mapOut τ k (mapOut σ h p) = mapOut (τ ∘ σ) (fun n => (h n).trans (k (σ n))) p := by
  rcases p with x | ⟨n, w⟩
  · rfl
  · exact congrArg Sum.inr (congrArg (Sigma.mk _) (cod_trans _ _ w))

theorem mapIn_id {N : Type} {b : N → S.Box} {σ : N → N} (hσ : σ = id) (h : ∀ n, b n = b (σ n))
    (p : X.Wire ⊕ In S b) : mapIn σ h p = p := by
  subst hσ
  rcases p with x | ⟨n, w⟩ <;> rfl

theorem mapOut_id {N : Type} {b : N → S.Box} {σ : N → N} (hσ : σ = id) (h : ∀ n, b n = b (σ n))
    (p : X.Wire ⊕ Out S b) : mapOut σ h p = p := by
  subst hσ
  rcases p with x | ⟨n, w⟩ <;> rfl

theorem Iso.refl (d : Diagram S X Y) : Iso d d :=
  ⟨.refl _, fun _ => rfl, rfl, fun p =>
    (congrArg d.wire (mapOut_id rfl _ p)).trans (mapIn_id rfl _ _).symm⟩

theorem Iso.trans {d e f : Diagram S X Y} : Iso d e → Iso e f → Iso d f := by
  rintro ⟨σ, h, l, w⟩ ⟨τ, k, l', w'⟩
  refine ⟨σ.trans τ, fun n => (h n).trans (k (σ n)), l.trans l', fun p => ?_⟩
  refine (congrArg f.wire (mapOut_mapOut σ h τ k p).symm).trans ?_
  rw [w', w]
  exact mapIn_mapIn σ h τ k _

theorem mapOut_symm {N N' : Type} {b : N → S.Box} {b' : N' → S.Box} (σ : N ≃ N')
    (h : ∀ n, b n = b' (σ n)) (k : ∀ n, b' n = b (σ.symm n)) (p : X.Wire ⊕ Out S b') :
    mapOut σ h (mapOut σ.symm k p) = p := by
  rw [mapOut_mapOut]; exact mapOut_id (funext σ.apply_symm_apply) _ p

theorem Iso.symm {d e : Diagram S X Y} : Iso d e → Iso e d := by
  rintro ⟨σ, h, l, w⟩
  have k : ∀ n, e.box n = d.box (σ.symm n) := fun n => by rw [h, σ.apply_symm_apply]
  refine ⟨σ.symm, k, l.symm, fun p => ?_⟩
  have h1 := mapOut_symm σ h k p
  rw [← h1, w, mapIn_mapIn, h1]
  exact (mapIn_id (funext σ.symm_apply_apply) _ _).symm

theorem comp_congr {f f' : Diagram S X Y} {g g' : Diagram S Y Z} (hf : Iso f f') (hg : Iso g g') :
    Iso (f.comp g) (f'.comp g') := by
  obtain ⟨σ, h, l, w⟩ := hf
  obtain ⟨τ, k, l', w'⟩ := hg
  let hs : ∀ n, (f.comp g).box n = (f'.comp g').box (Equiv.sumCongr σ τ n) := Sum.rec h k
  have h2 : ∀ q, last f' g' (mapIn τ k q) = mapIn (Equiv.sumCongr σ τ) hs (last f g q) := by
    rintro (_ | _) <;> rfl
  have h1 : ∀ q, next f' g' (mapIn σ h q) = mapIn (Equiv.sumCongr σ τ) hs (next f g q) := by
    rintro (y | _)
    · exact (congrArg _ (w' (.inl y))).trans (h2 _)
    · rfl
  refine ⟨Equiv.sumCongr σ τ, hs, by simp only [comp, l, l'], ?_⟩
  rintro (x | ⟨n | n, p⟩)
  · exact (comp_inl _ _ _).trans ((congrArg _ (w (.inl x))).trans ((h1 _).trans
      (congrArg _ (comp_inl _ _ _).symm)))
  · exact (comp_left _ _ _ _).trans ((congrArg _ (w (.inr ⟨n, p⟩))).trans ((h1 _).trans
      (congrArg _ (comp_left _ _ _ _).symm)))
  · exact (comp_right _ _ _ _).trans ((congrArg _ (w' (.inr ⟨n, p⟩))).trans ((h2 _).trans
      (congrArg _ (comp_right _ _ _ _).symm)))

theorem tensor_congr {f f' : Diagram S X Y} {g g' : Diagram S X' Y'} (hf : Iso f f')
    (hg : Iso g g') : Iso (f.tensor g) (f'.tensor g') := by
  obtain ⟨σ, h, l, w⟩ := hf
  obtain ⟨τ, k, l', w'⟩ := hg
  let hs : ∀ n, (f.tensor g).box n = (f'.tensor g').box (Equiv.sumCongr σ τ n) := Sum.rec h k
  have h1 : ∀ q, onLeft f' g' (mapIn σ h q) = mapIn (Equiv.sumCongr σ τ) hs (onLeft f g q) := by
    rintro (_ | _) <;> rfl
  have h2 : ∀ q, onRight f' g' (mapIn τ k q) = mapIn (Equiv.sumCongr σ τ) hs (onRight f g q) := by
    rintro (_ | _) <;> rfl
  refine ⟨Equiv.sumCongr σ τ, hs, by simp only [tensor, l, l'], ?_⟩
  rintro ((x | x) | ⟨n | n, p⟩)
  · exact (tensor_inl _ _ _).trans ((congrArg _ (w (.inl x))).trans ((h1 _).trans
      (congrArg _ (tensor_inl _ _ _).symm)))
  · exact (tensor_inr _ _ _).trans ((congrArg _ (w' (.inl x))).trans ((h2 _).trans
      (congrArg _ (tensor_inr _ _ _).symm)))
  · exact (tensor_left _ _ _ _).trans ((congrArg _ (w (.inr ⟨n, p⟩))).trans ((h1 _).trans
      (congrArg _ (tensor_left _ _ _ _).symm)))
  · exact (tensor_right _ _ _ _).trans ((congrArg _ (w' (.inr ⟨n, p⟩))).trans ((h2 _).trans
      (congrArg _ (tensor_right _ _ _ _).symm)))

/-! ### Symmetric monoidal categories -/

/-- A diagram with no box, along a structural term. -/
abbrev ofSym (f : Sym X Y) : Diagram S X Y := ofPerm f.perm f.label_perm

instance (f : Sym X Y) : IsEmpty (ofSym (S := S) f).N := inferInstanceAs (IsEmpty Empty)

theorem id_comp (f : Diagram S X Y) : Iso ((ofSym (.id X)).comp f) f := by
  have k : ∀ q, q = mapIn (Equiv.emptySum _ _) (Sum.rec (fun n => n.elim) fun _ => rfl)
      (last (ofSym (.id X)) f q) := by rintro (_ | ⟨_, _⟩) <;> rfl
  refine ⟨Equiv.emptySum _ _, Sum.rec (fun n => n.elim) fun _ => rfl, zero_add _, ?_⟩
  rintro (x | ⟨n | n, p⟩)
  · exact (k _).trans (congrArg _ (comp_inl (ofSym (.id X)) f x).symm)
  · exact n.elim
  · exact (k _).trans (congrArg _ (comp_right (ofSym (.id X)) f n p).symm)

theorem comp_id (f : Diagram S X Y) : Iso (f.comp (ofSym (.id Y))) f := by
  have k : ∀ q, q = mapIn (Equiv.sumEmpty _ _) (Sum.rec (fun _ => rfl) fun n => n.elim)
      (next f (ofSym (.id Y)) q) := by rintro (_ | ⟨_, _⟩) <;> rfl
  refine ⟨Equiv.sumEmpty _ _, Sum.rec (fun _ => rfl) fun n => n.elim, add_zero _, ?_⟩
  rintro (x | ⟨n | n, p⟩)
  · exact (k _).trans (congrArg _ (comp_inl _ _ _).symm)
  · exact (k _).trans (congrArg _ (comp_left _ _ _ _).symm)
  · exact n.elim

theorem comp_assoc (f : Diagram S W X) (g : Diagram S X Y) (h : Diagram S Y Z) :
    Iso ((f.comp g).comp h) (f.comp (g.comp h)) := by
  have hs : ∀ n, ((f.comp g).comp h).box n = (f.comp (g.comp h)).box (Equiv.sumAssoc _ _ _ n) := by
    rintro ((_ | _) | _) <;> rfl
  have k1 : ∀ q, last f (g.comp h) (last g h q) =
      mapIn (Equiv.sumAssoc _ _ _) hs (last (f.comp g) h q) := by rintro (_ | ⟨_, _⟩) <;> rfl
  have k2 : ∀ q, last f (g.comp h) (next g h q) =
      mapIn (Equiv.sumAssoc _ _ _) hs (next (f.comp g) h (last f g q)) := by
    rintro (_ | ⟨_, _⟩)
    · exact k1 _
    · rfl
  have k3 : ∀ q, next f (g.comp h) q =
      mapIn (Equiv.sumAssoc _ _ _) hs (next (f.comp g) h (next f g q)) := by
    rintro (_ | ⟨_, _⟩)
    · exact (congrArg _ (comp_inl _ _ _)).trans (k2 _)
    · rfl
  refine ⟨Equiv.sumAssoc _ _ _, hs, add_assoc _ _ _, ?_⟩
  rintro (x | ⟨(n | n) | n, p⟩)
  · exact (comp_inl _ _ _).trans ((k3 _).trans
      (congrArg _ ((comp_inl _ _ _).trans (congrArg _ (comp_inl _ _ _))).symm))
  · exact (comp_left _ _ _ _).trans ((k3 _).trans
      (congrArg _ ((comp_left _ _ _ _).trans (congrArg _ (comp_left _ _ _ _))).symm))
  · exact ((comp_right _ _ _ _).trans (congrArg _ (comp_left _ _ _ _))).trans ((k2 _).trans
      (congrArg _ ((comp_left _ _ _ _).trans (congrArg _ (comp_right _ _ _ _))).symm))
  · exact ((comp_right _ _ _ _).trans (congrArg _ (comp_right _ _ _ _))).trans ((k1 _).trans
      (congrArg _ (comp_right _ _ _ _).symm))

theorem tensor_comp (f : Diagram S X Y) (g : Diagram S Y Z) (f' : Diagram S X' Y')
    (g' : Diagram S Y' Z') :
    Iso ((f.tensor f').comp (g.tensor g')) ((f.comp g).tensor (f'.comp g')) := by
  have hs : ∀ n, ((f.tensor f').comp (g.tensor g')).box n =
      ((f.comp g).tensor (f'.comp g')).box (Equiv.sumSumSumComm _ _ _ _ n) := by
    rintro ((_ | _) | (_ | _)) <;> rfl
  have k1 : ∀ q, onLeft (f.comp g) (f'.comp g') (last f g q) = mapIn (Equiv.sumSumSumComm _ _ _ _) hs
      (last (f.tensor f') (g.tensor g') (onLeft g g' q)) := by rintro (_ | ⟨_, _⟩) <;> rfl
  have k2 : ∀ q, onRight (f.comp g) (f'.comp g') (last f' g' q) =
      mapIn (Equiv.sumSumSumComm _ _ _ _) hs
        (last (f.tensor f') (g.tensor g') (onRight g g' q)) := by rintro (_ | ⟨_, _⟩) <;> rfl
  have k3 : ∀ q, onLeft (f.comp g) (f'.comp g') (next f g q) = mapIn (Equiv.sumSumSumComm _ _ _ _) hs
      (next (f.tensor f') (g.tensor g') (onLeft f f' q)) := by
    rintro (_ | ⟨_, _⟩)
    · exact (k1 _).trans (congrArg _ (congrArg _ (tensor_inl _ _ _).symm))
    · rfl
  have k4 : ∀ q, onRight (f.comp g) (f'.comp g') (next f' g' q) =
      mapIn (Equiv.sumSumSumComm _ _ _ _) hs
        (next (f.tensor f') (g.tensor g') (onRight f f' q)) := by
    rintro (_ | ⟨_, _⟩)
    · exact (k2 _).trans (congrArg _ (congrArg _ (tensor_inr _ _ _).symm))
    · rfl
  refine ⟨Equiv.sumSumSumComm _ _ _ _, hs, add_add_add_comm _ _ _ _, ?_⟩
  rintro ((x | x) | ⟨(n | n) | (n | n), p⟩)
  · exact ((tensor_inl _ _ _).trans (congrArg _ (comp_inl _ _ _))).trans ((k3 _).trans
      (congrArg _ ((comp_inl _ _ _).trans (congrArg _ (tensor_inl _ _ _))).symm))
  · exact ((tensor_inr _ _ _).trans (congrArg _ (comp_inl _ _ _))).trans ((k4 _).trans
      (congrArg _ ((comp_inl _ _ _).trans (congrArg _ (tensor_inr _ _ _))).symm))
  · exact ((tensor_left _ _ _ _).trans (congrArg _ (comp_left _ _ _ _))).trans ((k3 _).trans
      (congrArg _ ((comp_left _ _ _ _).trans (congrArg _ (tensor_left _ _ _ _))).symm))
  · exact ((tensor_right _ _ _ _).trans (congrArg _ (comp_left _ _ _ _))).trans ((k4 _).trans
      (congrArg _ ((comp_left _ _ _ _).trans (congrArg _ (tensor_right _ _ _ _))).symm))
  · exact ((tensor_left _ _ _ _).trans (congrArg _ (comp_right _ _ _ _))).trans ((k1 _).trans
      (congrArg _ ((comp_right _ _ _ _).trans (congrArg _ (tensor_left _ _ _ _))).symm))
  · exact ((tensor_right _ _ _ _).trans (congrArg _ (comp_right _ _ _ _))).trans ((k2 _).trans
      (congrArg _ ((comp_right _ _ _ _).trans (congrArg _ (tensor_right _ _ _ _))).symm))

theorem comp_sym_inl (s : Sym X Y) (g : Diagram S Y Z) (x : X.Wire) :
    ((ofSym s).comp g).wire (.inl x) = last (ofSym s) g (g.wire (.inl (s.perm x))) :=
  comp_inl _ _ _

/-- The boxes of `f` before a structural term, or after another. -/
def around (N : Type) : N ⊕ Empty ≃ Empty ⊕ N := Equiv.sumComm _ _

theorem assoc_natural (f : Diagram S X Y) (g : Diagram S X' Y') (h : Diagram S X'' Y'') :
    Iso (((f.tensor g).tensor h).comp (ofSym (.assoc Y Y' Y'')))
      ((ofSym (.assoc X X' X'')).comp (f.tensor (g.tensor h))) := by
  let σ : ((f.N ⊕ g.N) ⊕ h.N) ⊕ Empty ≃ Empty ⊕ (f.N ⊕ (g.N ⊕ h.N)) :=
    (around _).trans (Equiv.sumCongr (.refl _) (Equiv.sumAssoc _ _ _))
  have hs : ∀ n, (((f.tensor g).tensor h).comp (ofSym (.assoc Y Y' Y''))).box n =
      ((ofSym (.assoc X X' X'')).comp (f.tensor (g.tensor h))).box (σ n) := by
    rintro (((_ | _) | _) | ⟨⟩) <;> rfl
  let L := last (ofSym (.assoc X X' X'')) (f.tensor (g.tensor h))
  let R := next ((f.tensor g).tensor h) (ofSym (.assoc Y Y' Y''))
  have k1 : ∀ q, L (onLeft f (g.tensor h) q) =
      mapIn σ hs (R (onLeft (f.tensor g) h (onLeft f g q))) := by rintro (_ | ⟨_, _⟩) <;> rfl
  have k2 : ∀ q, L (onRight f (g.tensor h) (onLeft g h q)) =
      mapIn σ hs (R (onLeft (f.tensor g) h (onRight f g q))) := by rintro (_ | ⟨_, _⟩) <;> rfl
  have k3 : ∀ q, L (onRight f (g.tensor h) (onRight g h q)) =
      mapIn σ hs (R (onRight (f.tensor g) h q)) := by rintro (_ | ⟨_, _⟩) <;> rfl
  refine ⟨σ, hs, (by simp only [comp, tensor, ofPerm]; abel), ?_⟩
  rintro (((x | x) | x) | ⟨((n | n) | n) | n, p⟩)
  · exact ((comp_sym_inl _ _ _).trans (congrArg L (tensor_inl _ _ _))).trans ((k1 _).trans (congrArg _
      ((comp_inl _ _ _).trans (congrArg R ((tensor_inl _ _ _).trans
        (congrArg _ (tensor_inl _ _ _))))).symm))
  · exact ((comp_sym_inl _ _ _).trans (congrArg L ((tensor_inr _ _ _).trans
      (congrArg _ (tensor_inl _ _ _))))).trans ((k2 _).trans (congrArg _
      ((comp_inl _ _ _).trans (congrArg R ((tensor_inl _ _ _).trans
        (congrArg _ (tensor_inr _ _ _))))).symm))
  · exact ((comp_sym_inl _ _ _).trans (congrArg L ((tensor_inr _ _ _).trans
      (congrArg _ (tensor_inr _ _ _))))).trans ((k3 _).trans (congrArg _
      ((comp_inl _ _ _).trans (congrArg R (tensor_inr _ _ _))).symm))
  · exact ((comp_right _ _ _ _).trans (congrArg L (tensor_left _ _ _ _))).trans ((k1 _).trans
      (congrArg _ ((comp_left _ _ _ _).trans (congrArg R ((tensor_left _ _ _ _).trans
        (congrArg _ (tensor_left _ _ _ _))))).symm))
  · exact ((comp_right _ _ _ _).trans (congrArg L ((tensor_right _ _ _ _).trans
      (congrArg _ (tensor_left _ _ _ _))))).trans ((k2 _).trans (congrArg _
      ((comp_left _ _ _ _).trans (congrArg R ((tensor_left _ _ _ _).trans
        (congrArg _ (tensor_right _ _ _ _))))).symm))
  · exact ((comp_right _ _ _ _).trans (congrArg L ((tensor_right _ _ _ _).trans
      (congrArg _ (tensor_right _ _ _ _))))).trans ((k3 _).trans (congrArg _
      ((comp_left _ _ _ _).trans (congrArg R (tensor_right _ _ _ _))).symm))
  · exact n.elim

theorem braid_natural (f : Diagram S X Y) (g : Diagram S X' Y') :
    Iso ((f.tensor g).comp (ofSym (.braid Y Y'))) ((ofSym (.braid X X')).comp (g.tensor f)) := by
  let σ : (f.N ⊕ g.N) ⊕ Empty ≃ Empty ⊕ (g.N ⊕ f.N) :=
    (around _).trans (Equiv.sumCongr (.refl _) (Equiv.sumComm _ _))
  have hs : ∀ n, ((f.tensor g).comp (ofSym (.braid Y Y'))).box n =
      ((ofSym (.braid X X')).comp (g.tensor f)).box (σ n) := by
    rintro ((_ | _) | ⟨⟩) <;> rfl
  let L := last (ofSym (.braid X X')) (g.tensor f)
  let R := next (f.tensor g) (ofSym (.braid Y Y'))
  have k1 : ∀ q, L (onRight g f q) = mapIn σ hs (R (onLeft f g q)) := by
    rintro (_ | ⟨_, _⟩) <;> rfl
  have k2 : ∀ q, L (onLeft g f q) = mapIn σ hs (R (onRight f g q)) := by
    rintro (_ | ⟨_, _⟩) <;> rfl
  refine ⟨σ, hs, (by simp only [comp, tensor, ofPerm]; abel), ?_⟩
  rintro ((x | x) | ⟨(n | n) | n, p⟩)
  · exact ((comp_sym_inl _ _ _).trans (congrArg L (tensor_inr _ _ _))).trans ((k1 _).trans (congrArg _
      ((comp_inl _ _ _).trans (congrArg R (tensor_inl _ _ _))).symm))
  · exact ((comp_sym_inl _ _ _).trans (congrArg L (tensor_inl _ _ _))).trans ((k2 _).trans (congrArg _
      ((comp_inl _ _ _).trans (congrArg R (tensor_inr _ _ _))).symm))
  · exact ((comp_right _ _ _ _).trans (congrArg L (tensor_right _ _ _ _))).trans ((k1 _).trans
      (congrArg _ ((comp_left _ _ _ _).trans (congrArg R (tensor_left _ _ _ _))).symm))
  · exact ((comp_right _ _ _ _).trans (congrArg L (tensor_left _ _ _ _))).trans ((k2 _).trans
      (congrArg _ ((comp_left _ _ _ _).trans (congrArg R (tensor_right _ _ _ _))).symm))
  · exact n.elim

theorem leftUnitor_natural (f : Diagram S X Y) :
    Iso (((ofSym (.id .unit)).tensor f).comp (ofSym (.leftUnitor Y)))
      ((ofSym (.leftUnitor X)).comp f) := by
  let σ : (Empty ⊕ f.N) ⊕ Empty ≃ Empty ⊕ f.N := Equiv.sumEmpty _ _
  have hs : ∀ n, (((ofSym (.id .unit)).tensor f).comp (ofSym (.leftUnitor Y))).box n =
      ((ofSym (.leftUnitor X)).comp f).box (σ n) := by
    rintro ((n | _) | n) <;> first | rfl | exact n.elim
  let L := last (ofSym (.leftUnitor X)) f
  let R := next ((ofSym (.id .unit)).tensor f) (ofSym (.leftUnitor Y))
  have k : ∀ q, L q = mapIn σ hs (R (onRight (ofSym (.id .unit)) f q)) := by
    rintro (_ | ⟨_, _⟩) <;> rfl
  refine ⟨σ, hs, (by simp only [comp, tensor, ofPerm]; abel), ?_⟩
  rintro ((x | x) | ⟨(n | n) | n, p⟩)
  · exact x.elim
  · exact (comp_sym_inl _ _ _).trans ((k _).trans (congrArg _
      ((comp_inl _ _ _).trans (congrArg R (tensor_inr _ _ _))).symm))
  · exact n.elim
  · exact (comp_right _ _ _ _).trans ((k _).trans (congrArg _
      ((comp_left _ _ _ _).trans (congrArg R (tensor_right _ _ _ _))).symm))
  · exact n.elim

theorem rightUnitor_natural (f : Diagram S X Y) :
    Iso ((f.tensor (ofSym (.id .unit))).comp (ofSym (.rightUnitor Y)))
      ((ofSym (.rightUnitor X)).comp f) := by
  let σ : (f.N ⊕ Empty) ⊕ Empty ≃ Empty ⊕ f.N := (Equiv.sumEmpty _ _).trans (around _)
  have hs : ∀ n, ((f.tensor (ofSym (.id .unit))).comp (ofSym (.rightUnitor Y))).box n =
      ((ofSym (.rightUnitor X)).comp f).box (σ n) := by
    rintro ((_ | n) | n) <;> first | rfl | exact n.elim
  let L := last (ofSym (.rightUnitor X)) f
  let R := next (f.tensor (ofSym (.id .unit))) (ofSym (.rightUnitor Y))
  have k : ∀ q, L q = mapIn σ hs (R (onLeft f (ofSym (.id .unit)) q)) := by
    rintro (_ | ⟨_, _⟩) <;> rfl
  refine ⟨σ, hs, (by simp only [comp, tensor, ofPerm]; abel), ?_⟩
  rintro ((x | x) | ⟨(n | n) | n, p⟩)
  · exact (comp_sym_inl _ _ _).trans ((k _).trans (congrArg _
      ((comp_inl _ _ _).trans (congrArg R (tensor_inl _ _ _))).symm))
  · exact x.elim
  · exact (comp_right _ _ _ _).trans ((k _).trans (congrArg _
      ((comp_left _ _ _ _).trans (congrArg R (tensor_left _ _ _ _))).symm))
  · exact n.elim
  · exact n.elim

/-- Diagrams with no box are isomorphic when they join the same ends. -/
theorem iso_of_isEmpty {d e : Diagram S X Y} (hd : IsEmpty d.N) (he : IsEmpty e.N)
    (hl : d.loops = e.loops)
    (h : ∀ x y, d.wire (.inl x) = .inl y → e.wire (.inl x) = .inl y) : Iso d e := by
  refine ⟨Equiv.equivOfIsEmpty _ _, fun n => isEmptyElim n, hl, ?_⟩
  rintro (x | ⟨n, _⟩)
  · rcases hq : d.wire (.inl x) with y | ⟨n, _⟩
    · exact h x y hq
    · exact (hd.false n).elim
  · exact (hd.false n).elim

/-- The structural terms compose and tensor as their permutations. -/
theorem ofSym_comp (f : Sym X Y) (g : Sym Y Z) :
    Iso ((ofSym f).comp (ofSym g)) (ofSym (S := S) (.comp f g)) :=
  iso_of_isEmpty (inferInstanceAs (IsEmpty (Empty ⊕ Empty))) (inferInstanceAs (IsEmpty Empty))
    (add_zero _) fun x y h => by
      rw [comp_sym_inl] at h
      exact congrArg Sum.inl (Sum.inl_injective (h : Sum.inl (g.perm (f.perm x)) = Sum.inl y))

theorem ofSym_tensor (f : Sym X Y) (g : Sym X' Y') : Iso ((ofSym f).tensor (ofSym g))
    (ofSym (S := S) (.comp (.whiskerRight f X') (.whiskerLeft Y g))) :=
  iso_of_isEmpty (inferInstanceAs (IsEmpty (Empty ⊕ Empty))) (inferInstanceAs (IsEmpty Empty))
    (add_zero _) (by
      rintro (x | x) y h
      · rw [tensor_inl] at h
        exact congrArg Sum.inl (Sum.inl_injective (h : Sum.inl (.inl (f.perm x)) = Sum.inl y))
      · rw [tensor_inr] at h
        exact congrArg Sum.inl (Sum.inl_injective (h : Sum.inl (.inr (g.perm x)) = Sum.inl y)))

theorem ofSym_congr {f g : Sym X Y} (h : f.perm = g.perm) : Iso (S := S) (ofSym f) (ofSym g) :=
  iso_of_isEmpty (inferInstanceAs (IsEmpty Empty)) (inferInstanceAs (IsEmpty Empty)) rfl
    fun x _ hy => (congrArg Sum.inl (congrFun (congrArg _ h) x)).symm.trans hy

/-! ### The trace -/

/-- Follow the trace of `f` through what `f'` does before and after it. -/
theorem trace_follow {f : Diagram S (.tensor A X) (.tensor B X)}
    {f' : Diagram S (.tensor A' X) (.tensor B' X)}
    (pre : A'.Wire ⊕ Out S f'.box → (A.Wire ⊕ Out S f.box) ⊕ (B'.Wire ⊕ In S f'.box))
    (post : B.Wire ⊕ In S f.box → B'.Wire ⊕ In S f'.box)
    (h : ∀ p, f'.toTrace (.inl p) =
      Sum.elim (fun q => Sum.map post id (f.toTrace (.inl q))) .inl (pre p))
    (k : ∀ x, f'.toTrace (.inr x) = Sum.map post id (f.toTrace (.inr x))) :
    (∀ p, (f'.trace X).wire p = Sum.elim (fun q => post ((f.trace X).wire q)) id (pre p)) ∧
    Wiring.loops X f'.toTrace = Wiring.loops X f.toTrace :=
  trace_along X pre post h k

theorem trace_congr {f f' : Diagram S (.tensor A X) (.tensor B X)} (h : Iso f f') :
    Iso (f.trace X) (f'.trace X) := by
  obtain ⟨σ, h, l, w⟩ := h
  have k : ∀ n, f'.box n = f.box (σ.symm n) := fun n => by rw [h, σ.apply_symm_apply]
  have w' : ∀ p, f'.wire p = mapIn σ h (f.wire (mapOut σ.symm k p)) := fun p => by
    rw [← w, mapOut_symm]
  have key : ∀ q, right B.Wire (In S f'.box) X.Wire (mapIn (X := .tensor B X) σ h q) =
      Sum.map (mapIn σ h) id (right B.Wire (In S f.box) X.Wire q) := by
    rintro ((_ | _) | _) <;> rfl
  have H := trace_follow (f := f) (f' := f') (fun p => .inl (mapOut σ.symm k p)) (mapIn σ h)
    (by
      rintro (a | o)
      · exact (congrArg _ (w' (.inl (.inl a)))).trans (key _)
      · exact (congrArg _ (w' (.inr o))).trans (key _))
    (fun x => (congrArg _ (w' (.inl (.inr x)))).trans (key _))
  refine ⟨σ, h, congrArg₂ (· + ·) l H.2.symm, fun p => (H.1 _).trans ?_⟩
  refine congrArg (fun q => mapIn σ h ((f.trace X).wire q)) ?_
  exact (mapOut_mapOut σ h σ.symm k p).trans (mapOut_id (funext σ.symm_apply_apply) _ p)

theorem tighten (g : Diagram S A' A) (f : Diagram S (.tensor A X) (.tensor B X))
    (h : Diagram S B B') :
    Iso (((g.tensor (ofSym (.id X))).comp (f.comp (h.tensor (ofSym (.id X))))).trace X)
      (g.comp ((f.trace X).comp h)) := by
  let G := g.tensor (ofSym (.id X))
  let H := h.tensor (ofSym (.id X))
  let f' := G.comp (f.comp H)
  let ih : B'.Wire ⊕ In S h.box → B'.Wire ⊕ In S f'.box
    | .inl b => .inl b
    | .inr ⟨n, w⟩ => .inr ⟨.inr (.inr (.inl n)), w⟩
  let post : B.Wire ⊕ In S f.box → B'.Wire ⊕ In S f'.box
    | .inl b => ih (h.wire (.inl b))
    | .inr ⟨n, w⟩ => .inr ⟨.inr (.inl n), w⟩
  let pg : A.Wire ⊕ In S g.box → (A.Wire ⊕ Out S f.box) ⊕ (B'.Wire ⊕ In S f'.box)
    | .inl a => .inl (.inl a)
    | .inr ⟨n, w⟩ => .inr (.inr ⟨.inl (.inl n), w⟩)
  let pre : A'.Wire ⊕ Out S f'.box → (A.Wire ⊕ Out S f.box) ⊕ (B'.Wire ⊕ In S f'.box)
    | .inl a => pg (g.wire (.inl a))
    | .inr ⟨.inl (.inl n), w⟩ => pg (g.wire (.inr ⟨n, w⟩))
    | .inr ⟨.inl (.inr n), _⟩ => n.elim
    | .inr ⟨.inr (.inl n), w⟩ => .inl (.inr ⟨n, w⟩)
    | .inr ⟨.inr (.inr (.inl n)), w⟩ => .inr (ih (h.wire (.inr ⟨n, w⟩)))
    | .inr ⟨.inr (.inr (.inr n)), _⟩ => n.elim
  let R := right B'.Wire (In S f'.box) X.Wire
  have k0 : ∀ r, R (last G (f.comp H) (last f H (onLeft h (ofSym (.id X)) r))) = .inl (ih r) := by
    rintro (_ | ⟨_, _⟩) <;> rfl
  have k1 : ∀ q, R (last G (f.comp H) (next f H q)) =
      Sum.map post id (right B.Wire (In S f.box) X.Wire q) := by
    rintro ((b | x) | ⟨_, _⟩)
    · exact (congrArg (fun r => R (last G (f.comp H) (last f H r))) (tensor_inl _ _ _)).trans (k0 _)
    · exact congrArg (fun r => R (last G (f.comp H) (last f H r))) (tensor_inr h (ofSym (.id X)) x)
    · rfl
  have k2 : ∀ q, R (next G (f.comp H) (onLeft g (ofSym (.id X)) q)) =
      Sum.elim (fun q => Sum.map post id (f.toTrace (.inl q))) .inl (pg q) := by
    rintro (a | ⟨_, _⟩)
    · exact (congrArg (fun r => R (last G (f.comp H) r)) (comp_inl _ _ _)).trans (k1 _)
    · rfl
  have T := trace_follow (f := f) (f' := f') pre post
    (by
      rintro (a | ⟨(n | n) | (n | (n | n)), w⟩)
      · exact (congrArg R ((comp_inl _ _ _).trans (congrArg _ (tensor_inl _ _ _)))).trans (k2 _)
      · exact (congrArg R ((comp_left _ _ _ _).trans (congrArg _ (tensor_left _ _ _ _)))).trans (k2 _)
      · exact n.elim
      · exact (congrArg R ((comp_right _ _ _ _).trans (congrArg _ (comp_left _ _ _ _)))).trans (k1 _)
      · exact (congrArg R ((comp_right _ _ _ _).trans (congrArg _ ((comp_right _ _ _ _).trans
          (congrArg _ (tensor_left _ _ _ _)))))).trans (k0 _)
      · exact n.elim)
    (fun x => (congrArg R ((comp_inl G (f.comp H) (Sum.inr x)).trans
      ((congrArg (next G (f.comp H)) (tensor_inr g (ofSym (.id X)) x)).trans
        (congrArg (last G (f.comp H)) (comp_inl f H (Sum.inr x)))))).trans (k1 _))
  let σ : (g.N ⊕ Empty) ⊕ (f.N ⊕ (h.N ⊕ Empty)) ≃ g.N ⊕ (f.N ⊕ h.N) :=
    Equiv.sumCongr (Equiv.sumEmpty _ _) (Equiv.sumCongr (.refl _) (Equiv.sumEmpty _ _))
  have hs : ∀ n, (f'.trace X).box n = (g.comp ((f.trace X).comp h)).box (σ n) := by
    rintro ((_ | n) | (_ | (_ | n))) <;> first | rfl | exact n.elim
  let L := last g ((f.trace X).comp h)
  have m1 : ∀ r, L (last (f.trace X) h r) = mapIn σ hs (ih r) := by rintro (_ | ⟨_, _⟩) <;> rfl
  have m2 : ∀ q, L (next (f.trace X) h q) = mapIn σ hs (post q) := by
    rintro (_ | ⟨_, _⟩)
    · exact m1 _
    · rfl
  have m3 : ∀ q, next g ((f.trace X).comp h) q =
      mapIn σ hs (Sum.elim (fun q => post ((f.trace X).wire q)) id (pg q)) := by
    rintro (_ | ⟨_, _⟩)
    · exact (congrArg L (comp_inl _ _ _)).trans (m2 _)
    · rfl
  refine ⟨σ, hs, ?_, ?_⟩
  · change (g.loops + 0 + (f.loops + (h.loops + 0))) + Wiring.loops X f'.toTrace =
      g.loops + ((f.loops + Wiring.loops X f.toTrace) + h.loops)
    rw [T.2]; abel
  · rintro (a | ⟨(n | n) | (n | (n | n)), w⟩)
    · exact (comp_inl _ _ _).trans ((m3 _).trans (congrArg _ (T.1 (.inl a)).symm))
    · exact (comp_left _ _ _ _).trans ((m3 _).trans (congrArg _ (T.1 (.inr ⟨.inl (.inl n), w⟩)).symm))
    · exact n.elim
    · exact ((comp_right _ _ _ _).trans (congrArg L (comp_left _ _ _ _))).trans ((m2 _).trans
        (congrArg _ (T.1 (.inr ⟨.inr (.inl n), w⟩)).symm))
    · exact ((comp_right _ _ _ _).trans (congrArg L (comp_right _ _ _ _))).trans ((m1 _).trans
        (congrArg _ (T.1 (.inr ⟨.inr (.inr (.inl n)), w⟩)).symm))
    · exact n.elim

theorem strength (g : Diagram S C D) (f : Diagram S (.tensor A X) (.tensor B X)) :
    Iso (((ofSym (.assoc C A X)).comp ((g.tensor f).comp (ofSym (.assocInv D B X)))).trace X)
      (g.tensor (f.trace X)) := by
  let J : Diagram S _ _ := ofSym (.assoc C A X)
  let K : Diagram S _ _ := ofSym (.assocInv D B X)
  let f' := J.comp ((g.tensor f).comp K)
  let ig : D.Wire ⊕ In S g.box → (Obj.tensor D B).Wire ⊕ In S f'.box
    | .inl d => .inl (.inl d)
    | .inr ⟨n, w⟩ => .inr ⟨.inr (.inl (.inl n)), w⟩
  let post : B.Wire ⊕ In S f.box → (Obj.tensor D B).Wire ⊕ In S f'.box
    | .inl b => .inl (.inr b)
    | .inr ⟨n, w⟩ => .inr ⟨.inr (.inl (.inr n)), w⟩
  let pre : (Obj.tensor C A).Wire ⊕ Out S f'.box →
      (A.Wire ⊕ Out S f.box) ⊕ ((Obj.tensor D B).Wire ⊕ In S f'.box)
    | .inl (.inl c) => .inr (ig (g.wire (.inl c)))
    | .inl (.inr a) => .inl (.inl a)
    | .inr ⟨.inl n, _⟩ => n.elim
    | .inr ⟨.inr (.inl (.inl n)), w⟩ => .inr (ig (g.wire (.inr ⟨n, w⟩)))
    | .inr ⟨.inr (.inl (.inr n)), w⟩ => .inl (.inr ⟨n, w⟩)
    | .inr ⟨.inr (.inr n), _⟩ => n.elim
  let R := right (Obj.tensor D B).Wire (In S f'.box) X.Wire
  let M := fun q => R (last J ((g.tensor f).comp K) (next (g.tensor f) K q))
  have k1 : ∀ q, M (onRight g f q) = Sum.map post id (right B.Wire (In S f.box) X.Wire q) := by
    rintro ((_ | _) | ⟨_, _⟩) <;> rfl
  have k2 : ∀ q, M (onLeft g f q) = .inl (ig q) := by rintro (_ | ⟨_, _⟩) <;> rfl
  have T := trace_follow (f := f) (f' := f') pre post
    (by
      rintro ((c | a) | ⟨n | ((n | n) | n), w⟩)
      · exact (congrArg R ((comp_sym_inl _ _ _).trans (congrArg _ ((comp_inl _ _ _).trans
          (congrArg _ (tensor_inl _ _ _)))))).trans (k2 _)
      · exact (congrArg R ((comp_sym_inl _ _ _).trans (congrArg _ ((comp_inl _ _ _).trans
          (congrArg _ (tensor_inr g f (Sum.inl a))))))).trans (k1 _)
      · exact n.elim
      · exact (congrArg R ((comp_right _ _ _ _).trans (congrArg _ ((comp_left _ _ _ _).trans
          (congrArg _ (tensor_left _ _ _ _)))))).trans (k2 _)
      · exact (congrArg R ((comp_right _ _ _ _).trans (congrArg _ ((comp_left _ _ _ _).trans
          (congrArg _ (tensor_right _ _ _ _)))))).trans (k1 _)
      · exact n.elim)
    (fun x => (congrArg R ((comp_sym_inl _ _ _).trans (congrArg _ ((comp_inl _ _ _).trans
          (congrArg _ (tensor_inr g f (Sum.inr x))))))).trans (k1 _))
  let σ : Empty ⊕ ((g.N ⊕ f.N) ⊕ Empty) ≃ g.N ⊕ f.N :=
    (Equiv.emptySum _ _).trans (Equiv.sumEmpty _ _)
  have hs : ∀ n, (f'.trace X).box n = (g.tensor (f.trace X)).box (σ n) := by
    rintro (n | ((_ | _) | n)) <;> first | rfl | exact n.elim
  have m1 : ∀ q, onLeft g (f.trace X) q = mapIn σ hs (ig q) := by rintro (_ | ⟨_, _⟩) <;> rfl
  have m2 : ∀ q, onRight g (f.trace X) q = mapIn σ hs (post q) := by rintro (_ | ⟨_, _⟩) <;> rfl
  refine ⟨σ, hs, ?_, ?_⟩
  · change (0 + (g.loops + f.loops + 0)) + Wiring.loops X f'.toTrace =
      g.loops + (f.loops + Wiring.loops X f.toTrace)
    rw [T.2]; abel
  · rintro ((c | a) | ⟨n | ((n | n) | n), w⟩)
    · exact (tensor_inl _ _ _).trans ((m1 _).trans (congrArg _ (T.1 (.inl (.inl c))).symm))
    · exact (tensor_inr _ _ _).trans ((m2 _).trans (congrArg _ (T.1 (.inl (.inr a))).symm))
    · exact n.elim
    · exact (tensor_left _ _ _ _).trans ((m1 _).trans
        (congrArg _ (T.1 (.inr ⟨.inr (.inl (.inl n)), w⟩)).symm))
    · exact (tensor_right _ _ _ _).trans ((m2 _).trans
        (congrArg _ (T.1 (.inr ⟨.inr (.inl (.inr n)), w⟩)).symm))
    · exact n.elim

theorem slide (f : Diagram S (.tensor A X) (.tensor B Y)) (g : Diagram S Y X) :
    Iso ((((ofSym (.id A)).tensor g).comp f).trace Y)
      ((f.comp ((ofSym (.id B)).tensor g)).trace X) := by
  let GA := (ofSym (S := S) (.id A)).tensor g
  let GB := (ofSym (S := S) (.id B)).tensor g
  let f₁ := GA.comp f
  let f₂ := f.comp GB
  let P : (A.Wire ⊕ Out S f.box) ⊕ X.Wire ≃ (B.Wire ⊕ In S f.box) ⊕ Y.Wire :=
    (right A.Wire X.Wire (Out S f.box)).trans (f.wire.trans (right B.Wire (In S f.box) Y.Wire))
  let Q : Out S g.box ⊕ Y.Wire ≃ In S g.box ⊕ X.Wire :=
    (Equiv.sumComm _ _).trans (g.wire.trans (Equiv.sumComm _ _))
  have hP : Labelled (Sum.elim (Sum.elim A.label (Out.label S f.box)) X.label)
      (Sum.elim (Sum.elim B.label (In.label S f.box)) Y.label) P := by
    refine Labelled.trans (m := Sum.elim (Sum.elim A.label X.label) (Out.label S f.box)) ?_
      (Labelled.trans (m := Sum.elim (Sum.elim B.label Y.label) (In.label S f.box)) f.labelled ?_)
    · rintro ((_ | _) | _) <;> rfl
    · rintro ((_ | _) | _) <;> rfl
  have hQ : Labelled (Sum.elim (Out.label S g.box) Y.label) (Sum.elim (In.label S g.box) X.label) Q := by
    refine Labelled.trans (m := Sum.elim Y.label (Out.label S g.box)) ?_
      (Labelled.trans (m := Sum.elim X.label (In.label S g.box)) g.labelled ?_)
    · rintro (_ | _) <;> rfl
    · rintro (_ | _) <;> rfl
  have key := trace_slide X Y P Q hP hQ
  -- `f` then `g`
  let post₂ : (B.Wire ⊕ In S f.box) ⊕ In S g.box → B.Wire ⊕ In S f₂.box
    | .inl (.inl b) => .inl b
    | .inl (.inr ⟨n, w⟩) => .inr ⟨.inl n, w⟩
    | .inr ⟨n, w⟩ => .inr ⟨.inr (.inr n), w⟩
  let pre₂ : A.Wire ⊕ Out S f₂.box → ((A.Wire ⊕ Out S f.box) ⊕ Out S g.box)
    | .inl a => .inl (.inl a)
    | .inr ⟨.inl n, w⟩ => .inl (.inr ⟨n, w⟩)
    | .inr ⟨.inr (.inl n), _⟩ => n.elim
    | .inr ⟨.inr (.inr n), w⟩ => .inr ⟨n, w⟩
  let R₂ := right B.Wire (In S f₂.box) X.Wire
  let j₂ : In S g.box ⊕ X.Wire → ((B.Wire ⊕ In S f.box) ⊕ In S g.box) ⊕ X.Wire :=
    fun r => (Equiv.sumAssoc _ _ _).symm (.inr r)
  let k₂ : (B.Wire ⊕ In S f.box) ⊕ Y.Wire → ((B.Wire ⊕ In S f.box) ⊕ In S g.box) ⊕ X.Wire
    | .inl q => .inl (.inl q)
    | .inr y => j₂ (Q (.inr y))
  have a₂ : ∀ r, R₂ (last f GB (onRight (ofSym (.id B)) g r)) =
      Sum.map post₂ id (j₂ (Equiv.sumComm _ _ r)) := by rintro (_ | ⟨_, _⟩) <;> rfl
  have b₂ : ∀ q, R₂ (next f GB q) = Sum.map post₂ id (k₂ (right B.Wire (In S f.box) Y.Wire q)) := by
    rintro ((b | y) | ⟨_, _⟩)
    · exact congrArg (fun r => R₂ (last f GB r)) (tensor_inl (ofSym (.id B)) g b)
    · exact (congrArg (fun r => R₂ (last f GB r)) (tensor_inr _ _ _)).trans (a₂ _)
    · rfl
  have c₂ : ∀ s, Wiring.slide P Q (Sum.map .inl id s) = k₂ (P s) := by
    have : ∀ q, (Equiv.sumAssoc _ _ _).symm (Sum.map id ((Equiv.sumComm _ _).trans Q)
        (Equiv.sumAssoc _ _ _ (.inl q))) = k₂ q := by rintro (_ | _) <;> rfl
    rintro (_ | _) <;> exact this _
  have T₂ := trace_along X (e := f₂.toTrace) (e' := Wiring.slide P Q) (fun p => .inl (pre₂ p)) post₂
    (by
      rintro (a | ⟨n | (n | n), w⟩)
      · exact (congrArg R₂ (comp_inl _ _ _)).trans ((b₂ _).trans
          (congrArg _ (c₂ (.inl (.inl a))).symm))
      · exact (congrArg R₂ (comp_left _ _ _ _)).trans ((b₂ _).trans
          (congrArg _ (c₂ (.inl (.inr ⟨n, w⟩))).symm))
      · exact n.elim
      · exact (congrArg R₂ ((comp_right _ _ _ _).trans (congrArg _ (tensor_right _ _ _ _)))).trans
          (a₂ _))
    (fun x => (congrArg R₂ (comp_inl _ _ _)).trans ((b₂ _).trans (congrArg _ (c₂ (.inr x)).symm)))
  -- `g` then `f`
  let post₁ : In S g.box ⊕ (B.Wire ⊕ In S f.box) → B.Wire ⊕ In S f₁.box
    | .inl ⟨n, w⟩ => .inr ⟨.inl (.inr n), w⟩
    | .inr (.inl b) => .inl b
    | .inr (.inr ⟨n, w⟩) => .inr ⟨.inr n, w⟩
  let pre₁ : A.Wire ⊕ Out S f₁.box → (Out S g.box ⊕ (A.Wire ⊕ Out S f.box))
    | .inl a => .inr (.inl a)
    | .inr ⟨.inl (.inl n), _⟩ => n.elim
    | .inr ⟨.inl (.inr n), w⟩ => .inl ⟨n, w⟩
    | .inr ⟨.inr n, w⟩ => .inr (.inr ⟨n, w⟩)
  let R₁ := right B.Wire (In S f₁.box) Y.Wire
  let j₁ : (B.Wire ⊕ In S f.box) ⊕ Y.Wire → (In S g.box ⊕ (B.Wire ⊕ In S f.box)) ⊕ Y.Wire :=
    fun r => (Equiv.sumAssoc _ _ _).symm (.inr r)
  let k₁ : In S g.box ⊕ X.Wire → (In S g.box ⊕ (B.Wire ⊕ In S f.box)) ⊕ Y.Wire
    | .inl q => .inl (.inl q)
    | .inr x => j₁ (P (.inr x))
  have a₁ : ∀ q, R₁ (last GA f q) = Sum.map post₁ id (j₁ (right B.Wire (In S f.box) Y.Wire q)) := by
    rintro ((_ | _) | ⟨_, _⟩) <;> rfl
  have b₁ : ∀ r, R₁ (next GA f (onRight (ofSym (.id A)) g r)) =
      Sum.map post₁ id (k₁ (Equiv.sumComm _ _ r)) := by
    rintro (_ | ⟨_, _⟩)
    · exact a₁ _
    · rfl
  have c₁ : ∀ s, Wiring.slide Q P (Sum.map .inl id s) = k₁ (Q s) := by
    have : ∀ q, (Equiv.sumAssoc _ _ _).symm (Sum.map id ((Equiv.sumComm _ _).trans P)
        (Equiv.sumAssoc _ _ _ (.inl q))) = k₁ q := by rintro (_ | _) <;> rfl
    rintro (_ | _) <;> exact this _
  have T₁ := trace_along Y (e := f₁.toTrace) (e' := Wiring.slide Q P) (fun p => .inl (pre₁ p)) post₁
    (by
      rintro (a | ⟨(n | n) | n, w⟩)
      · exact (congrArg R₁ ((comp_inl GA f (Sum.inl a)).trans
          (congrArg (next GA f) (tensor_inl (ofSym (.id A)) g a)))).trans (a₁ _)
      · exact n.elim
      · exact (congrArg R₁ ((comp_left _ _ _ _).trans (congrArg _ (tensor_right _ _ _ _)))).trans
          ((b₁ _).trans (congrArg _ (c₁ (.inl ⟨n, w⟩)).symm))
      · exact (congrArg R₁ (comp_right _ _ _ _)).trans (a₁ _))
    (fun y => (congrArg R₁ ((comp_inl _ _ _).trans (congrArg _ (tensor_inr _ _ _)))).trans
      ((b₁ _).trans (congrArg _ (c₁ (.inr y)).symm)))
  -- the same boxes in the other order
  let σ : (Empty ⊕ g.N) ⊕ f.N ≃ f.N ⊕ (Empty ⊕ g.N) := Equiv.sumComm _ _
  have hs : ∀ n, (f₁.trace Y).box n = (f₂.trace X).box (σ n) := by
    rintro ((⟨⟩ | _) | _) <;> rfl
  have m : ∀ r, post₂ (Equiv.sumComm _ _ r) = mapIn σ hs (post₁ r) := by
    rintro (⟨_, _⟩ | (_ | ⟨_, _⟩)) <;> rfl
  have hp : ∀ p, Equiv.sumComm _ _ (pre₂ (mapOut σ hs p)) = pre₁ p := by
    rintro (_ | ⟨(n | _) | _, _⟩) <;> first | rfl | exact n.elim
  refine ⟨σ, hs, ?_, fun p => ?_⟩
  · change (0 + g.loops + f.loops) + Wiring.loops Y f₁.toTrace =
      (f.loops + (0 + g.loops)) + Wiring.loops X f₂.toTrace
    rw [T₁.2, T₂.2, key.2]; abel
  · refine (T₂.1 _).trans ?_
    refine (congrArg post₂ (Equiv.congr_fun key.1 _)).trans ?_
    refine (m _).trans ?_
    refine congrArg _ ((congrArg (fun q => post₁ (Wiring.trace Y (Wiring.slide Q P) q)) (hp p)).trans
      (T₁.1 p).symm)

theorem trace_tensor (f : Diagram S (.tensor A (.tensor X Y)) (.tensor B (.tensor X Y))) :
    Iso (f.trace (.tensor X Y))
      ((((ofSym (.assoc A X Y)).comp (f.comp (ofSym (.assocInv B X Y)))).trace Y).trace X) := by
  let J : Diagram S _ _ := ofSym (.assoc A X Y)
  let K : Diagram S _ _ := ofSym (.assocInv B X Y)
  let f₃ := J.comp (f.comp K)
  let post : B.Wire ⊕ In S f.box → B.Wire ⊕ In S f₃.box
    | .inl b => .inl b
    | .inr ⟨n, w⟩ => .inr ⟨.inr (.inl n), w⟩
  let post' : (B.Wire ⊕ In S f.box) ⊕ X.Wire → (B.Wire ⊕ X.Wire) ⊕ In S f₃.box :=
    fun q => right _ _ _ (Sum.map post id q)
  let pre : A.Wire ⊕ Out S f₃.box → A.Wire ⊕ Out S f.box
    | .inl a => .inl a
    | .inr ⟨.inl n, _⟩ => n.elim
    | .inr ⟨.inr (.inl n), w⟩ => .inr ⟨n, w⟩
    | .inr ⟨.inr (.inr n), _⟩ => n.elim
  let pre' : (A.Wire ⊕ X.Wire) ⊕ Out S f₃.box → (A.Wire ⊕ Out S f.box) ⊕ X.Wire
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr x) => .inr x
    | .inr o => .inl (pre (.inr o))
  let R := right (B.Wire ⊕ X.Wire) (In S f₃.box) Y.Wire
  have k : ∀ q, R (last J (f.comp K) (next f K q)) = Sum.map post' id
      ((Equiv.sumAssoc _ _ _).symm (right B.Wire (In S f.box) (X.Wire ⊕ Y.Wire) q)) := by
    rintro ((_ | (_ | _)) | ⟨_, _⟩) <;> rfl
  have T := trace_along Y (e := f₃.toTrace) (e' := split f.toTrace) (fun p => .inl (pre' p)) post'
    (by
      rintro ((a | x) | ⟨n | (n | n), w⟩)
      · exact (congrArg R ((comp_sym_inl _ _ _).trans (congrArg _ (comp_inl f K (Sum.inl a))))).trans (k _)
      · exact (congrArg R ((comp_sym_inl _ _ _).trans (congrArg _ (comp_inl f K (Sum.inr (Sum.inl x)))))).trans
          (k _)
      · exact n.elim
      · exact (congrArg R ((comp_right _ _ _ _).trans (congrArg _ (comp_left _ _ _ _)))).trans (k _)
      · exact n.elim)
    (fun y => (congrArg R ((comp_sym_inl _ _ _).trans (congrArg _ (comp_inl f K (Sum.inr (Sum.inr y)))))).trans
      (k _))
  have kr : ∀ q, right B.Wire (In S f₃.box) X.Wire (post' q) = Sum.map post id q := by
    rintro ((_ | ⟨_, _⟩) | _) <;> rfl
  have T' := trace_along X (e := (f₃.trace Y).toTrace) (e' := Wiring.trace Y (split f.toTrace))
    (fun p => .inl (pre p)) post
    (by
      rintro (a | o)
      · exact (congrArg _ (T.1 (.inl (.inl a)))).trans (kr _)
      · exact (congrArg _ (T.1 (.inr o))).trans (kr _))
    (fun x => (congrArg _ (T.1 (.inl (.inr x)))).trans (kr _))
  let σ : f.N ≃ Empty ⊕ (f.N ⊕ Empty) :=
    ((Equiv.emptySum _ _).trans (Equiv.sumEmpty _ _)).symm
  have hs : ∀ n, (f.trace (.tensor X Y)).box n = ((f₃.trace Y).trace X).box (σ n) := fun _ => rfl
  have m : ∀ q, post q = mapIn σ hs q := by rintro (_ | ⟨_, _⟩) <;> rfl
  refine ⟨σ, hs, ?_, ?_⟩
  · change f.loops + (Wiring.loops Y (split f.toTrace) +
        Wiring.loops X (Wiring.trace Y (split f.toTrace))) =
      ((0 + (f.loops + 0)) + Wiring.loops Y f₃.toTrace) + Wiring.loops X (f₃.trace Y).toTrace
    rw [T.2, T'.2]; abel
  · rintro (a | ⟨n, w⟩)
    · exact (T'.1 (.inl a)).trans (m _)
    · exact (T'.1 (.inr ⟨.inr (.inl n), w⟩)).trans (m _)

theorem trace_unit (f : Diagram S (.tensor A .unit) (.tensor B .unit)) :
    Iso (f.trace .unit)
      ((ofSym (.rightUnitorInv A)).comp (f.comp (ofSym (.rightUnitor B)))) := by
  let J : Diagram S _ _ := ofSym (.rightUnitorInv A)
  let K : Diagram S _ _ := ofSym (.rightUnitor B)
  let σ : f.N ≃ Empty ⊕ (f.N ⊕ Empty) :=
    ((Equiv.emptySum _ _).trans (Equiv.sumEmpty _ _)).symm
  have hs : ∀ n, (f.trace .unit).box n = (J.comp (f.comp K)).box (σ n) := fun _ => rfl
  have k : ∀ q, last J (f.comp K) (next f K q) =
      mapIn σ hs (Equiv.sumEmpty _ Empty (right B.Wire (In S f.box) Empty q)) := by
    rintro ((_ | b) | ⟨_, _⟩)
    · rfl
    · exact b.elim
    · rfl
  refine ⟨σ, hs, by change f.loops + 0 = 0 + (f.loops + 0); abel, ?_⟩
  rintro (a | ⟨n, w⟩)
  · exact ((comp_sym_inl _ _ _).trans (congrArg _ (comp_inl f K (Sum.inl a)))).trans (k _)
  · exact ((comp_right _ _ _ _).trans (congrArg _ (comp_left _ _ _ _))).trans (k _)

theorem yank (X : Obj S.Ob) : Iso (S := S) ((ofSym (.braid X X)).trace X) (ofSym (.id X)) := by
  have h := trace_direct X (toTrace (S := S) (ofSym (.braid X X))) fun x => ⟨.inl x, rfl⟩
  refine iso_of_isEmpty (inferInstanceAs (IsEmpty Empty)) (inferInstanceAs (IsEmpty Empty))
    ((zero_add _).trans h.1) fun x y hy => ?_
  exact (h.2 (.inl x) (.inl x) (.inr ⟨x, rfl, rfl⟩)).symm.trans hy

end DisCoLean.Graphical.Diagram

namespace DisCoLean.Graphical

open Diagram

universe u v

/-- **Soundness.** An equation that follows from the axioms of symmetric traced
categories holds of the diagrams, up to isomorphism. -/
theorem Follows.iso {S : Signature.{u, v}} {X Y : Obj S.Ob} {f g : Term S X Y} (h : Follows f g) :
    Iso f.diagram g.diagram := by
  have e3 : IsEmpty (Empty ⊕ (Empty ⊕ Empty)) := inferInstance
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ ih ih' => exact comp_congr ih ih'
  | tensor _ _ ih ih' => exact tensor_congr ih ih'
  | trace _ ih => exact trace_congr ih
  | id_comp => exact Diagram.id_comp _
  | comp_id => exact Diagram.comp_id _
  | comp_assoc => exact Diagram.comp_assoc _ _ _
  | tensor_id => exact (ofSym_tensor (.id _) (.id _)).trans (ofSym_congr (by ext (_ | _) <;> rfl))
  | tensor_comp => exact Diagram.tensor_comp _ _ _ _
  | assoc_inv =>
    exact (ofSym_comp (.assoc _ _ _) (.assocInv _ _ _)).trans (ofSym_congr (Equiv.self_trans_symm _))
  | inv_assoc =>
    exact (ofSym_comp (.assocInv _ _ _) (.assoc _ _ _)).trans (ofSym_congr (Equiv.symm_trans_self _))
  | leftUnitor_inv =>
    exact (ofSym_comp (.leftUnitor _) (.leftUnitorInv _)).trans (ofSym_congr (Equiv.self_trans_symm _))
  | inv_leftUnitor =>
    exact (ofSym_comp (.leftUnitorInv _) (.leftUnitor _)).trans (ofSym_congr (Equiv.symm_trans_self _))
  | rightUnitor_inv =>
    exact (ofSym_comp (.rightUnitor _) (.rightUnitorInv _)).trans (ofSym_congr (Equiv.self_trans_symm _))
  | inv_rightUnitor =>
    exact (ofSym_comp (.rightUnitorInv _) (.rightUnitor _)).trans (ofSym_congr (Equiv.symm_trans_self _))
  | assoc_natural => exact Diagram.assoc_natural _ _ _
  | leftUnitor_natural => exact Diagram.leftUnitor_natural _
  | rightUnitor_natural => exact Diagram.rightUnitor_natural _
  | pentagon W X Y Z =>
    exact ((comp_congr (ofSym_tensor (.assoc W X Y) (.id Z)) ((comp_congr (.refl _)
      (ofSym_tensor (.id W) (.assoc X Y Z))).trans (ofSym_comp _ _))).trans (ofSym_comp _ _)).trans
      ((ofSym_congr (by ext (((_ | _) | _) | _) <;> rfl)).trans (ofSym_comp _ _).symm)
  | triangle X Y =>
    exact ((comp_congr (.refl _) (ofSym_tensor (.id X) (.leftUnitor Y))).trans (ofSym_comp _ _)).trans
      ((ofSym_congr (by ext ((_ | x) | _) <;> first | rfl | exact x.elim)).trans
        (ofSym_tensor (.rightUnitor X) (.id Y)).symm)
  | braid_natural => exact Diagram.braid_natural _ _
  | braid_braid =>
    exact (ofSym_comp (.braid _ _) (.braid _ _)).trans (ofSym_congr (by ext (_ | _) <;> rfl))
  | hexagon X Y Z =>
    exact ((comp_congr (.refl _) (ofSym_comp (.braid X (.tensor Y Z)) (.assoc Y Z X))).trans
      (ofSym_comp _ _)).trans ((ofSym_congr (by ext ((_ | _) | _) <;> rfl)).trans
        ((comp_congr (ofSym_tensor (.braid X Y) (.id Z)) ((comp_congr (.refl _)
          (ofSym_tensor (.id Y) (.braid X Z))).trans (ofSym_comp _ _))).trans (ofSym_comp _ _)).symm)
  | hexagon_inv X Y Z =>
    exact ((comp_congr (.refl _) (ofSym_comp (.braid (.tensor X Y) Z) (.assocInv Z X Y))).trans
      (ofSym_comp _ _)).trans ((ofSym_congr (by ext (_ | (_ | _)) <;> rfl)).trans
        ((comp_congr (ofSym_tensor (.id X) (.braid Y Z)) ((comp_congr (.refl _)
          (ofSym_tensor (.braid X Z) (.id Y))).trans (ofSym_comp _ _))).trans (ofSym_comp _ _)).symm)
  | tighten => exact Diagram.tighten _ _ _
  | slide => exact Diagram.slide _ _
  | trace_unit => exact Diagram.trace_unit _
  | trace_tensor => exact Diagram.trace_tensor _
  | strength => exact Diagram.strength _ _
  | yank => exact Diagram.yank _

end DisCoLean.Graphical
