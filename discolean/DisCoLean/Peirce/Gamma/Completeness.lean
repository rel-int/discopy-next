import DisCoLean.Peirce.Gamma.Agreement
import DisCoLean.Peirce.Beta.Completeness

/-!
# K is sound and complete

A diagram of gamma derives another, `Derives d e`, when NPR derives the
translation of the second from that of the first, on individuals and a
world, `restrict`: the calculus of gamma is that of beta, on the wire of the
worlds. It has no law of its own: the laws of the modal logic K with a
constant domain are derived, `distribution`, `necessity_mono`, `barcan`, and
the duality of possibility is an identity of diagrams,
`Diagram.neg_necessity_neg`.

It is sound, `soundness`, and complete, `complete`, for the Kripke models
with a constant domain, by those of NPR, `Beta.soundness` and
`Beta.complete`: the Kripke models are the models of beta of the signature
`S.world`, `Kripke.represents` and `Kripke.represents_ofModel`, and each
reads a diagram as the other reads its translation,
`Represents.eval_translate`. No frame condition is assumed: every relation on
the worlds is an accessibility relation. An agent is an individual, a wire
into a bubble, so the laws hold of every agent.
-/

namespace DisCoLean.Peirce.Gamma

open Beta (Colour)

variable {S : Signature}

/-- A diagram of beta on individuals and a world: its first inputs and its
outputs are individuals, its last input a world. -/
def restrict {n m} (t : Beta.Diagram S.world (n + 1) m) : Beta.Diagram S.world (n + 1) m :=
  .guard (inds n ⊗ isWorld) ⨾ t ⨾ .guard (inds m)

theorem eval_restrict {M : Beta.Model S.world} {n m} (t : Beta.Diagram S.world (n + 1) m)
    (a : List M.X) (v : M.X) (zs : List M.X) (ha : a.length = n) (hz : zs.length = m) :
    M.eval (restrict t) (a ++ [v]) zs
      ↔ (M.eval (inds n) a [] ∧ M.R .world [v] [])
        ∧ M.eval t (a ++ [v]) zs ∧ M.eval (inds m) zs [] := by
  rw [restrict, Beta.Model.eval_comp_guard _ _ _ _ hz,
    Beta.Model.eval_guard_comp _ _ _ _ (by simp [ha]), and_assoc]
  exact and_congr (Beta.Model.eval_tensor_append (inds n) isWorld a [v] [] [] ha rfl) Iff.rfl

/-- The derivations of gamma: NPR derives the translation of the second
diagram from that of the first, on individuals and a world. -/
def Derives {n m} (d e : Diagram S n m) : Prop := restrict d.translate ≲ e.translate

/-- A semantic inclusion of diagrams of gamma, in every Kripke model, is one
of their translations, in every model of beta. -/
theorem entails_iff {n m} (d e : Diagram S n m) :
    d ⊨ e ↔ restrict d.translate ≦ e.translate := by
  constructor
  · intro h M xs ys hx hy hr
    obtain ⟨a, b, rfl, ha, hb⟩ := Beta.Model.exists_append xs hx
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hb
    obtain ⟨⟨hia, hw⟩, ht, hiy⟩ := (eval_restrict _ a u ys ha hy).1 hr
    have rep := Kripke.represents_ofModel M
    obtain ⟨as, rfl⟩ := (rep.eval_inds a ha).1 hia
    obtain ⟨w, rfl⟩ := (rep.world u).1 hw
    obtain ⟨bs, rfl⟩ := (rep.eval_inds ys hy).1 hiy
    have ha' : as.length = n := by simpa using ha
    have hy' : bs.length = m := by simpa using hy
    exact (rep.eval_translate e w as bs ha' hy').2
      (h _ w as bs ha' hy' ((rep.eval_translate d w as bs ha' hy').1 ht))
  · intro h K w xs ys hx hy hd
    have rep := K.represents
    have hx' : (xs.map rep.iD).length = n := by simpa using hx
    have hy' : (ys.map rep.iD).length = m := by simpa using hy
    refine (rep.eval_translate e w xs ys hx hy).1 (h K.model _ _ (by simp [hx]) hy' ?_)
    exact (eval_restrict _ _ _ _ hx' hy').2 ⟨⟨(rep.eval_inds _ hx').2 ⟨xs, rfl⟩,
      (rep.world _).2 ⟨w, rfl⟩⟩, (rep.eval_translate d w xs ys hx hy).2 hd,
      (rep.eval_inds _ hy').2 ⟨ys, rfl⟩⟩

/-- **Soundness**: what gamma derives holds at every world of every Kripke
model. -/
theorem soundness {n m} {d e : Diagram S n m} (h : Derives d e) : d ⊨ e :=
  (entails_iff d e).2 (Beta.soundness h)

/-- **Completeness** of K with a constant domain: every semantic inclusion of
diagrams of gamma is derivable. -/
theorem complete {n m} (d e : Diagram S n m) (h : d ⊨ e) : Derives d e :=
  Beta.complete _ _ ((entails_iff d e).1 h)

/-! ## The laws of K -/

namespace Diagram

/-- The conjunction of two relations, `d & e`: copy, both, merge. -/
def conj {n m} (d e : Diagram S n m) : Diagram S n m :=
  .comp .white (.comp .white (.ofBeta (.copies .white n)) (.tensor .white d e))
    (.ofBeta (.merges .white m))

end Diagram

theorem Kripke.eval_conj {K : Kripke S} {n m} (d e : Diagram S n m) (w : K.W)
    (xs ys : List K.D) (hx : xs.length = n) (hy : ys.length = m) :
    K.eval (d.conj e) w xs ys ↔ K.eval d w xs ys ∧ K.eval e w xs ys := by
  simp only [Diagram.conj, Kripke.eval, Kripke.eval_ofBeta, (Beta.Model.isFun_copies n).2,
    Beta.Model.eval_merges]
  constructor
  · rintro ⟨_, -, ⟨_, -, ⟨-, rfl⟩, hd, he⟩, -, rfl⟩
    rw [List.take_left' hx, List.take_left' hy] at hd
    rw [List.drop_left' hx, List.drop_left' hy] at he
    exact ⟨hd, he⟩
  · rintro ⟨hd, he⟩
    exact ⟨ys ++ ys, by simp [hy], ⟨xs ++ xs, by simp [hx], ⟨hx, rfl⟩,
      by rwa [List.take_left' hx, List.take_left' hy],
      by rwa [List.drop_left' hx, List.drop_left' hy]⟩, hy, rfl⟩

/-- The law K, distribution, `gamma.Model.belief_distribution`: if `a` implies
`b` necessarily and `a` holds necessarily, so does `b`. -/
theorem distribution {n m} (r : S.Rel) (a b : Diagram S n m) :
    Derives ((Diagram.necessity r (a.conj b.neg).neg).conj (.necessity r a))
      (.necessity r b) :=
  complete _ _ fun K w xs ys hx hy h v hv => by
    have hd : (xs.drop (S.agents r)).length = n := by simp; omega
    obtain ⟨h1, h2⟩ := (K.eval_conj _ _ w xs ys hx hy).1 h
    by_contra hb
    exact (Kripke.eval_neg _ v _ ys).1 (h1 v hv) ((K.eval_conj a b.neg v _ ys hd hy).2
      ⟨h2 v hv, (Kripke.eval_neg b v _ ys).2 hb⟩)

/-- A bubble of necessity is monotone, the rule of K: with `distribution`,
every relation gives a normal modal logic. -/
theorem necessity_mono {n m} (r : S.Rel) {d e : Diagram S n m} (h : Derives d e) :
    Derives (.necessity r d) (.necessity r e) :=
  complete _ _ fun K _ xs ys hx hy hd v hv =>
    soundness h K v _ ys (by simp; omega) hy (hd v hv)

/-- A bubble of possibility is monotone. -/
theorem possibility_mono {n m} (r : S.Rel) {d e : Diagram S n m} (h : Derives d e) :
    Derives (.possibility r d) (.possibility r e) :=
  complete _ _ fun K _ xs ys hx hy ⟨v, hv, hd⟩ =>
    ⟨v, hv, soundness h K v _ ys (by simp; omega) hy hd⟩

/-- The Barcan formula and its converse are derived: a bubble of necessity
goes through a universal quantifier both ways. -/
theorem barcan_derives {n} (r : S.Rel) (d : Diagram S n 1) :
    Derives (Diagram.comp .black (.necessity r d) (.gen .black .discard))
        (.necessity r (.comp .black d (.gen .black .discard)))
      ∧ Derives (Diagram.necessity r (.comp .black d (.gen .black .discard)))
        (.comp .black (.necessity r d) (.gen .black .discard)) :=
  ⟨complete _ _ (barcan r d).1, complete _ _ (barcan r d).2⟩

end DisCoLean.Peirce.Gamma
