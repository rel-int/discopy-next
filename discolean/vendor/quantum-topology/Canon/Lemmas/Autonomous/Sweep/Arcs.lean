/-
No closed wire in the word category of an autonomous signature.
-/
import Canon.Lemmas.Autonomous.WordCatGen

/-!
# Words of cups and caps from the empty list to itself

In the word category of an autonomous signature a cup creates two adjacent strands with winding
numbers `n, n + 1` and a cap removes two adjacent strands with winding numbers `n + 1, n`.  A
closed wire would be a nonempty word of cups and caps from the empty list to itself.  There is
none (`eq_nil_of_isPath_nil`): the winding numbers of the strands reached from the empty list
by cups and caps form a list obtained from the empty list by inserting adjacent pairs
`n, n + 1`, such lists are closed under deleting an adjacent pair `n + 1, n`, and a list
`[n + 1, n]` is not of this kind.
-/

namespace Autonomous

universe u

open WordCat

/-- The lists of integers obtained from the empty list by inserting pairs `n, n + 1` of adjacent
entries. -/
private inductive Ins : List ℤ → Prop
  | nil : Ins []
  | ins (l r : List ℤ) (n : ℤ) : Ins (l ++ r) → Ins (l ++ n :: (n + 1) :: r)

/-- Deleting an adjacent pair `u + 1, u` from a list obtained by insertions of pairs `n, n + 1`
gives such a list. -/
private theorem Ins.delete {L : List ℤ} (h : Ins L) :
    ∀ (l r : List ℤ) (u : ℤ), L = l ++ (u + 1) :: u :: r → Ins (l ++ r) := by
  induction h with
  | nil => intro l r u h; simp at h
  | ins l' r' n h ih =>
    intro l r u e
    rcases List.append_eq_append_iff.1 e with ⟨a, rfl, ha⟩ | ⟨c, rfl, hc⟩
    · match a, ha with
      | [], ha =>
        simp only [List.nil_append, List.cons.injEq] at ha
        omega
      | [m], ha =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at ha
        obtain ⟨rfl, h1, rfl⟩ := ha
        have h2 : n = u := by omega
        subst h2
        simpa using h
      | m :: m' :: a', ha =>
        simp only [List.cons_append, List.cons.injEq] at ha
        obtain ⟨rfl, rfl, rfl⟩ := ha
        have := Ins.ins l' (a' ++ r) n (by simpa using ih (l' ++ a') r u (by simp))
        simpa using this
    · match c, hc with
      | [], hc =>
        simp only [List.nil_append, List.cons.injEq] at hc
        omega
      | [m], hc =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        simpa using h
      | m :: m' :: c', hc =>
        simp only [List.cons_append, List.cons.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        have := Ins.ins (l ++ c') r' n (by simpa using ih l (c' ++ r') u (by simp))
        simpa using this

/-- A list of two entries obtained by insertions of pairs `n, n + 1` is such a pair. -/
private theorem Ins.eq_add_one {L : List ℤ} (h : Ins L) {a b : ℤ} (e : L = [a, b]) :
    b = a + 1 := by
  cases h with
  | nil => simp at e
  | ins l r n h =>
    have hl : l = [] := by
      have := congrArg List.length e
      simp at this
      exact List.length_eq_zero_iff.1 (by omega)
    subst hl
    simp only [List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    rfl

/-- Along a word of cups and caps the numbers of the strands, for a numbering that goes up by
one on dual strands, stay a list obtained by insertions of pairs `n, n + 1`. -/
private theorem ins_of_isPath {T : Sig.{u}} (ν : T.Label → ℤ)
    (hν : ∀ x, ν (T.dual x) = ν x + 1) :
    ∀ (w : List (Slab T)) (X Y : List T.Label),
      (∀ s ∈ w, ∀ f, s.gen ≠ Gen.box f) → IsPath X w Y → Ins (X.map ν) → Ins (Y.map ν)
  | [], X, Y, _, h, hX => by cases h; exact hX
  | s :: w, X, Y, hw, h, hX => by
    obtain ⟨rfl, h2⟩ := h
    refine ins_of_isPath ν hν w _ Y (fun t ht => hw t (List.mem_cons_of_mem _ ht)) h2 ?_
    obtain ⟨l, g, r⟩ := s
    cases g with
    | box f => exact absurd rfl (hw _ List.mem_cons_self f)
    | cup x =>
      have := Ins.ins (l.map ν) (r.map ν) (ν x) (by simpa [Slab.src, Gen.dom] using hX)
      simpa [Slab.tgt, Gen.cod, hν] using this
    | cap x =>
      have := Ins.delete hX (l.map ν) (r.map ν) (ν x) (by simp [Slab.src, Gen.dom, hν])
      simpa [Slab.tgt, Gen.cod] using this

/-- A word of cups and caps from the empty list of strands to itself is empty, when the strands
carry a numbering that goes up by one on dual strands. -/
private theorem eq_nil_of_isPath_nil_aux {T : Sig.{u}} (ν : T.Label → ℤ)
    (hν : ∀ x, ν (T.dual x) = ν x + 1) {w : List (Slab T)}
    (hw : ∀ s ∈ w, ∀ f, s.gen ≠ Gen.box f) (h : IsPath ([] : List T.Label) w []) :
    w = [] := by
  rcases List.eq_nil_or_concat w with rfl | ⟨w', s, rfl⟩
  · rfl
  exfalso
  rw [List.concat_eq_append] at h hw
  obtain ⟨Z, h1, h2⟩ := isPath_append_iff.1 h
  have hZ := ins_of_isPath ν hν w' [] Z (fun t ht => hw t (List.mem_append_left _ ht)) h1 Ins.nil
  obtain ⟨rfl, h3⟩ := h2
  obtain ⟨l, g, r⟩ := s
  have h4 : l ++ (g.cod ++ r) = [] := h3
  simp only [List.append_eq_nil_iff] at h4
  obtain ⟨rfl, hg, rfl⟩ := h4
  cases g with
  | box f => exact hw _ (List.mem_append_right _ (List.mem_singleton_self _)) f rfl
  | cup x => simp [Gen.cod] at hg
  | cap x =>
    have := Ins.eq_add_one hZ (a := ν x + 1) (b := ν x) (by simp [Slab.src, Gen.dom, hν])
    omega

/-- There is no closed wire: a word of cups and caps from the empty list of strands to itself
is empty. -/
theorem eq_nil_of_isPath_nil {S : Signature.{u}} {w : List (Slab S.wordSig)}
    (hw : ∀ s ∈ w, ∀ f, s.gen ≠ Gen.box f) (h : IsPath ([] : List (S.Obj × ℤ)) w []) :
    w = [] :=
  eq_nil_of_isPath_nil_aux (T := S.wordSig) (fun x : S.Obj × ℤ => x.2) (fun _ => rfl) hw h

end Autonomous
