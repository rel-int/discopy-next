import DisCoLean.Peirce.Beta.Calculus

/-!
# The structural laws in both colours

The equations of `Equation` are stated in white. Their photographic negatives
hold in black and their mirror images on the other side: here each law takes
the colour `r` of its region, so that a proof by cases on a diagram needs one
name. Identities are units on both sides, compositions and tensors are
associative, the empty diagram is the unit of the tensor, the tensor of two
identities is the identity, and the two compositions and tensors interchange.
-/

namespace DisCoLean.Peirce.Beta

variable {S : Signature} {I : Theory S}

namespace Diagram

@[simp] theorem ladj_id (r : Region) (n : ℕ) :
    ladj (id r n : Diagram S n n) = id r.negative n := by simp [ladj]

@[simp] theorem ladj_gen (r : Region) (g : Generator S) :
    ladj (gen r g) = genDagger r.negative g := cut_genDagger r g

@[simp] theorem ladj_genDagger (r : Region) (g : Generator S) :
    ladj (genDagger r g) = gen r.negative g := by simp [ladj]

variable {n m k l : ℕ}

namespace Equiv

theorem seq_assoc (r : Region) (a : Diagram S n k) (b : Diagram S k l) (c : Diagram S l m) :
    Diagram.seq r (Diagram.seq r a b) c ≈[I] Diagram.seq r a (Diagram.seq r b c) := by
  cases r
  · exact equation (.seq_assoc a b c)
  · have h := (equation (I := I) (.seq_assoc a.cut b.cut c.cut)).cut
    simpa [Region.negative] using h

theorem id_seq (r : Region) (c : Diagram S n m) : Diagram.seq r (id r n) c ≈[I] c := by
  cases r
  · exact equation (.id_seq c)
  · have h := (equation (I := I) (.id_seq c.cut)).cut
    simpa [Region.negative] using h

theorem seq_id (r : Region) (c : Diagram S n m) : Diagram.seq r c (id r m) ≈[I] c := by
  have h := (id_seq (I := I) r c.dagger).dagger
  simpa using h

theorem prod_assoc (r : Region) {n₁ m₁ n₂ m₂ n₃ m₃ N M' : ℕ} (a : Diagram S n₁ m₁)
    (b : Diagram S n₂ m₂) (c : Diagram S n₃ m₃) (hn : N = n₁ + n₂ + n₃)
    (hm : M' = m₁ + m₂ + m₃) (hn' : N = n₁ + (n₂ + n₃)) (hm' : M' = m₁ + (m₂ + m₃)) :
    Diagram.prod r (Diagram.prod r a b rfl rfl) c hn hm
      ≈[I] Diagram.prod r a (Diagram.prod r b c rfl rfl) hn' hm' := by
  cases r
  · exact equation (.prod_assoc a b c hn hm hn' hm')
  · have h := (equation (I := I) (.prod_assoc a.cut b.cut c.cut hn hm hn' hm')).cut
    simpa [Region.negative] using h

theorem empty_prod (r : Region) (c : Diagram S n m) (hn : n = 0 + n) (hm : m = 0 + m) :
    Diagram.prod r (gen r .empty) c hn hm ≈[I] c := by
  cases r
  · exact equation (.empty_prod c hn hm)
  · have h := (equation (I := I) (.empty_prod c.cut hn hm)).cut
    simpa [Region.negative] using h

theorem prod_empty (r : Region) (c : Diagram S n m) :
    Diagram.prod r c (gen r .empty) rfl rfl ≈[I] c := by
  cases r
  · exact equation (.prod_empty c)
  · have h := (equation (I := I) (.prod_empty c.cut)).cut
    simpa [Region.negative] using h

theorem interchange (r : Region) {n' k' m' : ℕ} (a : Diagram S n k) (b : Diagram S n' k')
    (c : Diagram S k m) (d : Diagram S k' m') :
    Diagram.seq r (Diagram.prod r a b rfl rfl) (Diagram.prod r c d rfl rfl)
      ≈[I] Diagram.prod r (Diagram.seq r a c) (Diagram.seq r b d) rfl rfl := by
  cases r
  · exact equation (.interchange a b c d)
  · have h := (equation (I := I) (.interchange a.cut b.cut c.cut d.cut)).cut
    simpa [Region.negative] using h

/-- The tensor of two identities is the identity. -/
theorem id_prod (r : Region) (n m : ℕ) :
    Diagram.prod r (id r n) (id r m) rfl rfl ≈[I] (id r (n + m) : Diagram S _ _) := by
  induction m with
  | zero => exact prod_empty r (id r n)
  | succ m ih =>
    exact (prod_assoc r (id r n) (id r m) (gen r .wire) rfl rfl rfl rfl).symm.trans
      (prod r rfl rfl ih (refl _))

end Equiv

namespace Le

/-- The other linear distributivity, the mirror image of the first. -/
theorem linear_distributivity_right (a : Diagram S n k) (b : Diagram S k l)
    (c : Diagram S l m) : ((a ⨾• b) ⨾ c) ≲[I] (a ⨾• (b ⨾ c)) := by
  have h := (inequation (I := I) (.linear_distributivity c.dagger b.dagger a.dagger)).dagger
  simpa using h

theorem linear_distributivity (a : Diagram S n k) (b : Diagram S k l) (c : Diagram S l m) :
    (a ⨾ (b ⨾• c)) ≲[I] ((a ⨾ b) ⨾• c) :=
  inequation (.linear_distributivity a b c)

theorem linear_strength {n' k' m' : ℕ} (a : Diagram S n k) (b : Diagram S k m)
    (c : Diagram S n' k') (d : Diagram S k' m') :
    ((a ⨾• b) ⊗ (c ⨾• d)) ≲[I] ((a ⊗ c) ⨾• (b ⊗• d)) :=
  inequation (.linear_strength a b c d)

/-- The other linear strength, the mirror image of the first. -/
theorem linear_strength_left {n' k' m' : ℕ} (a : Diagram S n k) (b : Diagram S k m)
    (c : Diagram S n' k') (d : Diagram S k' m') :
    ((a ⨾• b) ⊗ (c ⨾• d)) ≲[I] ((a ⊗• c) ⨾• (b ⊗ d)) := by
  have h := (inequation (I := I)
    (.linear_strength b.dagger a.dagger d.dagger c.dagger)).dagger
  simpa using h

end Le

end Diagram

end DisCoLean.Peirce.Beta
