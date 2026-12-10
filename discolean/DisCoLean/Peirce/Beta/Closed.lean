import DisCoLean.Peirce.Beta.Bend
import DisCoLean.Peirce.Beta.Map

/-!
# Closed diagrams

A closed diagram `c : 0 → 0` is a closed formula: it denotes true or false.
`a.beside c` is a diagram `a : n → m` with `c` on its right, the conjunction of
`a` with `c`, of type `n → m` with no cast. For every theory:

- a closed diagram is between false and true, `Le.empty_le_closed` and
  `Le.scalar`, and below two copies of itself, `Le.closed_le_prod`: the lax
  naturality of `discard` and of `copy` on no wire
- it slides along a diagram, `Equiv.beside_left` and `Equiv.beside_right`, and
  is central, `Equiv.beside_prod`: beside `a` or beside `b` in `a ⊗ b`, by the
  naturality of the symmetry
- it distributes over the four operations of a diagram, `Le.beside_seq_white`,
  `Le.beside_seq_black`, `Le.beside_prod_white` and `Le.beside_prod_black`,
  which are the inductive cases of the deduction theorem
-/

namespace DisCoLean.Peirce.Beta

variable {S : Signature}

namespace Diagram

variable {I : Theory S} {n m k l n' m' k' : ℕ}

/-- `a` beside a closed diagram `c`, the conjunction of `a` with `c`. -/
abbrev beside (a : Diagram S n m) (c : Diagram S 0 0) : Diagram S n m := prod .white a c rfl rfl

/-- False is below a closed diagram. -/
theorem Le.empty_le_closed (c : Diagram S 0 0) : empty .black ≲[I] c := by
  simpa [Region.negative] using (Le.scalar (I := I) c.cut).cut

/-- A closed diagram is below two copies of it. -/
theorem Le.closed_le_prod (c : Diagram S 0 0) : c ≲[I] c.beside c :=
  ((Equiv.seq_id .white c).ge.trans (Le.inequation (Inequation.copy_natural c))).trans
    (Equiv.id_seq .white _).le

theorem Equiv.empty_beside (c : Diagram S 0 0) : (empty .white).beside c ≈[I] c :=
  Equiv.empty_prod .white c rfl rfl

theorem Equiv.beside_empty (a : Diagram S n m) : a.beside (empty .white) ≈[I] a :=
  Equiv.prod_empty .white a

theorem Equiv.beside_beside (a : Diagram S n m) (c d : Diagram S 0 0) :
    (a.beside c).beside d ≈[I] a.beside (c.beside d) :=
  Equiv.prod_assoc .white a c d rfl rfl rfl rfl

theorem Equiv.beside_seq (a : Diagram S n k) (b : Diagram S k m) (c d : Diagram S 0 0) :
    (a.beside c ⨾ b.beside d) ≈[I] (a ⨾ b).beside (c ⨾ d) :=
  Equiv.interchange .white a c b d

/-- The tensor of two closed diagrams is their composition. -/
theorem Equiv.closed_seq (c d : Diagram S 0 0) : (c ⨾ d) ≈[I] c.beside d :=
  ((Equiv.seq .white (Equiv.beside_empty c) (Equiv.empty_beside d)).symm.trans
    (Equiv.beside_seq c (empty .white) (empty .white) d)).trans
    (Equiv.prod .white rfl rfl (Equiv.seq_id .white c) (Equiv.id_seq .white d))

theorem Le.beside {a b : Diagram S n m} {c d : Diagram S 0 0} (hab : a ≲[I] b)
    (hcd : c ≲[I] d) : a.beside c ≲[I] b.beside d := .prod .white rfl rfl hab hcd

theorem Le.beside_le (a : Diagram S n m) (c : Diagram S 0 0) : a.beside c ≲[I] a :=
  (Le.beside (.refl a) (Le.scalar c)).trans (Equiv.beside_empty a).le

theorem Le.le_beside_beside (a : Diagram S n m) (c : Diagram S 0 0) :
    a.beside c ≲[I] (a.beside c).beside c :=
  (Le.beside (.refl a) (Le.closed_le_prod c)).trans (Equiv.beside_beside a c c).ge

/-- A closed diagram slides to the left of a diagram. -/
theorem Equiv.beside_left (a : Diagram S n m) (c : Diagram S 0 0) :
    ((id .white n).beside c ⨾ a) ≈[I] a.beside c :=
  ((Equiv.seq .white (Equiv.refl _) (Equiv.beside_empty a).symm).trans
    (Equiv.beside_seq _ a c _)).trans
    (Equiv.prod .white rfl rfl (Equiv.id_seq .white a) (Equiv.seq_id .white c))

/-- A closed diagram slides to the right of a diagram. -/
theorem Equiv.beside_right (a : Diagram S n m) (c : Diagram S 0 0) :
    (a ⨾ (id .white m).beside c) ≈[I] a.beside c :=
  ((Equiv.seq .white (Equiv.beside_empty a).symm (Equiv.refl _)).trans
    (Equiv.beside_seq a _ _ c)).trans
    (Equiv.prod .white rfl rfl (Equiv.seq_id .white a) (Equiv.id_seq .white c))

/-- A wire is the identity on one wire. -/
theorem Equiv.wire_id : (wire .white : Diagram S 1 1) ≈[I] id .white 1 :=
  (Equiv.empty_prod .white (wire .white) rfl rfl).symm

/-- A closed diagram on the left of a wire is one on its right. -/
theorem Equiv.closed_wire (c : Diagram S 0 0) :
    (c ⊗ wire .white : Diagram S 1 1) ≈[I] (wire .white).beside c :=
  ((Equiv.seq_id .white _).symm.trans (Equiv.seq .white (.refl _) Equiv.wire_id.symm)).trans
    ((Equiv.equation (.swapOne_natural c rfl rfl)).trans
      ((Equiv.seq .white Equiv.wire_id (.refl _)).trans (Equiv.id_seq .white _)))

theorem Equiv.beside_id_prod (c : Diagram S 0 0) (n n' : ℕ) :
    Diagram.prod .white ((id .white n).beside c) (id .white n') rfl rfl
      ≈[I] Diagram.prod .white (id .white n) ((id .white n').beside c) rfl rfl := by
  induction n' with
  | zero =>
    exact (Equiv.prod_empty .white _).trans
      (Equiv.prod .white rfl rfl (.refl _) (Equiv.empty_beside c).symm)
  | succ k ih =>
    have h : Diagram.prod .white ((id .white k).beside c) (wire .white) rfl rfl
        ≈[I] (id .white (k + 1)).beside c :=
      ((Equiv.prod_assoc .white (id .white k) c (wire .white) rfl rfl rfl rfl).trans
        (Equiv.prod .white rfl rfl (.refl _) (Equiv.closed_wire c))).trans
        (Equiv.prod_assoc .white (id .white k) (wire .white) c rfl rfl rfl rfl).symm
    exact ((Equiv.prod_assoc .white _ (id .white k) (wire .white) rfl rfl rfl rfl).symm.trans
      (Equiv.prod .white rfl rfl ih (.refl _))).trans
      ((Equiv.prod_assoc .white (id .white n) _ (wire .white) rfl rfl rfl rfl).trans
        (Equiv.prod .white rfl rfl (.refl _) h))

/-- Closed diagrams are central: one beside `a` is one beside `b` in `a ⊗ b`. -/
theorem Equiv.beside_prod (a : Diagram S n m) (b : Diagram S n' m') (c : Diagram S 0 0) :
    Diagram.prod .white (a.beside c) b rfl rfl ≈[I] Diagram.prod .white a (b.beside c) rfl rfl :=
  ((Equiv.prod .white rfl rfl (Equiv.beside_left a c).symm (Equiv.id_seq .white b).symm).trans
    (Equiv.interchange .white _ _ a b).symm).trans
    ((Equiv.seq .white (Equiv.beside_id_prod c n n') (.refl _)).trans
      ((Equiv.interchange .white _ _ a b).trans
        (Equiv.prod .white rfl rfl (Equiv.id_seq .white a) (Equiv.beside_left b c))))

theorem Le.beside_seq_white (a : Diagram S n k) (b : Diagram S k m) (c : Diagram S 0 0) :
    (a ⨾ b).beside c ≲[I] (a.beside c ⨾ b.beside c) :=
  (Le.beside (.refl _) ((Le.closed_le_prod c).trans (Equiv.closed_seq c c).ge)).trans
    (Equiv.beside_seq a b c c).ge

theorem Le.beside_seq_black (a : Diagram S n k) (b : Diagram S k m) (c : Diagram S 0 0) :
    (a ⨾• b).beside c ≲[I] (a.beside c ⨾• b.beside c) := by
  have h₁ : (a ⨾• b).beside c ≲[I] ((id .white n).beside c ⨾ (a ⨾• b)).beside c :=
    (Le.le_beside_beside _ c).trans (Le.beside (Equiv.beside_left _ c).ge (.refl c))
  have h₂ : ((id .white n).beside c ⨾ (a ⨾• b)).beside c
      ≲[I] (((id .white n).beside c ⨾ a ⨾• b) ⨾ (id .white m).beside c) :=
    (Equiv.beside_right _ c).ge.trans (.seq .white (Le.linear_distributivity _ a b) (.refl _))
  exact (h₁.trans h₂).trans ((Le.linear_distributivity_right _ b _).trans
    (.seq .black (Equiv.beside_left a c).le (Equiv.beside_right b c).le))

theorem Le.beside_prod_white (a : Diagram S n m) (b : Diagram S n' m') (c : Diagram S 0 0) :
    (a ⊗ b).beside c ≲[I] (a.beside c ⊗ b.beside c) :=
  ((Le.le_beside_beside _ c).trans (Le.beside
    ((Equiv.prod_assoc .white a b c rfl rfl rfl rfl).trans
      (Equiv.beside_prod a b c).symm).le (.refl c))).trans
    (Equiv.prod_assoc .white (a.beside c) b c rfl rfl rfl rfl).le

/-- The black tensor under a white one, the negative of the linear strength. -/
theorem Le.tensor_seq_par (x : Diagram S n k) (y : Diagram S n' k') (a : Diagram S k m)
    (b : Diagram S k' m') : ((x ⊗ y) ⨾ (a ⊗• b)) ≲[I] ((x ⨾ a) ⊗• (y ⨾ b)) := by
  simpa [Region.negative] using
    (Le.linear_strength_left (I := I) x.cut a.cut y.cut b.cut).cut

theorem Le.beside_prod_black (a : Diagram S n m) (b : Diagram S n' m') (c : Diagram S 0 0) :
    (a ⊗• b).beside c ≲[I] (a.beside c ⊗• b.beside c) := by
  have h₁ : (id .white (n + n')).beside c ≲[I] ((id .white n).beside c ⊗ (id .white n').beside c) :=
    (Le.beside (Equiv.id_prod .white n n').ge (.refl c)).trans (Le.beside_prod_white _ _ c)
  exact ((Equiv.beside_left _ c).ge.trans (.seq .white h₁ (.refl _))).trans
    ((Le.tensor_seq_par _ _ a b).trans
      (.prod .black rfl rfl (Equiv.beside_left a c).le (Equiv.beside_left b c).le))

end Diagram

end DisCoLean.Peirce.Beta
