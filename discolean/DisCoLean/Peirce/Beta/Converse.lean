import DisCoLean.Peirce.Beta.NPR

/-!
# A box and its converse: NPR as stated is incomplete

`NPR.lean` ties `converse c R` to `box c R` by `box_unit` alone: each is
linear adjoint to the cut of the other. That does not say the converse is the
mirror image. `twist` reads the converse of a box as a second, unrelated box
and its cut as the cut of that box's converse; every law survives, `twist_derives`,
so a derivation of `box R ≲ converse R` would derive `R ≲ R'` for two
unrelated boxes, which soundness forbids: `not_complete`.
-/

namespace DisCoLean.Peirce.Beta

open Diagram

/-- Two boxes for each box: itself, and one of the opposite type for its
converse. -/
def Signature.double (S : Signature) : Signature where
  Box := S.Box × Bool
  dom := fun R => if R.2 then S.dom R.1 else S.cod R.1
  cod := fun R => if R.2 then S.cod R.1 else S.dom R.1

variable {S : Signature}

/-- A box as itself and its converse as the second box, in white when `b`
and in black otherwise; in the other colour, the converse of the other one. -/
def twist : (b : Bool) → {n m : ℕ} → Diagram S n m → Diagram S.double n m
  | _, _, _, .unit c => .unit c
  | _, _, _, .wire c => .wire c
  | _, _, _, .swap c => .swap c
  | _, _, _, .copy c => .copy c
  | _, _, _, .discard c => .discard c
  | _, _, _, .merge c => .merge c
  | _, _, _, .start c => .start c
  | true, _, _, .box .white R => .box (S := S.double) .white (R, true)
  | true, _, _, .box .black R => .converse (S := S.double) .black (R, false)
  | false, _, _, .box .white R => .converse (S := S.double) .white (R, false)
  | false, _, _, .box .black R => .box (S := S.double) .black (R, true)
  | true, _, _, .converse .white R => .box (S := S.double) .white (R, false)
  | true, _, _, .converse .black R => .converse (S := S.double) .black (R, true)
  | false, _, _, .converse .white R => .converse (S := S.double) .white (R, true)
  | false, _, _, .converse .black R => .box (S := S.double) .black (R, false)
  | b, _, _, .comp c d e => .comp c (twist b d) (twist b e)
  | b, _, _, .tensor c d e => .tensor c (twist b d) (twist b e)

theorem twist_neg (b : Bool) {n m} (d : Diagram S n m) :
    twist b d.neg = (twist (!b) d).neg := by
  induction d with
  | box c R | converse c R => cases b <;> cases c <;> rfl
  | comp c d e ihd ihe | tensor c d e ihd ihe => simp [twist, neg, ihd, ihe]
  | _ => simp [twist, neg]

theorem twist_op (b : Bool) {n m} (d : Diagram S n m) :
    twist b d.op = (twist (!b) d).op := by
  induction d with
  | box c R | converse c R => cases b <;> cases c <;> rfl
  | comp c d e ihd ihe | tensor c d e ihd ihe => simp [twist, op, ihd, ihe]
  | _ => simp [twist, op]

theorem twist_cast (b : Bool) {n m n' m'} (h : n = n') (h' : m = m')
    (d : Diagram S n m) : twist b (d.cast h h') = (twist b d).cast h h' := by
  subst h; subst h'; rfl

@[simp] theorem twist_ids (b : Bool) (c : Colour) (n : ℕ) :
    twist b (ids (S := S) c n) = ids c n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ids, twist, ih]

@[simp] theorem twist_swapLast (b : Bool) (c : Colour) (m : ℕ) :
    twist b (swapLast (S := S) c m) = swapLast c m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [swapLast, twist, ih]

@[simp] theorem twist_swaps (b : Bool) (c : Colour) (n m : ℕ) :
    twist b (swaps (S := S) c n m) = swaps c n m := by
  induction m with
  | zero => simp [swaps, twist_cast]
  | succ m ih => simp [swaps, twist_cast, twist, ih]

@[simp] theorem twist_copies (b : Bool) (c : Colour) (n : ℕ) :
    twist b (copies (S := S) c n) = copies c n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copies, twist_cast, twist, ih]

@[simp] theorem twist_discards (b : Bool) (c : Colour) (n : ℕ) :
    twist b (discards (S := S) c n) = discards c n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [discards, twist, ih]

theorem twist_equation (b : Bool) {n m} {d e : Diagram S n m} (h : Equation d e) :
    Equation (twist b d) (twist b e) := by
  cases h <;> simp only [twist, twist_cast, twist_ids, twist_swaps] <;> constructor

theorem twist_inequation (b : Bool) {n m} {d e : Diagram S n m}
    (h : Inequation d e) : Inequation (twist b d) (twist b e) := by
  cases h with
  | box_unit d =>
    have := Inequation.box_unit (twist b d)
    simpa [twist, twist_neg, twist_op] using this
  | _ => simp only [twist, twist_copies, twist_discards]; constructor!

/-- Every law of NPR survives the twist, in both colours. -/
theorem twist_derives {n m} {d e : Diagram S n m} (h : d ≲ e) :
    ∀ b, twist b d ≲ twist b e := by
  induction h with
  | refl d => exact fun _ => .refl _
  | trans _ _ ih ih' => exact fun b => (ih b).trans (ih' b)
  | equation h => exact fun b => .equation (twist_equation b h)
  | equation_symm h => exact fun b => .equation_symm (twist_equation b h)
  | inequation h => exact fun b => .inequation (twist_inequation b h)
  | comp c _ _ ih ih' => exact fun b => .comp c (ih b) (ih' b)
  | tensor c _ _ ih ih' => exact fun b => .tensor c (ih b) (ih' b)
  | negate _ ih =>
    intro b
    rw [twist_neg, twist_neg]
    exact (ih (!b)).negate

/-- One box of no wire, a proposition `P`. -/
def Signature.prop : Signature := ⟨Unit, fun _ => 0, fun _ => 0⟩

/-- **NPR with a primitive converse is incomplete**: `P` entails its own
converse in every model, and no derivation says so. -/
theorem not_complete :
    ¬ ∀ (S : Signature) {n m : ℕ} (d e : Diagram S n m), d ≦ e → d ≲ e := by
  intro h
  have hd : (box .white () : Diagram Signature.prop 0 0) ≲ converse .white () := by
    refine h _ _ _ fun M xs ys hx hy h' => ?_
    obtain rfl := List.length_eq_zero_iff.1 hx
    obtain rfl := List.length_eq_zero_iff.1 hy
    exact h'
  have := soundness (twist_derives hd true)
    ⟨Unit, fun R _ _ => R.2 = true⟩ [] [] rfl rfl
  simp [twist, Model.eval, Colour.paint] at this

end DisCoLean.Peirce.Beta
