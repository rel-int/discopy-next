import DisCoLean.Interaction.Lamping
import DisCoLean.Interaction.Net

/-!
# Lamping's rules keep the execution of any net

A rule of `discopy.interaction.lamping` rewrites an active pair inside a net,
i.e. a pair wired to the rest `K` of the net along the auxiliary ports of its
two agents, `Net.plug K (Net.activePair s t i j)`. Each rule keeps the
execution of this net:

* `plug_annihilation`: two agents of the same shape and level give way to
  wires, `Net.wires`, from the auxiliary ports of one to those of the other,
* `plug_commutation`: two agents of different levels give way to the net of
  their copies, `Net.copies`, wired as `discopy.interaction.commute` wires
  them, whose execution is `commuted`, `Net.copies_exec`.
-/

namespace DisCoLean.Interaction

namespace Net

variable (s t : Shape) (i j : Nat)

/-- The agents of an active pair. -/
def pairAgent : Bool → Agent
  | false => ⟨s, i⟩
  | true => ⟨t, j⟩

/-- An agent of shape `s` at the level `i` and one of shape `t` at the level
`j` with their principal ports wired together, their auxiliary ports free. -/
def activePair : Net (s.Port ⊕ t.Port) where
  Node := Bool
  agent := pairAgent s t i j
  wire
    | .inl (.inl p) => .inr ⟨false, some p⟩
    | .inl (.inr q) => .inr ⟨true, some q⟩
    | .inr ⟨false, some p⟩ => .inl (.inl p)
    | .inr ⟨true, some q⟩ => .inl (.inr q)
    | .inr ⟨false, none⟩ => .inr ⟨true, none⟩
    | .inr ⟨true, none⟩ => .inr ⟨false, none⟩

/-- A wire from each auxiliary port of an agent to the same port of another of
its shape. -/
def wires : Net (s.Port ⊕ s.Port) where
  Node := Empty
  agent := Empty.elim
  wire
    | .inl (.inl p) => .inl (.inr p)
    | .inl (.inr p) => .inl (.inl p)
    | .inr ⟨n, _⟩ => n.elim

/-- The agents two agents of different levels commute to: a copy of the second
for each auxiliary port of the first and a copy of the first for each auxiliary
port of the second, each lifted by the other. -/
def copyAgent : s.Port ⊕ t.Port → Agent
  | .inl _ => ⟨t, lift s i j⟩
  | .inr _ => ⟨s, lift t j i⟩

/-- The net two agents of different levels commute to: the principal port of
each copy takes the place of the auxiliary port it is on, and the port `q` of
the copy on `p` is wired to the port `p` of the copy on `q`, as
`discopy.interaction.commute` does. -/
def copies : Net (s.Port ⊕ t.Port) where
  Node := s.Port ⊕ t.Port
  agent := copyAgent s t i j
  wire
    | .inl x => .inr ⟨x, none⟩
    | .inr ⟨x, none⟩ => .inl x
    | .inr ⟨.inl p, some q⟩ => .inr ⟨.inr q, some p⟩
    | .inr ⟨.inr q, some p⟩ => .inr ⟨.inl p, some q⟩

/-- The execution of an active pair goes from the auxiliary ports of each
agent to those of the other as `redex` says. -/
theorem activePair_exec (x y : (s.Port ⊕ t.Port) × Context) :
    (activePair s t i j).exec x y ↔
      (match x with
        | (.inl p, c) =>
          (redex s t i j (p, c)).map fun (q, c') => (.inr q, c')
        | (.inr q, c) =>
          (redex t s j i (q, c)).map fun (p, c') => (.inl p, c')) = some y := by
  obtain ⟨p | q, c⟩ := x
  · refine (runs_next (step := (activePair s t i j).step) (t := ((.inr ⟨false, none⟩ :
      Port _ (activePair s t i j).agent), push s i p c)) rfl).trans ?_
    cases popped : pop t j (push s i p c) with
    | none =>
      have halted : (activePair s t i j).step
          (.inr ⟨false, none⟩, push s i p c) = .inr none := by
        simp [step, activePair, pairAgent, popped]
      simp [runs_halt halted, redex, popped]
    | some found =>
      obtain ⟨q, c'⟩ := found
      have crossed : (activePair s t i j).step
          (.inr ⟨false, none⟩, push s i p c)
          = .inl (.inr ⟨true, some q⟩, c') := by
        simp [step, activePair, pairAgent, popped]
      have halted : (activePair s t i j).step (.inr ⟨true, some q⟩, c')
          = .inr (some (.inr q, c')) := rfl
      rw [runs_next crossed, runs_halt halted]
      simp [redex, popped]
  · refine (runs_next (step := (activePair s t i j).step) (t := ((.inr ⟨true, none⟩ :
      Port _ (activePair s t i j).agent), push t j q c)) rfl).trans ?_
    cases popped : pop s i (push t j q c) with
    | none =>
      have halted : (activePair s t i j).step
          (.inr ⟨true, none⟩, push t j q c) = .inr none := by
        simp [step, activePair, pairAgent, popped]
      simp [runs_halt halted, redex, popped]
    | some found =>
      obtain ⟨p, c'⟩ := found
      have crossed : (activePair s t i j).step
          (.inr ⟨true, none⟩, push t j q c)
          = .inl (.inr ⟨false, some p⟩, c') := by
        simp [step, activePair, pairAgent, popped]
      have halted : (activePair s t i j).step (.inr ⟨false, some p⟩, c')
          = .inr (some (.inl p, c')) := rfl
      rw [runs_next crossed, runs_halt halted]
      simp [redex, popped]

/-- The execution of wires sends a token across with its context. -/
theorem wires_exec (x y : (s.Port ⊕ s.Port) × Context) :
    (wires s).exec x y ↔ some (x.1.swap, x.2) = some y := by
  obtain ⟨p | p, c⟩ := x
  · exact runs_halt rfl
  · exact runs_halt rfl

/-- The execution of the net two agents commute to is `commuted`, from the
auxiliary ports of each to those of the other: a token is popped by one copy,
crosses to another and is pushed by it. -/
theorem copies_exec (x y : (s.Port ⊕ t.Port) × Context) :
    (copies s t i j).exec x y ↔
      (match x with
        | (.inl p, c) =>
          (commuted s t i j (p, c)).map fun (q, c') => (.inr q, c')
        | (.inr q, c) =>
          (commuted t s j i (q, c)).map fun (p, c') => (.inl p, c'))
        = some y := by
  obtain ⟨p | q, c⟩ := x
  · cases popped : pop t (lift s i j) c with
    | none =>
      have halted : (copies s t i j).step (.inl (.inl p), c) = .inr none := by
        simp [step, copies, copyAgent, popped]
      simp [exec, runs_halt halted, commuted, popped]
    | some found =>
      obtain ⟨q, c'⟩ := found
      have opened : (copies s t i j).step (.inl (.inl p), c)
          = .inl (.inr ⟨.inl p, some q⟩, c') := by
        simp [step, copies, copyAgent, popped]
      have crossed : (copies s t i j).step (.inr ⟨.inl p, some q⟩, c')
          = .inl (.inr ⟨.inr q, none⟩, push s (lift t j i) p c') := rfl
      have halted : (copies s t i j).step
          (.inr ⟨.inr q, none⟩, push s (lift t j i) p c')
          = .inr (some (.inr q, push s (lift t j i) p c')) := rfl
      rw [exec, runs_next opened, runs_next crossed, runs_halt halted]
      simp [commuted, popped]
  · cases popped : pop s (lift t j i) c with
    | none =>
      have halted : (copies s t i j).step (.inl (.inr q), c) = .inr none := by
        simp [step, copies, copyAgent, popped]
      simp [exec, runs_halt halted, commuted, popped]
    | some found =>
      obtain ⟨p, c'⟩ := found
      have opened : (copies s t i j).step (.inl (.inr q), c)
          = .inl (.inr ⟨.inr q, some p⟩, c') := by
        simp [step, copies, copyAgent, popped]
      have crossed : (copies s t i j).step (.inr ⟨.inr q, some p⟩, c')
          = .inl (.inr ⟨.inl p, none⟩, push t (lift s i j) q c') := rfl
      have halted : (copies s t i j).step
          (.inr ⟨.inl p, none⟩, push t (lift s i j) q c')
          = .inr (some (.inl p, push t (lift s i j) q c')) := rfl
      rw [exec, runs_next opened, runs_next crossed, runs_halt halted]
      simp [commuted, popped]

/-- An active pair of two agents of the same shape and level has the execution
of wires. -/
theorem activePair_exec_eq_wires : (activePair s s i i).exec = (wires s).exec := by
  funext x y
  refine propext ((activePair_exec s s i i x y).trans
    (Iff.trans ?_ (wires_exec s x y).symm))
  obtain ⟨p | p, c⟩ := x <;> simp [redex, pop_push]

/-- An active pair of two agents of different levels has the execution of the
net of their copies. -/
theorem activePair_exec_eq_copies (h : i ≠ j) :
    (activePair s t i j).exec = (copies s t i j).exec := by
  funext x y
  refine propext ((activePair_exec s t i j x y).trans
    (Iff.trans ?_ (copies_exec s t i j x y).symm))
  obtain ⟨p | q, c⟩ := x
  · simp only [show redex s t i j (p, c) = commuted s t i j (p, c) from
      pop_push_comm s t h p c]
  · simp only [show redex t s j i (q, c) = commuted t s j i (q, c) from
      pop_push_comm t s h.symm q c]

variable {B : Type}

/-- The annihilation of two agents of the same shape and level keeps the
execution of the net they are in. -/
theorem plug_annihilation (K : Net (B ⊕ (s.Port ⊕ s.Port))) :
    K.plug (activePair s s i i) = K.plug (wires s) :=
  plug_congr K (activePair_exec_eq_wires s i)

/-- The commutation of two agents of different levels keeps the execution of
the net they are in. -/
theorem plug_commutation (h : i ≠ j) (K : Net (B ⊕ (s.Port ⊕ t.Port))) :
    K.plug (activePair s t i j) = K.plug (copies s t i j) :=
  plug_congr K (activePair_exec_eq_copies s t i j h)

end Net

end DisCoLean.Interaction
