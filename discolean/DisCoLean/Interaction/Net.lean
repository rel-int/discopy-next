import DisCoLean.Interaction.Context

/-!
# Nets and their token machine

A model of `discopy.interaction.Net` and of its `discopy.interaction.Execution`:
agents with a wiring of their ports, and the token machine of the geometry of
interaction. A token leaves a port along its wire with a context. It halts when
it arrives at a free port, an agent pushes its context when it arrives at an
auxiliary port and leaves by the principal one, and pops it when it arrives at
the principal port and leaves by an auxiliary one, or stops there.

The execution of a net is the relation the runs of this machine compute,
from a free port and a context to another, `Net.exec`. Two nets wired
together along a part of their boundaries have the execution of their two
executions traced along it, `Net.plug_iff`, so that the execution of a net
only depends on the execution of each of its parts, `Net.plug_congr`: this is
the functoriality of `Execution` into the `Int` of partial functions.
-/

namespace DisCoLean.Interaction

/-! ## Machines -/

/-- The runs of a deterministic machine: a state goes on to another state, or
halts with an output, or stops with none. `Runs step s o` says the machine
halts with `o` when started on `s`. -/
inductive Runs {S O : Type} (step : S → S ⊕ Option O) : S → O → Prop where
  | halt {s o} : step s = .inr (some o) → Runs step s o
  | next {s t o} : step s = .inl t → Runs step t o → Runs step s o

/-- A machine has one output. -/
theorem Runs.unique {S O : Type} {step : S → S ⊕ Option O} {s : S} {o o' : O}
    (run : Runs step s o) (run' : Runs step s o') : o = o' := by
  induction run with
  | halt h =>
    cases run' with
    | halt h' => simpa [h] using h'
    | next h' _ => simp [h] at h'
  | next h _ ih =>
    cases run' with
    | halt h' => simp [h] at h'
    | next h' run' =>
      cases Sum.inl.inj (h.symm.trans h')
      exact ih run'

/-- The runs of a machine that goes on from `s` to `t` are those from `t`. -/
theorem runs_next {S O : Type} {step : S → S ⊕ Option O} {s t : S} {o : O}
    (h : step s = .inl t) : Runs step s o ↔ Runs step t o := by
  refine ⟨fun run => ?_, .next h⟩
  cases run with
  | halt h' => simp [h] at h'
  | next h' run => cases Sum.inl.inj (h.symm.trans h'); exact run

/-- A machine that halts on `s` has no other run from there. -/
theorem runs_halt {S O : Type} {step : S → S ⊕ Option O} {s : S} {x : Option O}
    {o : O} (h : step s = .inr x) : Runs step s o ↔ x = some o := by
  refine ⟨fun run => ?_, fun eq => .halt (eq ▸ h)⟩
  cases run with
  | halt h' => exact Sum.inr.inj (h.symm.trans h')
  | next h' _ => simp [h] at h'

/-! ## Nets -/

/-- An agent: its shape and its level. -/
structure Agent where
  shape : Shape
  level : Nat

/-- A port of a net with the free ports `B`: a free port, or a port of a node,
`none` being its principal port. -/
abbrev Port (B : Type) {Node : Type} (agent : Node → Agent) :=
  B ⊕ (Σ n : Node, Option (agent n).shape.Port)

/-- A net with the free ports `B`: its nodes, the agent of each, and the port
at the other end of the wire of each port. Nothing below asks the wiring to be
an involution, as that of a net is. -/
structure Net (B : Type) where
  Node : Type
  agent : Node → Agent
  wire : Port B agent → Port B agent

namespace Net

variable {B I : Type}

/-- A step of the token machine: the token leaves the port `p` with the
context `c`. -/
def step (N : Net B) :
    Port B N.agent × Context → (Port B N.agent × Context) ⊕ Option (B × Context)
  | (p, c) =>
    match N.wire p with
    | .inl b => .inr (some (b, c))
    | .inr ⟨n, some q⟩ => .inl (.inr ⟨n, none⟩,
        push (N.agent n).shape (N.agent n).level q c)
    | .inr ⟨n, none⟩ =>
      match pop (N.agent n).shape (N.agent n).level c with
      | some (q, c') => .inl (.inr ⟨n, some q⟩, c')
      | none => .inr none

/-- The execution of a net: a token enters a free port with a context and
exits through another with the context it has there. -/
def exec (N : Net B) (x y : B × Context) : Prop :=
  Runs N.step (.inl x.1, x.2) y

/-- The execution of a net is a partial function. -/
theorem exec_unique {N : Net B} {x y z : B × Context} (h : N.exec x y)
    (h' : N.exec x z) : y = z :=
  Runs.unique h h'

/-! ## Wiring two nets together -/

/-- A step of the token machine of two nets wired together along `I`: the
free ports `inr i` of `K` with the free ports `i` of `M`. A token that arrives
at one of them leaves the other. -/
def plugStep (K : Net (B ⊕ I)) (M : Net I) :
    (Port (B ⊕ I) K.agent ⊕ Port I M.agent) × Context →
      ((Port (B ⊕ I) K.agent ⊕ Port I M.agent) × Context)
        ⊕ Option (B × Context)
  | (.inl p, c) =>
    match K.step (p, c) with
    | .inl (p', c') => .inl (.inl p', c')
    | .inr (some (.inl b, c')) => .inr (some (b, c'))
    | .inr (some (.inr i, c')) => .inl (.inr (.inl i), c')
    | .inr none => .inr none
  | (.inr p, c) =>
    match M.step (p, c) with
    | .inl (p', c') => .inl (.inr p', c')
    | .inr (some (i, c')) => .inl (.inl (.inl (.inr i)), c')
    | .inr none => .inr none

/-- The execution of two nets wired together, from a free port of the first
to another. -/
def plug (K : Net (B ⊕ I)) (M : Net I) (x y : B × Context) : Prop :=
  Runs (plugStep K M) (.inl (.inl (.inl x.1)), x.2) y

/-- The trace along `I` of two executions: a token runs through the first
until it exits by a port of `I`, runs through the second, and starts again
from the port it exits by. -/
inductive Traced (E : (B ⊕ I) × Context → (B ⊕ I) × Context → Prop)
    (F : I × Context → I × Context → Prop) :
    (B ⊕ I) × Context → B × Context → Prop where
  | out {x b c} : E x (.inl b, c) → Traced E F x (b, c)
  | loop {x i c j c' y} : E x (.inr i, c) → F (i, c) (j, c') →
      Traced E F (.inr j, c') y → Traced E F x y

section

variable (K : Net (B ⊕ I)) (M : Net I)

/-- A run of the first net is a part of a run of the two wired together: it
halts where the token exits them both, or goes on in the second net. -/
theorem plug_left {s : Port (B ⊕ I) K.agent × Context}
    {x : (B ⊕ I) × Context} (run : Runs K.step s x) :
    ∀ y, (∀ b c, x = (.inl b, c) → y = (b, c) →
          Runs (plugStep K M) (.inl s.1, s.2) y)
      ∧ (∀ i c, x = (.inr i, c) → Runs (plugStep K M) (.inr (.inl i), c) y →
          Runs (plugStep K M) (.inl s.1, s.2) y) := by
  induction run with
  | halt h =>
    intro y
    constructor
    · rintro b c rfl rfl
      exact .halt (by simp [plugStep, h])
    · rintro i c rfl rest
      exact .next (by simp [plugStep, h]) rest
  | next h _ ih =>
    intro y
    constructor
    · intro b c hx hy
      exact .next (by simp [plugStep, h]) ((ih y).1 b c hx hy)
    · intro i c hx rest
      exact .next (by simp [plugStep, h]) ((ih y).2 i c hx rest)

/-- A run of the second net is a part of a run of the two wired together,
which goes on in the first net from the port the token exits by. -/
theorem plug_right {s : Port I M.agent × Context} {x : I × Context}
    (run : Runs M.step s x) {y : B × Context}
    (rest : Runs (plugStep K M) (.inl (.inl (.inr x.1)), x.2) y) :
    Runs (plugStep K M) (.inr s.1, s.2) y := by
  induction run with
  | halt h => exact .next (by simp [plugStep, h]) rest
  | next h _ ih => exact .next (by simp [plugStep, h]) (ih rest)

/-- The runs of two nets wired together, from a state of the first or of the
second, are runs of each in turn. -/
theorem plug_runs {s} {y : B × Context} (run : Runs (plugStep K M) s y) :
    (∀ p c, s = (.inl p, c) → ∃ x, Runs K.step (p, c) x
      ∧ (x = (.inl y.1, y.2) ∨ ∃ i c' j c'', x = (.inr i, c')
          ∧ M.exec (i, c') (j, c'')
          ∧ Traced K.exec M.exec (.inr j, c'') y))
    ∧ (∀ p c, s = (.inr p, c) → ∃ j c', Runs M.step (p, c) (j, c')
          ∧ Traced K.exec M.exec (.inr j, c') y) := by
  have traced : ∀ i c,
      (∃ x, Runs K.step (.inl i, c) x
        ∧ (x = (.inl y.1, y.2) ∨ ∃ i c' j c'', x = (.inr i, c')
            ∧ M.exec (i, c') (j, c'')
            ∧ Traced K.exec M.exec (.inr j, c'') y)) →
      Traced K.exec M.exec (i, c) y := by
    rintro i c ⟨x, first, rfl | ⟨k, c', j, c'', rfl, second, rest⟩⟩
    · exact .out first
    · exact .loop first second rest
  induction run with
  | @halt s o h =>
    constructor
    · rintro p c rfl
      cases hK : K.step (p, c) with
      | inl next => simp [plugStep, hK] at h
      | inr out =>
        match out, hK with
        | some (.inl b, c'), hK =>
          simp only [plugStep, hK, Sum.inr.injEq, Option.some.injEq] at h
          subst h
          exact ⟨_, .halt hK, .inl rfl⟩
        | some (.inr i, c'), hK => simp [plugStep, hK] at h
        | none, hK => simp [plugStep, hK] at h
    · rintro p c rfl
      cases hM : M.step (p, c) with
      | inl next => simp [plugStep, hM] at h
      | inr out =>
        match out, hM with
        | some (i, c'), hM => simp [plugStep, hM] at h
        | none, hM => simp [plugStep, hM] at h
  | @next s t o h _ ih =>
    constructor
    · rintro p c rfl
      cases hK : K.step (p, c) with
      | inl next =>
        obtain ⟨p', c'⟩ := next
        simp only [plugStep, hK, Sum.inl.injEq] at h
        subst h
        obtain ⟨x, run, after⟩ := (ih traced).1 p' c' rfl
        exact ⟨x, .next hK run, after⟩
      | inr out =>
        match out, hK with
        | some (.inl b, c'), hK => simp [plugStep, hK] at h
        | some (.inr i, c'), hK =>
          simp only [plugStep, hK, Sum.inl.injEq] at h
          subst h
          obtain ⟨j, c'', second, rest⟩ := (ih traced).2 _ _ rfl
          exact ⟨_, .halt hK, .inr ⟨i, c', j, c'', rfl, second, rest⟩⟩
        | none, hK => simp [plugStep, hK] at h
    · rintro p c rfl
      cases hM : M.step (p, c) with
      | inl next =>
        obtain ⟨p', c'⟩ := next
        simp only [plugStep, hM, Sum.inl.injEq] at h
        subst h
        obtain ⟨j, c'', run, rest⟩ := (ih traced).2 p' c' rfl
        exact ⟨j, c'', .next hM run, rest⟩
      | inr out =>
        match out, hM with
        | some (i, c'), hM =>
          simp only [plugStep, hM, Sum.inl.injEq] at h
          subst h
          exact ⟨i, c', .halt hM, traced _ _ ((ih traced).1 _ _ rfl)⟩
        | none, hM => simp [plugStep, hM] at h

/-- The execution of two nets wired together along `I` is the trace along `I`
of their two executions. -/
theorem plug_iff (x y : B × Context) :
    K.plug M x y ↔ Traced K.exec M.exec (.inl x.1, x.2) y := by
  constructor
  · intro run
    obtain ⟨z, first, rfl | ⟨i, c, j, c', rfl, second, rest⟩⟩ :=
      (plug_runs K M run).1 _ _ rfl
    · exact .out first
    · exact .loop first second rest
  · have trace : ∀ z y, Traced K.exec M.exec z y →
        Runs (plugStep K M) (.inl (.inl z.1), z.2) y := by
      intro z y traced
      induction traced with
      | out first => exact (plug_left K M first _).1 _ _ rfl rfl
      | loop first second _ ih =>
        exact (plug_left K M first _).2 _ _ rfl (plug_right K M second ih)
    exact trace _ _

end

/-- A part of a net can be replaced by another with the same execution. -/
theorem plug_congr (K : Net (B ⊕ I)) {M M' : Net I} (h : M.exec = M'.exec) :
    K.plug M = K.plug M' := by
  funext x y
  exact propext (by rw [plug_iff, plug_iff, h])

end Net

end DisCoLean.Interaction
