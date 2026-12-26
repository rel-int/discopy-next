import DisCoLean.Interaction

/-!
# What is proved of Lamping's algorithm

The execution of a sharing graph is the partial function its tokens compute:
a token carries a `Context`, a stack of marks for each level, an agent pushes
the context of a token that enters one of its auxiliary ports and pops that
of one entering its principal port. An active pair is two agents that meet on
their principal ports, and `redex` is its execution, from an auxiliary port
of one to an auxiliary port of the other.

Each rule of `discopy.interaction.lamping` rewrites an active pair to a net
with the same execution: `annihilation` for two agents of the same shape and
level, `commutation` for two of different levels, each rule in both
directions, the pair being symmetric. Two agents of the same level and of
different shapes have no rule, and `stuck` says no token gets through them.
`partial_bijection` is the converse of `annihilation`.

So does every net the pair is in: `net_annihilation` and `net_commutation`,
for the nets of `Net`, their token machine `Net.step` and its execution
`Net.exec`, and a pair wired to the rest of its net by `Net.plug`, whose
execution is the trace of the two, `functoriality`. The net a commutation
gives is that of the copies, whose execution is `commuted`,
`copies_execution`.

What is not proved here: that the readback of the sharing graph of a term is
its beta normal form, which `test/interaction.py` checks on random terms. The
definitions are restated by `rfl`, and `Audit.lean` covers this file. The
Python counterparts are `discopy.interaction.Context`, `Net` and `Execution`:
`discolean/test_oracle.py` compares `push`, `pop` and `lift` with
`Context` and `lift`, and nothing else here is linked to the Python but its
definitions.
-/

namespace DisCoLean.Statements.Interaction

open _root_.DisCoLean.Interaction

/-! ## Definitions -/

/-- A context with one level replaced, with a level added below the level
`i`, those from `i` on going one up, and without its level `i`, those above
going one down. -/
theorem context_def (c : Context) (i : Nat) (level : Level) :
    c.set i level = (fun n => if n = i then level else c n)
    ∧ c.insert i level
        = (fun n => if n < i then c n else if n = i then level else c (n - 1))
    ∧ c.remove i = (fun n => if n < i then c n else c (n + 1)) :=
  ⟨rfl, rfl, rfl⟩

/-- A node, i.e. an abstraction, an application or a fan, pushes the mark of
its name and of the port on its level, a croissant adds an empty level below
its own, and a bracket packs its level and the next into one mark. -/
theorem push_def (name : Name) (i : Nat) (p : Bool) (c : Context) :
    push (.node name) i p c = c.set i (.port name p :: c i)
    ∧ push .croissant i () c = c.insert i []
    ∧ push .bracket i () c
        = (c.remove i).set i [.pair (c i) (c (i + 1))] :=
  ⟨rfl, rfl, rfl⟩

/-- A node pops the mark of its name on top of its level, a croissant
removes its level if it is empty, a bracket unpacks the pair that is alone on
its level, and an eraser stops every token. -/
theorem pop_def (name : Name) (i : Nat) (c : Context) :
    pop (.node name) i c
        = (popMark name (c i)).map (fun (p, level) => (p, c.set i level))
    ∧ pop .croissant i c
        = (if (c i).isEmpty then some ((), c.remove i) else none)
    ∧ pop .bracket i c
        = (unpair (c i)).map
          (fun (low, high) => ((), (c.set i high).insert i low))
    ∧ pop .eraser i c = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The mark a node pops and the pair a bracket unpacks. -/
theorem popMark_def (name name' : Name) (p : Bool) (level low high : Level) :
    popMark name (.port name' p :: level)
        = (if name' = name then some (p, level) else none)
    ∧ popMark name [] = none
    ∧ popMark name (.pair low high :: level) = none
    ∧ unpair [.pair low high] = some (low, high)
    ∧ unpair [] = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- An agent above a croissant goes one level down when it crosses it, one
above a bracket one level up, and any other keeps its level. -/
theorem lift_def (name : Name) (i j : Nat) :
    lift .croissant i j = (if i < j then j - 1 else j)
    ∧ lift .bracket i j = (if i < j then j + 1 else j)
    ∧ lift (.node name) i j = j
    ∧ lift .eraser i j = j := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [lift, shift]

/-- The execution of an active pair, and of the net it commutes to. -/
theorem redex_def (s t : Shape) (i j : Nat) (p : s.Port) (c : Context) :
    redex s t i j (p, c) = pop t j (push s i p c)
    ∧ commuted s t i j (p, c)
        = (pop t (lift s i j) c).map
          (fun (q, c') => (q, push s (lift t j i) p c')) :=
  ⟨rfl, rfl⟩

/-- A machine goes on from a state, halts with an output or stops with none;
it runs from a state to an output when it gets there in finitely many
steps. -/
theorem runs_def {S O : Type} (step : S → S ⊕ Option O) (s : S) (o : O) :
    Runs step s o ↔ step s = .inr (some o)
      ∨ ∃ t, step s = .inl t ∧ Runs step t o := by
  constructor
  · intro run
    cases run with
    | halt h => exact .inl h
    | next h run => exact .inr ⟨_, h, run⟩
  · rintro (h | ⟨t, h, run⟩)
    · exact .halt h
    · exact .next h run

/-- A step of the token machine: the token leaves a port along its wire; it
halts on a free port, is pushed by the agent of an auxiliary port and leaves
by its principal port, or is popped by that of a principal port and leaves by
an auxiliary one, or stops there. -/
theorem step_def {B : Type} (N : Net B) (p : Port B N.agent) (c : Context) :
    N.step (p, c) = (match N.wire p with
      | .inl b => .inr (some (b, c))
      | .inr ⟨n, some q⟩ => .inl (.inr ⟨n, none⟩,
          push (N.agent n).shape (N.agent n).level q c)
      | .inr ⟨n, none⟩ =>
        match pop (N.agent n).shape (N.agent n).level c with
        | some (q, c') => .inl (.inr ⟨n, some q⟩, c')
        | none => .inr none) :=
  rfl

/-- The execution of a net, from a free port and a context to another, and
that of two nets wired together along `I`. -/
theorem exec_def {B I : Type} (N : Net B) (K : Net (B ⊕ I)) (M : Net I)
    (x y : B × Context) :
    (N.exec x y ↔ Runs N.step (.inl x.1, x.2) y)
    ∧ (K.plug M x y
        ↔ Runs (Net.plugStep K M) (.inl (.inl (.inl x.1)), x.2) y) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- Two nets wired together: a token steps in one of them, and one that
arrives at a free port of `I` of one leaves that of the other. -/
theorem plugStep_def {B I : Type} (K : Net (B ⊕ I)) (M : Net I)
    (p : Port (B ⊕ I) K.agent) (q : Port I M.agent) (c : Context) :
    Net.plugStep K M (.inl p, c) = (match K.step (p, c) with
      | .inl (p', c') => .inl (.inl p', c')
      | .inr (some (.inl b, c')) => .inr (some (b, c'))
      | .inr (some (.inr i, c')) => .inl (.inr (.inl i), c')
      | .inr none => .inr none)
    ∧ Net.plugStep K M (.inr q, c) = (match M.step (q, c) with
      | .inl (p', c') => .inl (.inr p', c')
      | .inr (some (i, c')) => .inl (.inl (.inl (.inr i)), c')
      | .inr none => .inr none) :=
  ⟨rfl, rfl⟩

/-- An active pair: an agent of each shape and level, their principal ports
wired together and their auxiliary ports free. -/
theorem activePair_def (s t : Shape) (i j : Nat) (p : s.Port) (q : t.Port) :
    let N := Net.activePair s t i j
    N.Node = Bool ∧ N.agent = Net.pairAgent s t i j
    ∧ Net.pairAgent s t i j false = ⟨s, i⟩
    ∧ Net.pairAgent s t i j true = ⟨t, j⟩
    ∧ N.wire (.inl (.inl p)) = .inr ⟨false, some p⟩
    ∧ N.wire (.inl (.inr q)) = .inr ⟨true, some q⟩
    ∧ N.wire (.inr ⟨false, some p⟩) = .inl (.inl p)
    ∧ N.wire (.inr ⟨true, some q⟩) = .inl (.inr q)
    ∧ N.wire (.inr ⟨false, none⟩) = .inr ⟨true, none⟩
    ∧ N.wire (.inr ⟨true, none⟩) = .inr ⟨false, none⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The wires an annihilation leaves have no node. -/
theorem wires_def (s : Shape) (p : s.Port) :
    (Net.wires s).Node = Empty
    ∧ (Net.wires s).wire (.inl (.inl p)) = .inl (.inr p)
    ∧ (Net.wires s).wire (.inl (.inr p)) = .inl (.inl p) :=
  ⟨rfl, rfl, rfl⟩

/-- The copies a commutation leaves: one of the second agent for each
auxiliary port of the first and one of the first for each auxiliary port of the
second, the principal port of each on the free port it is named after, and the
port `q` of the copy on `p` wired to the port `p` of the copy on `q`. -/
theorem copies_def (s t : Shape) (i j : Nat) (p : s.Port) (q : t.Port)
    (x : s.Port ⊕ t.Port) :
    let N := Net.copies s t i j
    N.Node = (s.Port ⊕ t.Port) ∧ N.agent = Net.copyAgent s t i j
    ∧ Net.copyAgent s t i j (.inl p) = ⟨t, lift s i j⟩
    ∧ Net.copyAgent s t i j (.inr q) = ⟨s, lift t j i⟩
    ∧ N.wire (.inl x) = .inr ⟨x, none⟩
    ∧ N.wire (.inr ⟨x, none⟩) = .inl x
    ∧ N.wire (.inr ⟨.inl p, some q⟩) = .inr ⟨.inr q, some p⟩
    ∧ N.wire (.inr ⟨.inr q, some p⟩) = .inr ⟨.inl p, some q⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The trace along `I` of two executions: the first exits by a free port, or
by a port of `I`, then the second runs and the trace goes on from where it
exits. -/
theorem traced_def {B I : Type}
    (E : (B ⊕ I) × Context → (B ⊕ I) × Context → Prop)
    (F : I × Context → I × Context → Prop)
    (x : (B ⊕ I) × Context) (y : B × Context) :
    Net.Traced E F x y ↔ E x (.inl y.1, y.2)
      ∨ ∃ i c j c', E x (.inr i, c) ∧ F (i, c) (j, c')
        ∧ Net.Traced E F (.inr j, c') y := by
  constructor
  · intro traced
    cases traced with
    | out first => exact .inl first
    | loop first second rest => exact .inr ⟨_, _, _, _, first, second, rest⟩
  · rintro (first | ⟨i, c, j, c', first, second, rest⟩)
    · exact .out first
    · exact .loop first second rest

/-! ## Theorems -/

/-- Two agents of the same shape and level annihilate: every token goes
through the pair by the port it entered, with the context it had. The beta
rule is the case of an abstraction and an application. -/
theorem annihilation (s : Shape) (i : Nat) : redex s s i i = some :=
  funext fun (p, c) => pop_push s i p c

/-- Two agents of different levels commute: the pair and the net of their
copies, each lifted by the other, send every token the same way. -/
theorem commutation (s t : Shape) {i j : Nat} (h : i ≠ j) :
    redex s t i j = commuted s t i j :=
  funext fun (p, c) => pop_push_comm s t h p c

/-- Without croissants and brackets no level changes: two nodes of different
levels commute as they are, e.g. two fans indexed by their level. -/
theorem commutation_nodes (name name' : Name) {i j : Nat} (h : i ≠ j)
    (p : Bool) (c : Context) :
    pop (.node name') j (push (.node name) i p c)
      = (pop (.node name') j c).map
        fun (q, c') => (q, push (.node name) i p c') := by
  have comm := pop_push_comm (.node name) (.node name') h p c
  simpa [lift, shift] using comm

/-- Two agents of the same level and of different shapes stop every token,
and Lamping's algorithm has no rule for them. -/
theorem stuck {s t : Shape} (h : s ≠ t) (i : Nat) :
    redex s t i i = fun _ => none :=
  funext fun (p, c) => pop_push_stuck h i p c

/-- An agent is a partial bijection on contexts: it pushes back what it
popped. -/
theorem partial_bijection {s : Shape} {i : Nat} {p : s.Port}
    {c c' : Context} (popped : pop s i c = some (p, c')) :
    push s i p c' = c :=
  push_pop popped

/-- The execution of a net is a partial function. -/
theorem execution_functional {B : Type} (N : Net B) {x y z : B × Context}
    (h : N.exec x y) (h' : N.exec x z) : y = z :=
  Net.exec_unique h h'

/-- The execution of two nets wired together is the trace of their two
executions: a token runs through the first until it exits by a port of `I`,
through the second, and again from the port it exits by. -/
theorem functoriality {B I : Type} (K : Net (B ⊕ I)) (M : Net I)
    (x y : B × Context) :
    K.plug M x y ↔ Net.Traced K.exec M.exec (.inl x.1, x.2) y :=
  Net.plug_iff K M x y

/-- Two nets with the same execution can stand for one another in any net. -/
theorem replacement {B I : Type} (K : Net (B ⊕ I)) {M M' : Net I}
    (h : M.exec = M'.exec) : K.plug M = K.plug M' :=
  Net.plug_congr K h

/-- The execution of the net of copies is `commuted`, from the auxiliary ports
of each agent to those of the other. -/
theorem copies_execution (s t : Shape) (i j : Nat) (p : s.Port) (q : t.Port)
    (c c' : Context) :
    ((Net.copies s t i j).exec (.inl p, c) (.inr q, c')
      ↔ commuted s t i j (p, c) = some (q, c'))
    ∧ ((Net.copies s t i j).exec (.inr q, c) (.inl p, c')
      ↔ commuted t s j i (q, c) = some (p, c')) := by
  simp only [Net.copies_exec, Option.map_eq_some_iff, Prod.exists]
  constructor <;> constructor
  · rintro ⟨q', c'', h, eq⟩; cases eq; exact h
  · intro h; exact ⟨_, _, h, rfl⟩
  · rintro ⟨p', c'', h, eq⟩; cases eq; exact h
  · intro h; exact ⟨_, _, h, rfl⟩

/-- A net keeps its execution when two agents of the same shape and level
annihilate in it. -/
theorem net_annihilation {B : Type} (s : Shape) (i : Nat)
    (K : Net (B ⊕ (s.Port ⊕ s.Port))) :
    K.plug (Net.activePair s s i i) = K.plug (Net.wires s) :=
  Net.plug_annihilation s i K

/-- A net keeps its execution when two agents of different levels commute in
it. -/
theorem net_commutation {B : Type} (s t : Shape) {i j : Nat} (h : i ≠ j)
    (K : Net (B ⊕ (s.Port ⊕ t.Port))) :
    K.plug (Net.activePair s t i j) = K.plug (Net.copies s t i j) :=
  Net.plug_commutation s t i j h K

end DisCoLean.Statements.Interaction
