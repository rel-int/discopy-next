import DisCoLean.Monoidal.Plumbing
import DisCoLean.Cat.Arrow

/-!
# Layers

`monoidal.Layer(*inside)` is a tensor of boxes and plumbing, written once for
every level: its components are the boxes of the signature, the bubbles
around a diagram, and the plumbing of the level. `Layer.normalise` is the
canonical word that `Layer.__init__` stores, `Layer.valid` what it accepts,
and `Layer.Typing` the judgement that a layer goes from a type to a type. A
valid layer is a generator of the free category `Cat.Arrow` of diagrams.

A bubble holds the words of the layers of its arg: a component holds layers,
so that components and the boxes they hold are one nested inductive type.
-/

namespace DisCoLean.Monoidal

open CategoryTheory Extrinsic

variable {S : Signature} {P : Type}

mutual

/-- A component of a layer, plumbing or a box: `Ty | Box` in `monoidal`. -/
inductive Layer.Component (S : Signature) (P : Type)
  | plumbing (p : P)
  | box (b : Layer.Box S P)

/-- A box of a layer, `monoidal.Box`: a box of the signature, or a bubble
around the words of the layers of its arg, a `monoidal.Box` with `args`. -/
inductive Layer.Box (S : Signature) (P : Type)
  | box (b : S.Box)
  | bubble (b : S.Bubble) (inside : List (List (Layer.Component S P)))

end

/-- `monoidal.Layer(*inside)`. -/
structure Layer (S : Signature) (P : Type) where
  inside : List (Layer.Component S P)

namespace Layer

  section decidable

    variable [DecidableEq S.Box] [DecidableEq S.Bubble] [DecidableEq P]

    mutual

      /-- Components are compared as Python compares them, box by box. -/
      def Component.decEq : (c d : Component S P) → Decidable (c = d)
        | .plumbing p, .plumbing q => decidable_of_iff (p = q) (by simp)
        | .box b, .box c =>
          match Box.decEq b c with
          | isTrue h => isTrue (h ▸ rfl)
          | isFalse h => isFalse fun e => h (Component.box.inj e)
        | .plumbing _, .box _ => isFalse nofun
        | .box _, .plumbing _ => isFalse nofun

      def Box.decEq : (b c : Box S P) → Decidable (b = c)
        | .box b, .box c => decidable_of_iff (b = c) (by simp)
        | .bubble b ls, .bubble c ms =>
          if h : b = c then
            match decEqWords ls ms with
            | isTrue e => isTrue (h ▸ e ▸ rfl)
            | isFalse e => isFalse fun e' => e (Box.bubble.inj e').2
          else isFalse fun e => h (Box.bubble.inj e).1
        | .box _, .bubble _ _ => isFalse nofun
        | .bubble _ _, .box _ => isFalse nofun

      def decEqWord : (cs ds : List (Component S P)) → Decidable (cs = ds)
        | [], [] => isTrue rfl
        | c :: cs, d :: ds =>
          match Component.decEq c d, decEqWord cs ds with
          | isTrue h, isTrue h' => isTrue (h ▸ h' ▸ rfl)
          | isFalse h, _ => isFalse fun e => h (List.cons.inj e).1
          | _, isFalse h' => isFalse fun e => h' (List.cons.inj e).2
        | [], _ :: _ => isFalse nofun
        | _ :: _, [] => isFalse nofun

      def decEqWords : (ls ms : List (List (Component S P))) → Decidable (ls = ms)
        | [], [] => isTrue rfl
        | l :: ls, m :: ms =>
          match decEqWord l m, decEqWords ls ms with
          | isTrue h, isTrue h' => isTrue (h ▸ h' ▸ rfl)
          | isFalse h, _ => isFalse fun e => h (List.cons.inj e).1
          | _, isFalse h' => isFalse fun e => h' (List.cons.inj e).2
        | [], _ :: _ => isFalse nofun
        | _ :: _, [] => isFalse nofun

    end

    instance : DecidableEq (Component S P) := Component.decEq

    instance : DecidableEq (Box S P) := Box.decEq

    instance : DecidableEq (Layer S P) := fun l m =>
      decidable_of_iff (l.inside = m.inside) (by cases l; cases m; simp)

  end decidable

  variable [Monoid P] [Plumbing S P]

  namespace Box

    def dom : Box S P → Ty S
      | .box b => S.dom b
      | .bubble b _ => S.bubbleDom b

    def cod : Box S P → Ty S
      | .box b => S.cod b
      | .bubble b _ => S.bubbleCod b

  end Box

  namespace Component

    def dom : Component S P → Ty S
      | .plumbing p => Plumbing.dom (S := S) p
      | .box b => b.dom

    def cod : Component S P → Ty S
      | .plumbing p => Plumbing.cod (S := S) p
      | .box b => b.cod

    /-- A type, as a component. -/
    def ty (X : Ty S) : Component S P := .plumbing (Plumbing.id (S := S) X)

    /-- A box, or plumbing other than a type: what `Layer.boxes` lists. -/
    def isBox : Component S P → Prop
      | .plumbing p => p ≠ Plumbing.id (S := S) (P := P) (Plumbing.dom (S := S) p)
      | .box _ => True

    instance [DecidableEq P] (c : Component S P) : Decidable c.isBox := by
      cases c <;> unfold isBox <;> infer_instance

    /-- A component goes from its domain to its codomain. -/
    inductive Typing : Component S P → Ty S → Ty S → Prop
      | plumbing (p : P) :
          Typing (.plumbing p) (Plumbing.dom (S := S) p) (Plumbing.cod (S := S) p)
      | box (b : Box S P) : Typing (.box b) b.dom b.cod

    theorem typing_iff {c : Component S P} {X Y : Ty S} :
        c.Typing X Y ↔ c.dom = X ∧ c.cod = Y := by
      constructor
      · intro h
        cases h <;> exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        cases c
        · exact .plumbing _
        · exact .box _

  end Component

  def dom (l : Layer S P) : Ty S := (l.inside.map Component.dom).prod
  def cod (l : Layer S P) : Ty S := (l.inside.map Component.cod).prod

  /-- `Layer.boxes`: the components that are not types. -/
  def boxes [DecidableEq P] (l : Layer S P) : List (Component S P) :=
    l.inside.filter (decide ·.isBox)

  /-- Tensor plumbing with the plumbing at the head of a word, if any. -/
  def push (p : P) : List (Component S P) → List (Component S P)
    | .plumbing q :: ds => .plumbing (p * q) :: ds
    | ds => .plumbing p :: ds

  /-- `Layer.normalise`: drop empty plumbing, tensor consecutive plumbing. -/
  def normalise [DecidableEq P] : List (Component S P) → List (Component S P)
    | [] => []
    | .box b :: cs => .box b :: normalise cs
    | .plumbing p :: cs => if p = 1 then normalise cs else push p (normalise cs)

  /-- The words `Layer.normalise` returns, as a judgement: no empty plumbing
  and no two consecutive plumbing. -/
  inductive Normal : List (Component S P) → Prop
    | nil : Normal []
    | box (b : Box S P) {cs : List (Component S P)} : Normal cs → Normal (.box b :: cs)
    | plumbing {p : P} : p ≠ 1 → Normal [.plumbing p]
    | plumbing_box {p : P} (b : Box S P) {cs : List (Component S P)} : p ≠ 1 → Normal cs →
        Normal (.plumbing p :: .box b :: cs)

  section wellFormed

    variable [DecidableEq P]

    mutual

      /-- A component is well formed when each bubble in it holds a diagram
      from the domain to the codomain of its arg. -/
      def Component.WF : Component S P → Prop
        | .plumbing _ => True
        | .box b => b.WF

      def Box.WF : Box S P → Prop
        | .box _ => True
        | .bubble b ls => Chain ls (S.argDom b) (S.argCod b)

      /-- The words of the layers of a diagram from `X` to `Y`: each one is
      a normalised word with a box, well formed, its domain the codomain of
      the one before. -/
      def Chain : List (List (Component S P)) → Ty S → Ty S → Prop
        | [], X, Y => X = Y
        | cs :: ls, X, Y => (normalise cs = cs ∧ boxes ⟨cs⟩ ≠ [] ∧ AllWF cs) ∧
            dom ⟨cs⟩ = X ∧ Chain ls (cod ⟨cs⟩) Y

      /-- Each component of a word is well formed. -/
      def AllWF : List (Component S P) → Prop
        | [] => True
        | c :: cs => c.WF ∧ AllWF cs

    end

  end wellFormed

  /-- What `Layer.__init__` accepts: a normalised word with a box, each of its
  bubbles holding a diagram. -/
  def valid [DecidableEq P] (l : Layer S P) : Prop :=
    normalise l.inside = l.inside ∧ l.boxes ≠ [] ∧ AllWF l.inside

  section decidable

    variable [DecidableEq S.Box] [DecidableEq S.Bubble] [DecidableEq S.Ob] [DecidableEq P]

    mutual

      /-- Whether a component is well formed, checked bubble by bubble. -/
      def Component.decWF : (c : Component S P) → Decidable c.WF
        | .plumbing _ => isTrue (by simp [Component.WF])
        | .box b => haveI := Box.decWF b; decidable_of_iff b.WF (by simp [Component.WF])

      def Box.decWF : (b : Box S P) → Decidable b.WF
        | .box _ => isTrue (by simp [Box.WF])
        | .bubble b ls =>
          haveI := decChain ls (S.argDom b) (S.argCod b)
          decidable_of_iff (Chain ls (S.argDom b) (S.argCod b)) (by simp [Box.WF])

      def decChain : (ls : List (List (Component S P))) → (X Y : Ty S) → Decidable (Chain ls X Y)
        | [], X, Y => decidable_of_iff (X = Y) (by simp [Chain])
        | cs :: ls, X, _ =>
          haveI := decAllWF cs
          haveI := decChain ls (cod ⟨cs⟩)
          decidable_of_iff _ (by rw [Chain])

      def decAllWF : (cs : List (Component S P)) → Decidable (AllWF cs)
        | [] => isTrue (by simp [AllWF])
        | c :: cs =>
          haveI := Component.decWF c
          haveI := decAllWF cs
          decidable_of_iff _ (by rw [AllWF])

    end

    instance (l : Layer S P) : Decidable l.valid :=
      haveI := decAllWF l.inside
      decidable_of_iff _ (by rw [valid])

  end decidable

  /-- `Layer.tensor`. -/
  def tensor [DecidableEq P] (l m : Layer S P) : Layer S P := ⟨normalise (l.inside ++ m.inside)⟩

  /-- `X @ layer @ Y`. -/
  def whisker [DecidableEq P] (X : Ty S) (l : Layer S P) (Y : Ty S) : Layer S P :=
    ⟨normalise (.ty X :: l.inside ++ [.ty Y])⟩

  /-- A bubble around some layers, alone in a layer. -/
  def bubble (b : S.Bubble) (ls : List (Layer S P)) : Layer S P :=
    ⟨[.box (.bubble b (ls.map Layer.inside))]⟩

  /-- A layer goes from the tensor of the domains of its components to that
  of their codomains. -/
  inductive Typing : Layer S P → Ty S → Ty S → Prop
    | nil : Typing ⟨[]⟩ 1 1
    | cons {c : Component S P} {cs : List (Component S P)} {X Y Z W : Ty S} :
        c.Typing X Y → Typing ⟨cs⟩ Z W → Typing ⟨c :: cs⟩ (X * Z) (Y * W)

  theorem typing_iff {l : Layer S P} {X Y : Ty S} : l.Typing X Y ↔ l.dom = X ∧ l.cod = Y := by
    constructor
    · intro h
      induction h with
      | nil => exact ⟨rfl, rfl⟩
      | cons hc _ ih =>
        obtain ⟨rfl, rfl⟩ := Component.typing_iff.1 hc
        obtain ⟨rfl, rfl⟩ := ih
        exact ⟨List.prod_cons, List.prod_cons⟩
    · rintro ⟨rfl, rfl⟩
      obtain ⟨cs⟩ := l
      induction cs with
      | nil => exact .nil
      | cons c cs ih =>
        have hc : c.Typing c.dom c.cod := Component.typing_iff.2 ⟨rfl, rfl⟩
        have h := Typing.cons hc ih
        have hd : dom (⟨c :: cs⟩ : Layer S P) = c.dom * dom ⟨cs⟩ := List.prod_cons
        have hcod : cod (⟨c :: cs⟩ : Layer S P) = c.cod * cod ⟨cs⟩ := List.prod_cons
        rw [hd, hcod]
        exact h

  variable [DecidableEq P]

  /-! ### `Layer.normalise` returns normal words with the same boundary -/

  omit [DecidableEq P] in
  theorem Normal.push {ds : List (Component S P)} (h : Normal ds) {p : P} (hp : p ≠ 1) :
      Normal (push p ds) := by
    cases h with
    | nil => exact .plumbing hp
    | box b h => exact .plumbing_box b hp h
    | plumbing _ =>
      exact .plumbing fun e => hp (Plumbing.eq_one_of_mul_eq_one (S := S) e).1
    | plumbing_box b _ h =>
      exact .plumbing_box b (fun e => hp (Plumbing.eq_one_of_mul_eq_one (S := S) e).1) h

  /-- `normalise` returns a normal word, by induction on the word. -/
  theorem normal_normalise (cs : List (Component S P)) : Normal (normalise cs) := by
    induction cs with
    | nil => exact .nil
    | cons c cs ih =>
      cases c with
      | box b => exact .box b ih
      | plumbing p =>
        rw [normalise]
        split
        · exact ih
        · exact ih.push ‹_›

  omit [Plumbing S P] in
  /-- A normal word is its own normal form, by induction on the judgement. -/
  theorem Normal.normalise_eq {cs : List (Component S P)} (h : Normal cs) : normalise cs = cs := by
    induction h with
    | nil => rfl
    | box b _ ih => rw [normalise, ih]
    | plumbing hp => simp [normalise, Layer.push, hp]
    | plumbing_box b hp _ ih => simp [normalise, Layer.push, hp, ih]

  theorem normalise_eq_iff {cs : List (Component S P)} : normalise cs = cs ↔ Normal cs :=
    ⟨fun h => h ▸ normal_normalise cs, Normal.normalise_eq⟩

  /-- `normalise` is idempotent. -/
  theorem normalise_normalise (cs : List (Component S P)) :
      normalise (normalise cs) = normalise cs :=
    (normal_normalise cs).normalise_eq

  /-! ### `Layer.normalise` keeps the bubbles of a word well formed -/

  theorem allWF_iff {cs : List (Component S P)} : AllWF cs ↔ ∀ c ∈ cs, c.WF := by
    induction cs with
    | nil => simp [AllWF]
    | cons c cs ih => simp [AllWF, ih]

  @[simp] theorem Component.wf_plumbing (p : P) : (Component.plumbing p : Component S P).WF := by
    simp [Component.WF]

  theorem allWF_append {as bs : List (Component S P)} :
      AllWF (as ++ bs) ↔ AllWF as ∧ AllWF bs := by
    simp only [allWF_iff, List.mem_append]
    exact ⟨fun h => ⟨fun c hc => h c (.inl hc), fun c hc => h c (.inr hc)⟩,
      fun h c hc => hc.elim (h.1 c) (h.2 c)⟩

  theorem allWF_push {p : P} {ds : List (Component S P)} (h : AllWF ds) : AllWF (push p ds) := by
    rw [allWF_iff] at h ⊢
    match ds, h with
    | [], _ => simp [push]
    | .plumbing _ :: ds, h => simpa [push] using fun c hc => h c (List.mem_cons_of_mem _ hc)
    | .box b :: ds, h => simpa [push] using h

  theorem allWF_of_push {p : P} {ds : List (Component S P)} (h : AllWF (push p ds)) : AllWF ds := by
    rw [allWF_iff] at h ⊢
    match ds, h with
    | [], _ => simp
    | .plumbing _ :: ds, h => simpa [push] using fun c hc => h c (List.mem_cons_of_mem _ hc)
    | .box b :: ds, h => simpa [push] using h

  /-- A word is well formed when its normal form is: `normalise` drops and
  tensors plumbing alone. -/
  theorem allWF_of_normalise {cs : List (Component S P)} (h : AllWF (normalise cs)) : AllWF cs := by
    induction cs with
    | nil => exact h
    | cons c cs ih =>
      cases c with
      | box b => exact ⟨h.1, ih h.2⟩
      | plumbing p =>
        refine ⟨by simp, ?_⟩
        rw [normalise] at h
        split at h
        · exact ih h
        · exact ih (allWF_of_push h)

  /-- A layer is well formed when its whiskering is. -/
  theorem allWF_of_whisker {l : Layer S P} {X Y : Ty S} (h : AllWF (l.whisker X Y).inside) :
      AllWF l.inside :=
    (allWF_append.1 (allWF_of_normalise h).2).1

  /-- `normalise` keeps the components of a word that are not plumbing. -/
  theorem allWF_normalise {cs : List (Component S P)} (h : AllWF cs) : AllWF (normalise cs) := by
    induction cs with
    | nil => exact h
    | cons c cs ih =>
      cases c with
      | box b => exact ⟨h.1, ih h.2⟩
      | plumbing p =>
        rw [normalise]
        split
        · exact ih h.2
        · exact allWF_push (ih h.2)

  omit [Plumbing S P] [DecidableEq P] in
  theorem prod_push {M : Type} [Monoid M] (F : Component S P → M)
      (mul : ∀ p q, F (.plumbing (p * q)) = F (.plumbing p) * F (.plumbing q)) (p : P)
      (ds : List (Component S P)) :
      ((Layer.push p ds).map F).prod = F (.plumbing p) * (ds.map F).prod := by
    cases ds with
    | nil => rfl
    | cons d ds =>
      cases d with
      | box b => rfl
      | plumbing q => simp [Layer.push, mul, mul_assoc]

  omit [Plumbing S P] in
  /-- `normalise` keeps what a morphism of monoids reads of a word, e.g. its
  domain and its codomain. -/
  theorem prod_normalise {M : Type} [Monoid M] (F : Component S P → M)
      (one : F (.plumbing 1) = 1)
      (mul : ∀ p q, F (.plumbing (p * q)) = F (.plumbing p) * F (.plumbing q))
      (cs : List (Component S P)) : ((normalise cs).map F).prod = (cs.map F).prod := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      cases c with
      | box b => simp [normalise, ih]
      | plumbing p =>
        rw [normalise]
        split
        · rename_i hp
          rw [ih, List.map_cons, List.prod_cons, hp, one, one_mul]
        · rw [prod_push F mul, ih, List.map_cons, List.prod_cons]

  theorem dom_normalise (cs : List (Component S P)) : dom ⟨normalise cs⟩ = dom ⟨cs⟩ :=
    prod_normalise Component.dom (map_one _) (fun _ _ => map_mul _ _ _) cs

  theorem cod_normalise (cs : List (Component S P)) : cod ⟨normalise cs⟩ = cod ⟨cs⟩ :=
    prod_normalise Component.cod (map_one _) (fun _ _ => map_mul _ _ _) cs

  /-- Whiskering a layer whiskers its boundary. -/
  theorem Typing.whisker {l : Layer S P} {A B : Ty S} (h : l.Typing A B) (X Y : Ty S) :
      (l.whisker X Y).Typing (X * A * Y) (X * B * Y) := by
    obtain ⟨rfl, rfl⟩ := typing_iff.1 h
    refine typing_iff.2 ⟨?_, ?_⟩
    · rw [Layer.whisker, dom_normalise]
      simp [dom, Component.ty, Component.dom, Plumbing.dom_id, mul_assoc]
    · rw [Layer.whisker, cod_normalise]
      simp [cod, Component.ty, Component.cod, Plumbing.cod_id, mul_assoc]

  /-- A whiskered layer that keeps a box is a layer. -/
  theorem valid_whisker (X : Ty S) {l : Layer S P} (Y : Ty S) (hl : AllWF l.inside)
      (h : (l.whisker X Y).boxes ≠ []) : (l.whisker X Y).valid :=
    ⟨normalise_normalise _, h, allWF_normalise (allWF_append.2 ⟨⟨by simp [Component.ty], hl⟩,
      ⟨by simp [Component.ty], trivial⟩⟩)⟩

  omit [Plumbing S P] in
  /-- Empty plumbing at the end of a word is dropped. -/
  theorem normalise_append_one (cs : List (Component S P)) :
      normalise (cs ++ [.plumbing 1]) = normalise cs := by
    induction cs with
    | nil => simp [normalise]
    | cons c cs ih => cases c <;> simp [normalise, ih]

  /-- Whiskering by the empty type on both sides does nothing to a layer. -/
  theorem whisker_one_one {l : Layer S P} (h : normalise l.inside = l.inside) :
      l.whisker 1 1 = l := by
    have e : (Component.ty (1 : Ty S) : Component S P) = .plumbing 1 := by
      rw [Component.ty, map_one]
    obtain ⟨cs⟩ := l
    show Layer.mk (normalise (Component.ty 1 :: cs ++ [Component.ty 1])) = ⟨cs⟩
    rw [e, List.cons_append, normalise]
    simp only [↓reduceIte]
    rw [normalise_append_one, h]

  /-- A bubble alone is whiskered by nothing. -/
  theorem bubble_whisker_one_one (b : S.Bubble) (ls : List (Layer S P)) :
      (bubble b ls).whisker 1 1 = bubble b ls :=
    whisker_one_one rfl

  /-! ### Words up to `normalise`

  Two words are the same layer when `normalise` sends them to the same word:
  it is a congruence for the concatenation of words, where consecutive
  plumbing tensors and empty plumbing is dropped. The laws of `Layer.whisker`
  and `Layer.tensor` are equations of words up to it. -/

  omit [Plumbing S P] [DecidableEq P] in
  theorem push_push (p q : P) (ds : List (Component S P)) :
      Layer.push p (Layer.push q ds) = Layer.push (p * q) ds := by
    cases ds with
    | nil => rfl
    | cons d ds => cases d <;> simp [Layer.push, mul_assoc]

  omit [Plumbing S P] in
  /-- Empty plumbing is dropped. -/
  theorem normalise_cons_one (cs : List (Component S P)) :
      normalise (.plumbing 1 :: cs) = normalise cs := by
    simp [normalise]

  /-- Consecutive plumbing tensors. -/
  theorem normalise_cons_mul (p q : P) (cs : List (Component S P)) :
      normalise (.plumbing p :: .plumbing q :: cs) = normalise (.plumbing (p * q) :: cs) := by
    by_cases hp : p = 1
    · subst hp
      rw [normalise_cons_one, one_mul]
    by_cases hq : q = 1
    · subst hq
      simp [normalise, hp]
    have hpq : p * q ≠ 1 := fun e => hp (Plumbing.eq_one_of_mul_eq_one (S := S) e).1
    simp [normalise, hp, hq, hpq, push_push]

  theorem normalise_push_append (p : P) (ds bs : List (Component S P)) :
      normalise (Layer.push p ds ++ bs) = normalise (.plumbing p :: ds ++ bs) := by
    cases ds with
    | nil => rfl
    | cons d ds =>
      cases d with
      | box b => rfl
      | plumbing q => exact (normalise_cons_mul p q (ds ++ bs)).symm

  /-- `normalise` is a congruence on the left of a concatenation, by induction
  on the word. -/
  theorem normalise_normalise_append (as bs : List (Component S P)) :
      normalise (normalise as ++ bs) = normalise (as ++ bs) := by
    induction as with
    | nil => rfl
    | cons c as ih =>
      cases c with
      | box b => simp [normalise, ih]
      | plumbing p =>
        by_cases hp : p = 1
        · simp [normalise, hp, ih]
        · have e : normalise (.plumbing p :: as) = Layer.push p (normalise as) := by
            simp [normalise, hp]
          rw [e, normalise_push_append]
          simp [normalise, hp, ih]

  /-- `normalise` is a congruence on the right of a concatenation. -/
  theorem normalise_append_normalise (as bs : List (Component S P)) :
      normalise (as ++ normalise bs) = normalise (as ++ bs) := by
    induction as with
    | nil => exact normalise_normalise bs
    | cons c as ih => cases c <;> simp [normalise, ih]

  theorem normalise_append_congr {as as' bs bs' : List (Component S P)}
      (ha : normalise as = normalise as') (hb : normalise bs = normalise bs') :
      normalise (as ++ bs) = normalise (as' ++ bs') :=
    calc normalise (as ++ bs)
      _ = normalise (normalise as ++ normalise bs) := by
        rw [normalise_append_normalise, normalise_normalise_append]
      _ = normalise (as' ++ bs') := by
        rw [ha, hb, normalise_append_normalise, normalise_normalise_append]

  namespace Component

    omit [DecidableEq P] in
    theorem ty_one : (ty 1 : Component S P) = .plumbing 1 := by rw [ty, map_one]

    omit [DecidableEq P] in
    theorem ty_mul (X Y : Ty S) : (ty (X * Y) : Component S P) =
        .plumbing (Plumbing.id (S := S) X * Plumbing.id (S := S) Y) := by
      rw [ty, map_mul]

    omit [DecidableEq P] in
    theorem dom_ty (X : Ty S) : (ty X : Component S P).dom = X := Plumbing.dom_id X

    omit [DecidableEq P] in
    theorem cod_ty (X : Ty S) : (ty X : Component S P).cod = X := Plumbing.cod_id X

    omit [DecidableEq P] in
    /-- Empty plumbing is not a box. -/
    theorem not_isBox_one : ¬(plumbing 1 : Component S P).isBox := by
      simp [isBox]

  end Component

  /-- Two types on a side of a word tensor. -/
  theorem normalise_ty_ty (X Y : Ty S) (cs : List (Component S P)) :
      normalise (.ty X :: .ty Y :: cs) = normalise (.ty (X * Y) :: cs) := by
    rw [Component.ty_mul]
    exact normalise_cons_mul _ _ cs

  theorem dom_whisker (X : Ty S) (l : Layer S P) (Y : Ty S) :
      (l.whisker X Y).dom = X * l.dom * Y := by
    rw [Layer.whisker, dom_normalise]
    simp [dom, Component.dom_ty, mul_assoc]

  theorem cod_whisker (X : Ty S) (l : Layer S P) (Y : Ty S) :
      (l.whisker X Y).cod = X * l.cod * Y := by
    rw [Layer.whisker, cod_normalise]
    simp [cod, Component.cod_ty, mul_assoc]

  theorem dom_tensor (l m : Layer S P) : (l.tensor m).dom = l.dom * m.dom := by
    rw [Layer.tensor, dom_normalise]
    simp [dom]

  theorem cod_tensor (l m : Layer S P) : (l.tensor m).cod = l.cod * m.cod := by
    rw [Layer.tensor, cod_normalise]
    simp [cod]

  /-- Whiskering twice is whiskering by the tensors. -/
  theorem whisker_whisker (X X' : Ty S) (l : Layer S P) (Y' Y : Ty S) :
      (l.whisker X' Y').whisker X Y = l.whisker (X * X') (Y' * Y) := by
    have hr : normalise ([.ty Y', .ty Y] : List (Component S P)) = normalise [.ty (Y' * Y)] :=
      normalise_ty_ty Y' Y []
    refine congrArg Layer.mk ?_
    show normalise (([.ty X] ++ normalise (.ty X' :: l.inside ++ [.ty Y'])) ++ [.ty Y]) = _
    calc normalise (([.ty X] ++ normalise (.ty X' :: l.inside ++ [.ty Y'])) ++ [.ty Y])
      _ = normalise (([.ty X] ++ (.ty X' :: l.inside ++ [.ty Y'])) ++ [.ty Y]) :=
        normalise_append_congr (normalise_append_normalise [.ty X] _) rfl
      _ = normalise (.ty X :: .ty X' :: (l.inside ++ [.ty Y', .ty Y])) := by simp
      _ = normalise ((.ty (X * X') :: l.inside) ++ [.ty Y', .ty Y]) := normalise_ty_ty X X' _
      _ = normalise (.ty (X * X') :: l.inside ++ [.ty (Y' * Y)]) := normalise_append_congr rfl hr

  /-- Whiskering a tensor whiskers the left layer on the left and the right
  one on the right. -/
  theorem whisker_tensor (X : Ty S) (l m : Layer S P) (Y : Ty S) :
      (l.tensor m).whisker X Y = (l.whisker X 1).tensor (m.whisker 1 Y) := by
    have hl : normalise (normalise (.ty X :: l.inside ++ [.ty 1])) =
        normalise (.ty X :: l.inside) := by
      rw [normalise_normalise, Component.ty_one]
      exact normalise_append_one (.ty X :: l.inside)
    have hm : normalise (normalise (.ty 1 :: m.inside ++ [.ty Y])) =
        normalise (m.inside ++ [.ty Y]) := by
      rw [normalise_normalise, Component.ty_one]
      exact normalise_cons_one _
    refine congrArg Layer.mk ?_
    show normalise (([.ty X] ++ normalise (l.inside ++ m.inside)) ++ [.ty Y]) = _
    calc normalise (([.ty X] ++ normalise (l.inside ++ m.inside)) ++ [.ty Y])
      _ = normalise (([.ty X] ++ (l.inside ++ m.inside)) ++ [.ty Y]) :=
        normalise_append_congr (normalise_append_normalise [.ty X] _) rfl
      _ = normalise ((.ty X :: l.inside) ++ (m.inside ++ [.ty Y])) := by simp
      _ = normalise (normalise (.ty X :: l.inside ++ [.ty 1]) ++
            normalise (.ty 1 :: m.inside ++ [.ty Y])) := (normalise_append_congr hl hm).symm

  /-! ### A layer keeps its boxes -/

  theorem boxes_ne_nil_iff {l : Layer S P} : l.boxes ≠ [] ↔ ∃ c ∈ l.inside, c.isBox := by
    simp [boxes, List.filter_eq_nil_iff]

  omit [DecidableEq P] in
  /-- Plumbing tensored into a word keeps its boxes, as plumbing that tensors
  into a type is types. -/
  theorem exists_isBox_push {p : P} {ds : List (Component S P)}
      (h : (Component.plumbing p : Component S P).isBox ∨ ∃ c ∈ ds, c.isBox) :
      ∃ c ∈ Layer.push p ds, c.isBox := by
    match ds, h with
    | [], h => simpa [Layer.push] using h
    | .box b :: ds, _ => exact ⟨.box b, by simp [Layer.push], trivial⟩
    | .plumbing q :: ds, h =>
      by_cases hpq : (Component.plumbing (p * q) : Component S P).isBox
      · exact ⟨_, by simp [Layer.push], hpq⟩
      · obtain ⟨hp, hq⟩ := Plumbing.eq_id_of_mul_eq_id (S := S) (not_not.1 hpq)
        rcases h with h | ⟨c, hc, hb⟩
        · exact absurd hp h
        · rcases List.mem_cons.1 hc with rfl | hc
          · exact absurd hq hb
          · exact ⟨c, by simp [Layer.push, hc], hb⟩

  /-- `normalise` keeps the boxes of a word, by induction on the word. -/
  theorem exists_isBox_normalise {cs : List (Component S P)} (h : ∃ c ∈ cs, c.isBox) :
      ∃ c ∈ normalise cs, c.isBox := by
    induction cs with
    | nil => simp at h
    | cons c cs ih =>
      obtain ⟨d, hd, hb⟩ := h
      cases c with
      | box b => exact ⟨.box b, by simp [normalise], trivial⟩
      | plumbing p =>
        rw [normalise]
        split
        · rename_i hp
          subst hp
          rcases List.mem_cons.1 hd with rfl | hd
          · exact absurd hb Component.not_isBox_one
          · exact ih ⟨d, hd, hb⟩
        · refine exists_isBox_push ?_
          rcases List.mem_cons.1 hd with rfl | hd
          · exact .inl hb
          · exact .inr (ih ⟨d, hd, hb⟩)

  theorem boxes_normalise_ne_nil {cs : List (Component S P)} (h : boxes ⟨cs⟩ ≠ []) :
      boxes ⟨normalise cs⟩ ≠ [] :=
    boxes_ne_nil_iff.2 (exists_isBox_normalise (boxes_ne_nil_iff.1 h))

  /-- A word with no box is the type of its domain. -/
  theorem normalise_eq_of_boxes_eq_nil {cs : List (Component S P)} (h : boxes ⟨cs⟩ = []) :
      normalise cs = normalise [.ty (dom ⟨cs⟩)] := by
    induction cs with
    | nil =>
      show normalise [] = normalise [Component.ty 1]
      rw [Component.ty_one, normalise_cons_one]
    | cons c cs ih =>
      have h' := List.filter_eq_nil_iff.1 h
      have hc : ¬c.isBox := by simpa using h' c (by simp)
      have hcs : boxes ⟨cs⟩ = [] :=
        List.filter_eq_nil_iff.2 fun a ha => h' a (List.mem_cons_of_mem _ ha)
      cases c with
      | box b => exact absurd trivial hc
      | plumbing p =>
        have hp : p = Plumbing.id (S := S) (Plumbing.dom (S := S) p) := not_not.1 hc
        have hd : dom (⟨.plumbing p :: cs⟩ : Layer S P) = Plumbing.dom (S := S) p * dom ⟨cs⟩ :=
          List.prod_cons
        calc normalise (.plumbing p :: cs)
          _ = normalise ([.plumbing p] ++ [.ty (dom ⟨cs⟩)]) :=
            normalise_append_congr (as := [.plumbing p]) (bs := cs) rfl (ih hcs)
          _ = normalise [.plumbing (p * Plumbing.id (S := S) (dom ⟨cs⟩))] :=
            normalise_cons_mul _ _ []
          _ = normalise [.ty (dom ⟨.plumbing p :: cs⟩)] := by rw [hd, Component.ty_mul, ← hp]

  /-- A type on the left of a normalised word. -/
  theorem whisker_left_normalise (X : Ty S) (cs : List (Component S P)) :
      (⟨normalise cs⟩ : Layer S P).whisker X 1 = ⟨normalise (.ty X :: cs)⟩ := by
    refine congrArg Layer.mk ?_
    show normalise (([Component.ty X] ++ normalise cs) ++ [Component.ty 1]) =
      normalise ([Component.ty X] ++ cs)
    rw [Component.ty_one, normalise_append_one, normalise_append_normalise]

  /-- A layer keeps its boxes when it is whiskered. -/
  theorem boxes_whisker_ne_nil {l : Layer S P} (h : l.boxes ≠ []) (X Y : Ty S) :
      (l.whisker X Y).boxes ≠ [] := by
    obtain ⟨c, hc, hb⟩ := boxes_ne_nil_iff.1 h
    exact boxes_ne_nil_iff.2 (exists_isBox_normalise ⟨c, by simp [hc], hb⟩)

  /-- The tensor of a layer with a word is a layer. -/
  theorem boxes_tensor_ne_nil {l : Layer S P} (h : l.boxes ≠ []) (m : Layer S P) :
      (l.tensor m).boxes ≠ [] := by
    obtain ⟨c, hc, hb⟩ := boxes_ne_nil_iff.1 h
    exact boxes_ne_nil_iff.2 (exists_isBox_normalise ⟨c, by simp [hc], hb⟩)

  /-- A layer with no box, i.e. of types alone, has the same domain and codomain. -/
  theorem dom_eq_cod_of_boxes_eq_nil {l : Layer S P} (h : l.boxes = []) : l.dom = l.cod := by
    have hc : ∀ c ∈ l.inside, Component.dom c = Component.cod c := by
      intro c hc
      have hb : ¬c.isBox := fun hb =>
        List.ne_nil_of_mem (List.mem_filter.2 ⟨hc, decide_eq_true hb⟩) h
      cases c with
      | box b => exact absurd trivial hb
      | plumbing p =>
        have hp : p = Plumbing.id (S := S) (Plumbing.dom (S := S) p) := not_not.1 hb
        show Plumbing.dom (S := S) p = Plumbing.cod (S := S) p
        conv_rhs => rw [hp, Plumbing.cod_id]
    rw [dom, cod, List.map_congr_left hc]

  /-- A generator of diagrams: a layer `Layer.__init__` accepts, with its boundary. -/
  instance quiver : ExtrinsicQuiver (Ty S) (Layer S P) := ⟨fun l X Y => l.valid ∧ l.Typing X Y⟩

  omit [DecidableEq P] in
  /-- A layer goes from its domain to its codomain. -/
  theorem typing_self (l : Layer S P) : l.Typing l.dom l.cod := typing_iff.2 ⟨rfl, rfl⟩

  /-- A well formed word with a box is a layer, once normalised. -/
  theorem typing_normalise {cs : List (Component S P)} (h : boxes ⟨cs⟩ ≠ []) (hw : AllWF cs) :
      ExtrinsicQuiver.Typing (⟨normalise cs⟩ : Layer S P) (dom ⟨cs⟩) (cod ⟨cs⟩) :=
    ⟨⟨normalise_normalise cs, boxes_normalise_ne_nil h, allWF_normalise hw⟩,
      typing_iff.2 ⟨dom_normalise cs, cod_normalise cs⟩⟩

  /-- The rule `whisker` on layers. -/
  theorem typing_whisker {l : Layer S P} {A B : Ty S} (h : ExtrinsicQuiver.Typing l A B)
      (X Y : Ty S) : ExtrinsicQuiver.Typing (l.whisker X Y) (X * A * Y) (X * B * Y) :=
    ⟨valid_whisker X Y h.1.2.2 (boxes_whisker_ne_nil h.1.2.1 X Y), h.2.whisker X Y⟩

  theorem typing_whisker_right {l : Layer S P} {A B : Ty S} (h : ExtrinsicQuiver.Typing l A B)
      (Y : Ty S) : ExtrinsicQuiver.Typing (l.whisker 1 Y) (A * Y) (B * Y) := by
    have h := typing_whisker h 1 Y
    rwa [one_mul, one_mul] at h

  theorem typing_whisker_left (X : Ty S) {l : Layer S P} {A B : Ty S}
      (h : ExtrinsicQuiver.Typing l A B) :
      ExtrinsicQuiver.Typing (l.whisker X 1) (X * A) (X * B) := by
    have h := typing_whisker h X 1
    rwa [mul_one, mul_one] at h

  /-- The tensor of two layers is a layer. -/
  theorem typing_tensor {l m : Layer S P} {A B C D : Ty S} (hl : ExtrinsicQuiver.Typing l A B)
      (hm : ExtrinsicQuiver.Typing m C D) :
      ExtrinsicQuiver.Typing (l.tensor m) (A * C) (B * D) := by
    obtain ⟨rfl, rfl⟩ := typing_iff.1 hl.2
    obtain ⟨rfl, rfl⟩ := typing_iff.1 hm.2
    exact ⟨⟨normalise_normalise _, boxes_tensor_ne_nil hl.1.2.1 m,
      allWF_normalise (allWF_append.2 ⟨hl.1.2.2, hm.1.2.2⟩)⟩,
      typing_iff.2 ⟨dom_tensor l m, cod_tensor l m⟩⟩

  /-- A layer has one type. -/
  theorem typing_unique {l : Layer S P} {A B A' B' : Ty S} (h : ExtrinsicQuiver.Typing l A B)
      (h' : ExtrinsicQuiver.Typing l A' B') : A = A' ∧ B = B' := by
    obtain ⟨rfl, rfl⟩ := typing_iff.1 h.2
    exact typing_iff.1 h'.2

  /-- The checks of `Layer.__init__`. -/
  instance checker [DecidableEq S.Box] [DecidableEq S.Bubble] [DecidableEq S.Ob] :
      Checker (Layer S P) where
    dom := dom
    cod := cod
    check l := decide l.valid
    typing_iff := ⟨fun h => ⟨decide_eq_true h.1, typing_iff.1 h.2⟩,
      fun h => ⟨of_decide_eq_true h.1, typing_iff.2 h.2⟩⟩

  /-- A well formed box alone is a layer. -/
  theorem typing_box' {b : Box S P} (h : b.WF) :
      ExtrinsicQuiver.Typing (⟨[.box b]⟩ : Layer S P) b.dom b.cod := by
    refine ⟨⟨rfl, ?_, ⟨h, trivial⟩⟩, ?_⟩
    · simp [boxes, Component.isBox]
    · have h : Typing (P := P) _ _ _ := Typing.cons (.box b) .nil
      rwa [mul_one, mul_one] at h

  /-- A box alone is a layer. -/
  theorem typing_box (b : S.Box) :
      ExtrinsicQuiver.Typing (⟨[.box (.box b)]⟩ : Layer S P) (S.dom b) (S.cod b) :=
    typing_box' (b := .box b) (by simp [Box.WF])

  /-- A typed layer: `testable.Hom`, on layers. -/
  abbrev Hom (S : Signature) (P : Type) [Monoid P] [Plumbing S P] [DecidableEq P]
      (A B : Ty S) : Type := Extrinsic.Hom (Layer S P) A B

  namespace Hom

    variable {A B C D : Ty S}

    /-- A box alone, typed by the signature. -/
    protected def box (b : S.Box) : Hom S P (S.dom b) (S.cod b) :=
      ⟨⟨[.box (.box b)]⟩, typing_box b⟩

    /-- `X @ layer @ Y`, typed. -/
    protected def whisker (X : Ty S) (l : Hom S P A B) (Y : Ty S) :
        Hom S P (X * A * Y) (X * B * Y) :=
      ⟨l.val.whisker X Y, typing_whisker l.property X Y⟩

    /-- `layer @ Y`, typed. -/
    protected def whisker_right (l : Hom S P A B) (Y : Ty S) : Hom S P (A * Y) (B * Y) :=
      ⟨l.val.whisker 1 Y, typing_whisker_right l.property Y⟩

    /-- `X @ layer`, typed. -/
    protected def whisker_left (X : Ty S) (l : Hom S P A B) : Hom S P (X * A) (X * B) :=
      ⟨l.val.whisker X 1, typing_whisker_left X l.property⟩

    /-- `Layer.tensor`, typed. -/
    protected def tensor (l : Hom S P A B) (m : Hom S P C D) : Hom S P (A * C) (B * D) :=
      ⟨l.val.tensor m.val, typing_tensor l.property m.property⟩

    @[simp] theorem box_val (b : S.Box) : (Hom.box b : Hom S P _ _).val = ⟨[.box (.box b)]⟩ :=
      rfl

    @[simp] theorem whisker_val (X : Ty S) (l : Hom S P A B) (Y : Ty S) :
        (l.whisker X Y).val = l.val.whisker X Y := rfl

    @[simp] theorem whisker_right_val (l : Hom S P A B) (Y : Ty S) :
        (l.whisker_right Y).val = l.val.whisker 1 Y := rfl

    @[simp] theorem whisker_left_val (X : Ty S) (l : Hom S P A B) :
        (l.whisker_left X).val = l.val.whisker X 1 := rfl

    @[simp] theorem tensor_val (l : Hom S P A B) (m : Hom S P C D) :
        (l.tensor m).val = l.val.tensor m.val := rfl

    theorem dom_eq (l : Hom S P A B) : l.val.dom = A := (typing_iff.1 l.property.2).1

    theorem cod_eq (l : Hom S P A B) : l.val.cod = B := (typing_iff.1 l.property.2).2

  end Hom

end Layer

end DisCoLean.Monoidal
