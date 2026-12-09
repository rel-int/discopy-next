import DisCoLean.Monoidal.Plumbing
import DisCoLean.Cat.Arrow

/-!
# Layers

`monoidal.Layer(*inside)` is a tensor of boxes and plumbing, written once for
every level: its components are the boxes of the signature and the plumbing
of the level. `Layer.normalise` is the canonical word that `Layer.__init__`
stores, `Layer.valid` what it accepts, and `Layer.Typing` the judgement that
a layer goes from a type to a type. A valid layer is a generator of the free
category `Cat.Arrow` of diagrams.
-/

namespace DisCoLean.Monoidal

open CategoryTheory Extrinsic

variable {S : Signature} {P : Type}

/-- A component of a layer, plumbing or a box: `Ty | Box` in `monoidal`. -/
inductive Layer.Component (S : Signature) (P : Type)
  | plumbing (p : P)
  | box (b : S.Box)

/-- `monoidal.Layer(*inside)`. -/
structure Layer (S : Signature) (P : Type) where
  inside : List (Layer.Component S P)

namespace Layer

  instance [DecidableEq S.Box] [DecidableEq P] : DecidableEq (Component S P)
    | .plumbing p, .plumbing q => decidable_of_iff (p = q) (by simp)
    | .box b, .box c => decidable_of_iff (b = c) (by simp)
    | .plumbing _, .box _ => isFalse (by simp)
    | .box _, .plumbing _ => isFalse (by simp)

  instance [DecidableEq S.Box] [DecidableEq P] : DecidableEq (Layer S P) := fun l m =>
    decidable_of_iff (l.inside = m.inside) (by cases l; cases m; simp)

  variable [Monoid P] [Plumbing S P]

  namespace Component

    def dom : Component S P → Ty S
      | .plumbing p => Plumbing.dom (S := S) p
      | .box b => S.dom b

    def cod : Component S P → Ty S
      | .plumbing p => Plumbing.cod (S := S) p
      | .box b => S.cod b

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
      | box (b : S.Box) : Typing (.box b) (S.dom b) (S.cod b)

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
    | box (b : S.Box) {cs : List (Component S P)} : Normal cs → Normal (.box b :: cs)
    | plumbing {p : P} : p ≠ 1 → Normal [.plumbing p]
    | plumbing_box {p : P} (b : S.Box) {cs : List (Component S P)} : p ≠ 1 → Normal cs →
        Normal (.plumbing p :: .box b :: cs)

  /-- What `Layer.__init__` accepts: a normalised word with a box. -/
  def valid [DecidableEq P] (l : Layer S P) : Prop := normalise l.inside = l.inside ∧ l.boxes ≠ []

  instance [DecidableEq S.Box] [DecidableEq P] (l : Layer S P) : Decidable l.valid := by
    unfold valid; infer_instance

  /-- `Layer.tensor`. -/
  def tensor [DecidableEq P] (l m : Layer S P) : Layer S P := ⟨normalise (l.inside ++ m.inside)⟩

  /-- `X @ layer @ Y`. -/
  def whisker [DecidableEq P] (X : Ty S) (l : Layer S P) (Y : Ty S) : Layer S P :=
    ⟨normalise (.ty X :: l.inside ++ [.ty Y])⟩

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
  theorem valid_whisker (X : Ty S) (l : Layer S P) (Y : Ty S) (h : (l.whisker X Y).boxes ≠ []) :
      (l.whisker X Y).valid :=
    ⟨normalise_normalise _, h⟩

  omit [Plumbing S P] in
  /-- Empty plumbing at the end of a word is dropped. -/
  theorem normalise_append_one (cs : List (Component S P)) :
      normalise (cs ++ [.plumbing 1]) = normalise cs := by
    induction cs with
    | nil => simp [normalise]
    | cons c cs ih => cases c <;> simp [normalise, ih]

  /-- Whiskering by the empty type on both sides does nothing to a layer. -/
  theorem whisker_one_one {l : Layer S P} (h : l.valid) : l.whisker 1 1 = l := by
    have e : (Component.ty (1 : Ty S) : Component S P) = .plumbing 1 := by
      rw [Component.ty, map_one]
    obtain ⟨cs⟩ := l
    show Layer.mk (normalise (Component.ty 1 :: cs ++ [Component.ty 1])) = ⟨cs⟩
    rw [e, List.cons_append, normalise]
    simp only [↓reduceIte]
    rw [normalise_append_one, h.1]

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

  /-- The checks of `Layer.__init__`. -/
  instance checker [DecidableEq S.Box] : Checker (Layer S P) where
    dom := dom
    cod := cod
    check l := decide l.valid
    typing_iff := ⟨fun h => ⟨decide_eq_true h.1, typing_iff.1 h.2⟩,
      fun h => ⟨of_decide_eq_true h.1, typing_iff.2 h.2⟩⟩

  /-- A box alone is a layer. -/
  theorem typing_box (b : S.Box) :
      ExtrinsicQuiver.Typing (⟨[.box b]⟩ : Layer S P) (S.dom b) (S.cod b) := by
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · simp [boxes, Component.isBox]
    · have h : Typing (P := P) _ _ _ := Typing.cons (.box b) .nil
      rwa [mul_one, mul_one] at h

end Layer

end DisCoLean.Monoidal
