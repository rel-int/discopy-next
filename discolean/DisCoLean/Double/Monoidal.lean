import DisCoLean.Double.Signature

/-!
# Partial double diagrams, the free staircase category

A model of `discopy.double.monoidal.Partial`. A diagram on a signature is a
source staircase and a list of layers, each one box with a staircase on its
left and one on its right, such that the target of each layer is the source
of the next. Two diagrams are equal when they differ by interchanges: two
consecutive layers whose boxes are side by side swap their order.

`Free.twoCat` is the strict 2-category of these diagrams, and `Free.free` the
staircase category of it, through `TwoCategory.ofTwo`. It is the free
staircase category on the signature, `F_sig ⊣ U_sig`: `Free.lift` and
`Free.transpose` are inverse bijections between the morphisms `free S ⟶ C`
and the morphisms of signatures `S ⟶ C.sig` (`transpose_lift`,
`lift_transpose`).

`Free.decompose` says that every cell is built from boxes and identities:
appending a layer is fitting its box inside the target, at the factorisation
`left, dom, right` that the Python writes as `offset = len(left)`.
-/

namespace DisCoLean.Double

universe u

namespace Staircase

variable {O : Type u} {P : Cat.{u, u} O} {G : Cells.{u, u, u} P} (s : Staircase G)

open Classical in
/-- The vertical composite, total: `f` itself when the two do not compose. -/
noncomputable def vc {A B : O} (f g : G.Cell A B) : G.Cell A B :=
  if h : G.tgt f = G.src g then s.vcomp f g h else f

theorem vc_eq {A B : O} (f g : G.Cell A B) (h : G.tgt f = G.src g) : s.vc f g = s.vcomp f g h :=
  dite_eq_left h

theorem src_vc {A B : O} (f g : G.Cell A B) (h : G.tgt f = G.src g) :
    G.src (s.vc f g) = G.src f := by rw [s.vc_eq f g h]; simp

theorem tgt_vc {A B : O} (f g : G.Cell A B) (h : G.tgt f = G.src g) :
    G.tgt (s.vc f g) = G.tgt g := by rw [s.vc_eq f g h]; simp

theorem vc_assoc {A B : O} (f g k : G.Cell A B) (h1 : G.tgt f = G.src g)
    (h2 : G.tgt g = G.src k) : s.vc (s.vc f g) k = s.vc f (s.vc g k) := by
  rw [s.vc_eq f g h1, s.vc_eq g k h2, s.vc_eq _ k (by simp [h2]), s.vc_eq f _ (by simp [h1])]
  exact s.vcomp_assoc _ _ _ _ _ _ _

theorem id_vc {A B : O} (f : G.Cell A B) (S : P.Hom A B) (e : G.src f = S) :
    s.vc (s.id S) f = f := by
  rw [s.vc_eq _ _ (by simp [e])]; exact s.id_vcomp' f S e

theorem vc_id {A B : O} (f : G.Cell A B) (S : P.Hom A B) (e : G.tgt f = S) :
    s.vc f (s.id S) = f := by
  rw [s.vc_eq _ _ (by simp [e])]; exact s.vcomp_id' f S e

theorem W_vc {A B C D : O} (u : P.Hom A B) (f g : G.Cell B C) (v : P.Hom C D)
    (h : G.tgt f = G.src g) : s.W u (s.vc f g) v = s.vc (s.W u f v) (s.W u g v) := by
  rw [s.vc_eq f g h, s.vc_eq _ _ (by simp [h])]; exact s.W_vcomp u f g v _ _

theorem W_swap_vc {A X Y X' Y' B : O} (u : P.Hom A X) (f : G.Cell X Y) (w : P.Hom Y X')
    (g : G.Cell X' Y') (v : P.Hom Y' B) :
    s.vc (s.W u f (w ≫ G.src g ≫ v)) (s.W (u ≫ G.tgt f ≫ w) g v)
      = s.vc (s.W (u ≫ G.src f ≫ w) g v) (s.W u f (w ≫ G.tgt g ≫ v)) := by
  rw [s.vc_eq _ _ (by simp), s.vc_eq _ _ (by simp)]; exact s.W_swap u f w g v _ _

end Staircase

namespace Free

open Signature

variable {S : Signature.{u}}

variable (S) in
/-- One box with a staircase on each side. -/
structure Layer (A B : S.Ob) where
  {X : S.Ob}
  {Y : S.Ob}
  left : S.Stair A X
  box : S.Box X Y
  right : S.Stair Y B

namespace Layer

def src {A B : S.Ob} (l : Layer S A B) : S.Stair A B := l.left ++ S.dom l.box ++ l.right
def tgt {A B : S.Ob} (l : Layer S A B) : S.Stair A B := l.left ++ S.cod l.box ++ l.right

/-- Whiskering a layer on the left. -/
def wl {A A' B : S.Ob} (u : S.Stair A A') (l : Layer S A' B) : Layer S A B :=
  ⟨u ++ l.left, l.box, l.right⟩

/-- Whiskering a layer on the right. -/
def wr {A B B' : S.Ob} (l : Layer S A B) (v : S.Stair B B') : Layer S A B' :=
  ⟨l.left, l.box, l.right ++ v⟩

@[simp] theorem src_wl {A A' B : S.Ob} (u : S.Stair A A') (l : Layer S A' B) :
    (wl u l).src = u ++ l.src := by
  show u ++ l.left ++ S.dom l.box ++ l.right = u ++ (l.left ++ S.dom l.box ++ l.right)
  simp only [Path.append_assoc]
@[simp] theorem tgt_wl {A A' B : S.Ob} (u : S.Stair A A') (l : Layer S A' B) :
    (wl u l).tgt = u ++ l.tgt := by
  show u ++ l.left ++ S.cod l.box ++ l.right = u ++ (l.left ++ S.cod l.box ++ l.right)
  simp only [Path.append_assoc]
@[simp] theorem src_wr {A B B' : S.Ob} (l : Layer S A B) (v : S.Stair B B') :
    (wr l v).src = l.src ++ v := by
  show l.left ++ S.dom l.box ++ (l.right ++ v) = l.left ++ S.dom l.box ++ l.right ++ v
  simp only [Path.append_assoc]
@[simp] theorem tgt_wr {A B B' : S.Ob} (l : Layer S A B) (v : S.Stair B B') :
    (wr l v).tgt = l.tgt ++ v := by
  show l.left ++ S.cod l.box ++ (l.right ++ v) = l.left ++ S.cod l.box ++ l.right ++ v
  simp only [Path.append_assoc]

theorem mk_congr {A B X Y : S.Ob} {l l' : S.Stair A X} {b : S.Box X Y} {r r' : S.Stair Y B}
    (hl : l = l') (hr : r = r') : (⟨l, b, r⟩ : Layer S A B) = ⟨l', b, r'⟩ := by
  subst hl hr; rfl

@[simp] theorem wl_nil {A B : S.Ob} (l : Layer S A B) : wl (.nil A) l = l := by
  cases l; exact mk_congr (Path.nil_append _) rfl

@[simp] theorem wr_nil {A B : S.Ob} (l : Layer S A B) : wr l (.nil B) = l := rfl

@[simp] theorem wl_wl {A A' A'' B : S.Ob} (u : S.Stair A A') (u' : S.Stair A' A'')
    (l : Layer S A'' B) : wl u (wl u' l) = wl (u ++ u') l :=
  mk_congr (Path.append_assoc _ _ _).symm rfl

@[simp] theorem wr_wr {A B B' B'' : S.Ob} (l : Layer S A B) (v : S.Stair B B')
    (v' : S.Stair B' B'') : wr (wr l v) v' = wr l (v ++ v') :=
  mk_congr rfl (Path.append_assoc _ _ _)

theorem wr_wl {A A' B B' : S.Ob} (u : S.Stair A A') (l : Layer S A' B) (v : S.Stair B B') :
    wr (wl u l) v = wl u (wr l v) := rfl

end Layer

/-- The staircase after a list of layers that starts at `s`. -/
def endOf {A B : S.Ob} : S.Stair A B → List (Layer S A B) → S.Stair A B
  | s, [] => s
  | _, l :: L => endOf l.tgt L

/-- The target of each layer is the source of the next. -/
def Chain {A B : S.Ob} : S.Stair A B → List (Layer S A B) → Prop
  | _, [] => True
  | s, l :: L => l.src = s ∧ Chain l.tgt L

@[simp] theorem endOf_nil {A B : S.Ob} (s : S.Stair A B) : endOf s [] = s := rfl
@[simp] theorem endOf_cons {A B : S.Ob} (s : S.Stair A B) (l : Layer S A B) L :
    endOf s (l :: L) = endOf l.tgt L := rfl

theorem endOf_append {A B : S.Ob} (s : S.Stair A B) (L L' : List (Layer S A B)) :
    endOf s (L ++ L') = endOf (endOf s L) L' := by
  induction L generalizing s with
  | nil => rfl
  | cons l L ih => exact ih _

theorem chain_append {A B : S.Ob} (s : S.Stair A B) (L L' : List (Layer S A B)) :
    Chain s (L ++ L') ↔ Chain s L ∧ Chain (endOf s L) L' := by
  induction L generalizing s with
  | nil => simp [Chain]
  | cons l L ih => simp only [List.cons_append, Chain, ih, endOf_cons, and_assoc]

theorem endOf_wl {A A' B : S.Ob} (u : S.Stair A A') (s : S.Stair A' B) (L : List (Layer S A' B)) :
    endOf (u ++ s) (L.map (Layer.wl u)) = u ++ endOf s L := by
  induction L generalizing s with
  | nil => rfl
  | cons l L ih => simp only [List.map_cons, endOf_cons, Layer.tgt_wl, ih]

theorem endOf_wr {A B B' : S.Ob} (s : S.Stair A B) (v : S.Stair B B') (L : List (Layer S A B)) :
    endOf (s ++ v) (L.map (Layer.wr · v)) = endOf s L ++ v := by
  induction L generalizing s with
  | nil => rfl
  | cons l L ih => simp only [List.map_cons, endOf_cons, Layer.tgt_wr, ih]

theorem chain_wl {A A' B : S.Ob} (u : S.Stair A A') (s : S.Stair A' B) (L : List (Layer S A' B))
    (h : Chain s L) : Chain (u ++ s) (L.map (Layer.wl u)) := by
  induction L generalizing s with
  | nil => trivial
  | cons l L ih => exact ⟨by simp [h.1], by simpa using ih _ h.2⟩

theorem chain_wr {A B B' : S.Ob} (s : S.Stair A B) (v : S.Stair B B') (L : List (Layer S A B))
    (h : Chain s L) : Chain (s ++ v) (L.map (Layer.wr · v)) := by
  induction L generalizing s with
  | nil => trivial
  | cons l L ih => exact ⟨by simp [h.1], by simpa using ih _ h.2⟩

variable (S) in
/-- A diagram: a source and a chain of layers. -/
structure Diagram (A B : S.Ob) where
  src : S.Stair A B
  layers : List (Layer S A B)
  chain : Chain src layers

namespace Diagram

def tgt {A B : S.Ob} (d : Diagram S A B) : S.Stair A B := endOf d.src d.layers

theorem ext' {A B : S.Ob} {d d' : Diagram S A B} (h1 : d.src = d'.src)
    (h2 : d.layers = d'.layers) : d = d' := by
  cases d; cases d'; simp only at h1 h2; subst h1 h2; rfl

/-- The identity: no layer. -/
def id {A B : S.Ob} (s : S.Stair A B) : Diagram S A B := ⟨s, [], trivial⟩

/-- Vertical composition: the layers of one then of the other. -/
def concat {A B : S.Ob} (d d' : Diagram S A B) (h : d.tgt = d'.src) : Diagram S A B :=
  ⟨d.src, d.layers ++ d'.layers, (chain_append _ _ _).2 ⟨d.chain, by
    rw [show endOf d.src d.layers = d'.src from h]; exact d'.chain⟩⟩

def wl {A A' B : S.Ob} (u : S.Stair A A') (d : Diagram S A' B) : Diagram S A B :=
  ⟨u ++ d.src, d.layers.map (Layer.wl u), chain_wl u _ _ d.chain⟩

def wr {A B B' : S.Ob} (d : Diagram S A B) (v : S.Stair B B') : Diagram S A B' :=
  ⟨d.src ++ v, d.layers.map (Layer.wr · v), chain_wr _ v _ d.chain⟩

end Diagram

/-- Two consecutive layers whose boxes are side by side, `b` on the left, and
the same two boxes in the other order. -/
def Swap {A B : S.Ob} (l1 l2 l2' l1' : Layer S A B) : Prop :=
  ∃ (X Y X' Y' : S.Ob) (u : S.Stair A X) (b : S.Box X Y) (w : S.Stair Y X')
    (b' : S.Box X' Y') (v : S.Stair Y' B),
    l1 = ⟨u, b, w ++ S.dom b' ++ v⟩ ∧ l2 = ⟨u ++ S.cod b ++ w, b', v⟩ ∧
    l2' = ⟨u ++ S.dom b ++ w, b', v⟩ ∧ l1' = ⟨u, b, w ++ S.cod b' ++ v⟩

/-- The equivalence of lists of layers generated by interchanges. -/
inductive Interchanged {A B : S.Ob} : List (Layer S A B) → List (Layer S A B) → Prop
  | swap (L1 L2 : List (Layer S A B)) (l1 l2 l2' l1' : Layer S A B) :
      Swap l1 l2 l2' l1' → Interchanged (L1 ++ l1 :: l2 :: L2) (L1 ++ l2' :: l1' :: L2)
  | refl (L : List (Layer S A B)) : Interchanged L L
  | symm {L L' : List (Layer S A B)} : Interchanged L L' → Interchanged L' L
  | trans {L L' L'' : List (Layer S A B)} :
      Interchanged L L' → Interchanged L' L'' → Interchanged L L''

namespace Interchanged

variable {A B : S.Ob}

theorem append_left (L0 : List (Layer S A B)) {L L' : List (Layer S A B)}
    (h : Interchanged L L') : Interchanged (L0 ++ L) (L0 ++ L') := by
  induction h with
  | swap L1 L2 l1 l2 l2' l1' hs =>
    have := swap (L0 ++ L1) L2 l1 l2 l2' l1' hs
    simpa only [List.append_assoc] using this
  | refl => exact refl _
  | symm _ ih => exact symm ih
  | trans _ _ ih1 ih2 => exact trans ih1 ih2

theorem append_right (L0 : List (Layer S A B)) {L L' : List (Layer S A B)}
    (h : Interchanged L L') : Interchanged (L ++ L0) (L' ++ L0) := by
  induction h with
  | swap L1 L2 l1 l2 l2' l1' hs =>
    have := swap L1 (L2 ++ L0) l1 l2 l2' l1' hs
    simpa only [List.append_assoc, List.cons_append] using this
  | refl => exact refl _
  | symm _ ih => exact symm ih
  | trans _ _ ih1 ih2 => exact trans ih1 ih2

theorem cons (l : Layer S A B) {L L' : List (Layer S A B)} (h : Interchanged L L') :
    Interchanged (l :: L) (l :: L') := append_left [l] h

theorem map_wl {A' : S.Ob} (u : S.Stair A A') {L L' : List (Layer S A' B)}
    (h : Interchanged L L') : Interchanged (L.map (Layer.wl u)) (L'.map (Layer.wl u)) := by
  induction h with
  | swap L1 L2 l1 l2 l2' l1' hs =>
    obtain ⟨X, Y, X', Y', u0, b, w, b', v, e1, e2, e3, e4⟩ := hs
    simp only [List.map_append, List.map_cons]
    refine swap _ _ _ _ _ _ ⟨X, Y, X', Y', u ++ u0, b, w, b', v, ?_, ?_, ?_, ?_⟩ <;>
      subst e1 e2 e3 e4 <;> exact Layer.mk_congr (by simp) rfl
  | refl => exact refl _
  | symm _ ih => exact symm ih
  | trans _ _ ih1 ih2 => exact trans ih1 ih2

theorem map_wr {B' : S.Ob} (v : S.Stair B B') {L L' : List (Layer S A B)}
    (h : Interchanged L L') : Interchanged (L.map (Layer.wr · v)) (L'.map (Layer.wr · v)) := by
  induction h with
  | swap L1 L2 l1 l2 l2' l1' hs =>
    obtain ⟨X, Y, X', Y', u0, b, w, b', v0, e1, e2, e3, e4⟩ := hs
    simp only [List.map_append, List.map_cons]
    refine swap _ _ _ _ _ _ ⟨X, Y, X', Y', u0, b, w, b', v0 ++ v, ?_, ?_, ?_, ?_⟩ <;>
      subst e1 e2 e3 e4 <;> exact Layer.mk_congr rfl (by simp)
  | refl => exact refl _
  | symm _ ih => exact symm ih
  | trans _ _ ih1 ih2 => exact trans ih1 ih2

/-- Interchanges keep the last staircase. -/
theorem endOf_eq {L L' : List (Layer S A B)} (h : Interchanged L L') (s : S.Stair A B) :
    endOf s L = endOf s L' := by
  induction h generalizing s with
  | swap L1 L2 l1 l2 l2' l1' hs =>
    obtain ⟨X, Y, X', Y', u0, b, w, b', v, e1, e2, e3, e4⟩ := hs
    subst e1 e2 e3 e4
    simp only [endOf_append, endOf_cons, Layer.tgt, Path.append_assoc]
  | refl => rfl
  | symm _ ih => exact (ih s).symm
  | trans _ _ ih1 ih2 => exact (ih1 s).trans (ih2 s)

/-- Interchanges keep chains. -/
theorem chain_iff {L L' : List (Layer S A B)} (h : Interchanged L L') (s : S.Stair A B) :
    Chain s L ↔ Chain s L' := by
  induction h generalizing s with
  | swap L1 L2 l1 l2 l2' l1' hs =>
    obtain ⟨X, Y, X', Y', u0, b, w, b', v, e1, e2, e3, e4⟩ := hs
    subst e1 e2 e3 e4
    simp only [chain_append, Chain, Layer.src, Layer.tgt, Path.append_assoc]
  | refl => exact Iff.rfl
  | symm _ ih => exact (ih s).symm
  | trans _ _ ih1 ih2 => exact (ih1 s).trans (ih2 s)

/-- A layer of one diagram goes past all the layers of another on its right. -/
theorem past {A' C : S.Ob} (l : Layer S A A') (sg : S.Stair A' C) (Lg : List (Layer S A' C))
    (hg : Chain sg Lg) :
    Interchanged (Layer.wr l sg :: Lg.map (Layer.wl l.tgt))
      (Lg.map (Layer.wl l.src) ++ [Layer.wr l (endOf sg Lg)]) := by
  induction Lg generalizing sg with
  | nil => exact refl _
  | cons l' Lg ih =>
    have hs : Swap (Layer.wr l sg) (Layer.wl l.tgt l') (Layer.wl l.src l') (Layer.wr l l'.tgt) := by
      refine ⟨_, _, _, _, l.left, l.box, l.right ++ l'.left, l'.box, l'.right, ?_, ?_, ?_, ?_⟩
      · exact Layer.mk_congr rfl (by simp [← hg.1, Layer.src])
      · exact Layer.mk_congr (by simp [Layer.tgt]) rfl
      · exact Layer.mk_congr (by simp [Layer.src]) rfl
      · exact Layer.mk_congr rfl (by simp [Layer.tgt])
    exact trans (swap [] _ _ _ _ _ hs) (cons _ (ih _ hg.2))

/-- The layers of two diagrams side by side, in either order. -/
theorem block {A' C : S.Ob} (sf : S.Stair A A') (Lf : List (Layer S A A')) (hf : Chain sf Lf)
    (sg : S.Stair A' C) (Lg : List (Layer S A' C)) (hg : Chain sg Lg) :
    Interchanged (Lf.map (Layer.wr · sg) ++ Lg.map (Layer.wl (endOf sf Lf)))
      (Lg.map (Layer.wl sf) ++ Lf.map (Layer.wr · (endOf sg Lg))) := by
  induction Lf generalizing sf with
  | nil => simpa using refl _
  | cons l Lf ih =>
    have h1 := cons (Layer.wr l sg) (ih _ hf.2)
    have h2 := append_right (Lf.map (Layer.wr · (endOf sg Lg))) (past l sg Lg hg)
    simp only [List.map_cons, List.cons_append, endOf_cons] at h1 ⊢
    rw [← hf.1]
    refine trans h1 ?_
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2

end Interchanged

/-- Diagrams with the same source whose layers differ by interchanges. -/
def Rel {A B : S.Ob} (d d' : Diagram S A B) : Prop :=
  d.src = d'.src ∧ Interchanged d.layers d'.layers

variable (S) in
/-- The cells of the free staircase category: diagrams up to interchange. -/
def cells : Cells.{u, u, u} (Path.cat (Step S.V S.H)) where
  Cell A B := Quot (@Rel S A B)
  src := Quot.lift Diagram.src (fun _ _ h => h.1)
  tgt := Quot.lift Diagram.tgt (fun d d' h => by
    show endOf d.src d.layers = endOf d'.src d'.layers
    rw [← h.1]; exact h.2.endOf_eq d.src)

/-- The class of a diagram. -/
def mk {A B : S.Ob} (d : Diagram S A B) : (cells S).Cell A B := Quot.mk _ d

@[simp] theorem src_mk {A B : S.Ob} (d : Diagram S A B) : (cells S).src (mk d) = d.src := rfl
@[simp] theorem tgt_mk {A B : S.Ob} (d : Diagram S A B) : (cells S).tgt (mk d) = d.tgt := rfl

theorem mk_eq {A B : S.Ob} {d d' : Diagram S A B} (h1 : d.src = d'.src)
    (h2 : Interchanged d.layers d'.layers) : mk d = mk d' := Quot.sound ⟨h1, h2⟩

theorem mk_eq' {A B : S.Ob} {d d' : Diagram S A B} (h1 : d.src = d'.src)
    (h2 : d.layers = d'.layers) : mk d = mk d' := congrArg mk (Diagram.ext' h1 h2)

theorem ind {A B : S.Ob} {p : (cells S).Cell A B → Prop} (mk : ∀ d, p (Free.mk d)) (c) : p c :=
  Quot.ind mk c

section

open Classical

/-- Vertical composition, defined on classes. -/
noncomputable def vcomp {A B : S.Ob} (f g : (cells S).Cell A B)
    (_ : (cells S).tgt f = (cells S).src g) : (cells S).Cell A B :=
  Quot.lift (fun d => Quot.lift
    (fun d' => if h : d.tgt = d'.src then mk (Diagram.concat d d' h) else mk d)
    (fun d1 d2 r => by
      by_cases h : d.tgt = d1.src
      · rw [dite_eq_left h, dite_eq_left (h.trans r.1)]
        exact mk_eq rfl (r.2.append_left _)
      · rw [dite_eq_right h, dite_eq_right (fun h' => h (h'.trans r.1.symm))]) g)
    (fun d1 d2 r => by
      induction g using ind with
      | mk d' =>
        show (if h : d1.tgt = d'.src then _ else _) = (if h : d2.tgt = d'.src then _ else _)
        have e : d1.tgt = d2.tgt := by
          show endOf d1.src d1.layers = endOf d2.src d2.layers
          rw [← r.1]; exact r.2.endOf_eq d1.src
        by_cases h : d1.tgt = d'.src
        · rw [dite_eq_left h, dite_eq_left (e ▸ h)]
          exact mk_eq r.1 (r.2.append_right _)
        · rw [dite_eq_right h, dite_eq_right (fun h' => h (e.trans h'))]
          exact Quot.sound r) f

theorem vcomp_mk {A B : S.Ob} (d d' : Diagram S A B)
    (h : (cells S).tgt (mk d) = (cells S).src (mk d')) :
    vcomp (mk d) (mk d') h = mk (Diagram.concat d d' h) := by
  show (if h : d.tgt = d'.src then _ else _) = _
  rw [dite_eq_left (show d.tgt = d'.src from h)]

end

/-- Whiskering on the left, defined on classes. -/
def wl {A A' B : S.Ob} (u : S.Stair A A') (f : (cells S).Cell A' B) : (cells S).Cell A B :=
  Quot.lift (fun d => mk (Diagram.wl u d)) (fun _ _ r =>
    mk_eq (congrArg (u ++ ·) r.1) (r.2.map_wl u)) f

/-- Whiskering on the right, defined on classes. -/
def wr {A B B' : S.Ob} (f : (cells S).Cell A B) (v : S.Stair B B') : (cells S).Cell A B' :=
  Quot.lift (fun d => mk (Diagram.wr d v)) (fun _ _ r =>
    mk_eq (congrArg (· ++ v) r.1) (r.2.map_wr v)) f

@[simp] theorem src_wl {A A' B : S.Ob} (u : S.Stair A A') (f : (cells S).Cell A' B) :
    (cells S).src (wl u f) = u ++ (cells S).src f := by induction f using ind; rfl
@[simp] theorem tgt_wl {A A' B : S.Ob} (u : S.Stair A A') (f : (cells S).Cell A' B) :
    (cells S).tgt (wl u f) = u ++ (cells S).tgt f := by
  induction f using ind; exact endOf_wl _ _ _
@[simp] theorem src_wr {A B B' : S.Ob} (f : (cells S).Cell A B) (v : S.Stair B B') :
    (cells S).src (wr f v) = (cells S).src f ++ v := by induction f using ind; rfl
@[simp] theorem tgt_wr {A B B' : S.Ob} (f : (cells S).Cell A B) (v : S.Stair B B') :
    (cells S).tgt (wr f v) = (cells S).tgt f ++ v := by
  induction f using ind; exact endOf_wr _ _ _

@[simp] theorem wl_mk {A A' B : S.Ob} (u : S.Stair A A') (d : Diagram S A' B) :
    wl u (mk d) = mk (Diagram.wl u d) := rfl
@[simp] theorem wr_mk {A B B' : S.Ob} (d : Diagram S A B) (v : S.Stair B B') :
    wr (mk d) v = mk (Diagram.wr d v) := rfl

variable (S) in
/-- The strict 2-category of diagrams up to interchange. -/
noncomputable def twoCat : TwoCategory (cells S) where
  id s := mk (Diagram.id s)
  vcomp := vcomp
  whiskerLeft := wl
  whiskerRight := wr
  src_id _ := rfl
  tgt_id _ := rfl
  src_vcomp f g h := by
    induction f using ind; induction g using ind
    rw [vcomp_mk]; rfl
  tgt_vcomp f g h := by
    induction f using ind; induction g using ind
    rw [vcomp_mk]
    exact (endOf_append _ _ _).trans (congrArg (endOf · _) h)
  src_whiskerLeft u f := by induction f using ind; rfl
  tgt_whiskerLeft u f := by induction f using ind; exact endOf_wl _ _ _
  src_whiskerRight f v := by induction f using ind; rfl
  tgt_whiskerRight f v := by induction f using ind; exact endOf_wr _ _ _
  id_vcomp f h := by
    induction f using ind with
    | mk d => exact (vcomp_mk _ d h).trans (mk_eq' rfl rfl)
  vcomp_id f h := by
    induction f using ind with
    | mk d => exact (vcomp_mk d _ h).trans (mk_eq' rfl (List.append_nil _))
  vcomp_assoc f g k h1 h2 h3 h4 := by
    induction f using ind with
    | mk d1 => induction g using ind with
      | mk d2 => induction k using ind with
        | mk d3 =>
          simp only [vcomp_mk]
          exact mk_eq' rfl (List.append_assoc _ _ _)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_vcomp u f g h h' := by
    induction f using ind with
    | mk d1 => induction g using ind with
      | mk d2 =>
        simp only [vcomp_mk, wl_mk]
        exact mk_eq' rfl (List.map_append ..)
  id_whiskerLeft f := by
    induction f using ind with
    | mk d =>
      exact mk_eq' (Path.nil_append _)
        (by simp [Diagram.wl, show Layer.wl (.nil _) = (fun l : Layer S _ _ => l) from
          funext Layer.wl_nil])
  comp_whiskerLeft u u' f := by
    induction f using ind with
    | mk d => exact mk_eq' (Path.append_assoc _ _ _) (by simp [Diagram.wl])
  id_whiskerRight _ _ := rfl
  vcomp_whiskerRight f g h v h' := by
    induction f using ind with
    | mk d1 => induction g using ind with
      | mk d2 =>
        simp only [vcomp_mk, wr_mk]
        exact mk_eq' rfl (List.map_append ..)
  whiskerRight_id f := by
    induction f using ind with
    | mk d => exact mk_eq' rfl (by simp [Diagram.wr])
  whiskerRight_comp f v v' := by
    induction f using ind with
    | mk d => exact mk_eq' (Path.append_assoc _ _ _).symm (by simp [Diagram.wr])
  whisker_assoc u f v := by
    induction f using ind with
    | mk d => exact mk_eq' (Path.append_assoc _ _ _) (by simp [Diagram.wl, Diagram.wr, Layer.wr_wl])
  whisker_exchange f g h1 h2 := by
    induction f using ind with
    | mk d => induction g using ind with
      | mk e =>
        simp only [wl_mk, wr_mk, vcomp_mk]
        exact mk_eq rfl (Interchanged.block d.src d.layers d.chain e.src e.layers e.chain).symm

theorem Path.map_congr' {O O' : Type u} {E : O → O → Type u} {E' : O' → O' → Type u}
    (ob : O → O') {f g : ∀ {A B : O}, E A B → E' (ob A) (ob B)}
    (h : ∀ {A B : O} (e : E A B), f e = g e) {A B : O} (p : Path E A B) :
    Path.map ob f p = Path.map ob g p := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    exact (congrArg (fun q => Path.cons q (f e)) ih).trans (congrArg (Path.cons _) (h e))

theorem Path.fold_congr' {O O' : Type u} {E : O → O → Type u} (C : Cat.{u, u} O')
    (ob : O → O') {f g : ∀ {A B : O}, E A B → C.Hom (ob A) (ob B)}
    (h : ∀ {A B : O} (e : E A B), f e = g e) {A B : O} (p : Path E A B) :
    Path.fold C ob f p = Path.fold C ob g p := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    exact (congrArg (fun q => C.comp q (f e)) ih).trans (congrArg (C.comp _) (h e))

/-- The free staircase category on a signature: free categories of arrows,
proarrows and staircases, and diagrams up to interchange as cells. -/
@[reducible] noncomputable def free (S : Signature.{u}) : StaircaseCat.{u} where
  Ob := S.Ob
  V := Path.cat S.V
  H := Path.cat S.H
  P := Path.cat (Step S.V S.H)
  iV := ⟨Path.map (fun A => A) (fun x => (Sum.inl x : Step S.V S.H _ _)), fun _ => rfl, fun p q => Path.map_append _ _ p q⟩
  iH := ⟨Path.map (fun A => A) (fun y => (Sum.inr y : Step S.V S.H _ _)), fun _ => rfl, fun p q => Path.map_append _ _ p q⟩
  G := cells S
  S := (twoCat S).ofTwo

/-- A box as a diagram: one layer, with empty staircases on its sides. -/
def genD {A B : S.Ob} (b : S.Box A B) : Diagram S A B :=
  ⟨S.dom b, [⟨.nil A, b, .nil B⟩], ⟨by simp [Layer.src], trivial⟩⟩

/-- A box as a cell. -/
def gen {A B : S.Ob} (b : S.Box A B) : (cells S).Cell A B := mk (genD b)

@[simp] theorem src_gen {A B : S.Ob} (b : S.Box A B) : (cells S).src (gen b) = S.dom b := rfl
@[simp] theorem tgt_gen {A B : S.Ob} (b : S.Box A B) : (cells S).tgt (gen b) = S.cod b := by
  show Path.nil A ++ S.cod b ++ Path.nil B = _; simp
@[simp] theorem tgt_genD {A B : S.Ob} (b : S.Box A B) : (genD b).tgt = S.cod b := tgt_gen b

theorem free_inside {A B C D : S.Ob} (f : (cells S).Cell A D) (g : (cells S).Cell B C)
    (u : S.Stair A B) (m : S.Stair B C) (v : S.Stair C D) hf hg :
    (twoCat S).ofTwo.inside f g u m v hf hg = vcomp f (wl u (wr g v)) (by simp [hf, hg]) := rfl

theorem free_vcomp {A B : S.Ob} (f g : (cells S).Cell A B) h :
    (twoCat S).ofTwo.vcomp f g h = vcomp f g h := by
  have e : wl (.nil A) (wr g (.nil B)) = g := (twoCat S).W_one g
  simp only [Staircase.vcomp, free_inside, e]

theorem free_W {A B C D : S.Ob} (u : S.Stair A B) (f : (cells S).Cell B C) (v : S.Stair C D) :
    (twoCat S).ofTwo.W u f v = wl u (wr f v) := by
  simp only [Staircase.W, free_inside]
  exact (twoCat S).id_vcomp' (wl u (wr f v)) _ (by simp)

/-- A diagram is its first layer, i.e. its box whiskered, then the rest. -/
theorem mk_cons {A B : S.Ob} (s : S.Stair A B) (l : Layer S A B) (L : List (Layer S A B))
    (h : Chain s (l :: L)) :
    mk ⟨s, l :: L, h⟩ = (free S).S.vcomp ((free S).S.W l.left (gen l.box) l.right)
      (mk ⟨l.tgt, L, h.2⟩) (by simp [Layer.tgt]) := by
  simp only [free_vcomp, free_W, gen, wr_mk, wl_mk]
  rw [vcomp_mk]
  refine mk_eq' (h.1.symm.trans (by simp [Layer.src]; rfl)) ?_
  cases l; simp [Diagram.concat, Diagram.wl, Diagram.wr, Layer.wl, Layer.wr, genD]

theorem chain_snoc {A B : S.Ob} {s : S.Stair A B} {L : List (Layer S A B)} {l : Layer S A B}
    (h : Chain s (L ++ [l])) : l.src = endOf s L :=
  ((chain_append _ _ _).1 h).2.1

/-- Appending a layer is fitting its box inside the target, at the offset
`len(left)` of the Python. -/
theorem mk_snoc {A B : S.Ob} (s : S.Stair A B) (L : List (Layer S A B)) (l : Layer S A B)
    (h : Chain s (L ++ [l])) :
    mk ⟨s, L ++ [l], h⟩ = (free S).S.inside (mk ⟨s, L, ((chain_append _ _ _).1 h).1⟩) (gen l.box)
      l.left (S.dom l.box) l.right
      ((chain_snoc h).symm.trans (by simp [Layer.src])) rfl := by
  refine Eq.trans ?_ ((vcomp_mk ⟨s, L, ((chain_append _ _ _).1 h).1⟩ (Diagram.wl l.left (Diagram.wr (genD l.box) l.right))
    (show endOf s L = l.left ++ (S.dom l.box ++ l.right) from
      (chain_snoc h).symm.trans (Path.append_assoc _ _ _))).symm)
  refine mk_eq' rfl ?_
  cases l; simp [Diagram.concat, Diagram.wl, Diagram.wr, Layer.wl, Layer.wr, genD]

/-! ## Printing and evaluating -/

variable (S) in
/-- A cell as the Python prints it: an identity, then one box at a time fitted
inside the target, at the factorisation `left, dom, right` of a layer, which
the Python writes `offset = len(left)`. -/
inductive Term (A B : S.Ob)
  | id (s : S.Stair A B)
  | fit (t : Term A B) (l : Layer S A B)

/-- Evaluation on raw diagrams, with no interchange: a fit appends a layer. -/
def Term.raw {A B : S.Ob} : Term S A B → S.Stair A B × List (Layer S A B)
  | .id s => (s, [])
  | .fit t l => (t.raw.1, t.raw.2 ++ [l])

open Classical in
/-- Evaluation in the free staircase category. -/
noncomputable def Term.eval {A B : S.Ob} : Term S A B → (cells S).Cell A B
  | .id s => (free S).S.id s
  | .fit t l => if h : (cells S).tgt t.eval = l.src then
      (free S).S.inside t.eval (gen l.box) l.left (S.dom l.box) l.right
        (h.trans (Path.append_assoc _ _ _)) rfl
    else t.eval

/-- Printing a diagram: the identity on its source, then its layers in order. -/
def Diagram.print {A B : S.Ob} (d : Diagram S A B) : Term S A B :=
  d.layers.foldl Term.fit (.id d.src)

theorem raw_foldl {A B : S.Ob} (L : List (Layer S A B)) (t : Term S A B) :
    (L.foldl Term.fit t).raw = (t.raw.1, t.raw.2 ++ L) := by
  induction L generalizing t with
  | nil => simp
  | cons l L ih => rw [List.foldl_cons, ih]; simp [Term.raw]

/-- `eval(str(f)) == f` on the nose: printing a diagram with one box per layer
and evaluating the result, layer by layer and with no interchange, gives back
its source and its layers. -/
theorem raw_print {A B : S.Ob} (d : Diagram S A B) : d.print.raw = (d.src, d.layers) := by
  simp [Diagram.print, raw_foldl, Term.raw]

theorem eval_foldl {A B : S.Ob} (s : S.Stair A B) (L : List (Layer S A B)) :
    ∀ (P : List (Layer S A B)) (hP : Chain s P) (t : Term S A B), t.eval = mk ⟨s, P, hP⟩ →
      ∀ h : Chain s (P ++ L), (L.foldl Term.fit t).eval = mk ⟨s, P ++ L, h⟩ := by
  induction L with
  | nil => intro P hP t ht h; exact ht.trans (mk_eq' rfl (List.append_nil P).symm)
  | cons l L ih =>
    intro P hP t ht h
    have h' : Chain s (P ++ [l]) := ((chain_append _ _ _).1 (by simpa using h)).1
    have hc : (cells S).tgt t.eval = l.src := by rw [ht]; exact (chain_snoc h').symm
    have e : (Term.fit t l).eval = mk ⟨s, P ++ [l], h'⟩ := by
      rw [Term.eval, dite_eq_left hc]
      exact (Staircase.inside_congr _ ht rfl rfl rfl rfl).trans (mk_snoc s P l h').symm
    rw [List.foldl_cons]
    exact (ih (P ++ [l]) h' _ e (by simpa using h)).trans (mk_eq' rfl (by simp))

/-- Every cell of the free staircase category is built from identities and
boxes by fits: evaluating a diagram's printed term gives its class. -/
theorem eval_print {A B : S.Ob} (d : Diagram S A B) : d.print.eval = mk d :=
  (eval_foldl d.src d.layers [] trivial (.id d.src) rfl (by simpa using d.chain)).trans
    (mk_eq' rfl (by simp))

theorem decompose {A B : S.Ob} (c : (cells S).Cell A B) : ∃ t : Term S A B, t.eval = c := by
  induction c using ind with
  | mk d => exact ⟨d.print, eval_print d⟩

variable {C : StaircaseCat.{u}}

section lift

variable (φ : Signature.Hom S C.sig)

/-- The functor on staircases of a morphism of signatures. -/
def P (φ : Signature.Hom S C.sig) {A B : S.Ob} (p : S.Stair A B) : C.P.Hom (φ.ob A) (φ.ob B) :=
  Path.fold C.P φ.ob (fun e => C.evStep (Step.map φ.ob φ.V φ.H e)) p

@[simp] theorem P_append {A B D : S.Ob} (p : S.Stair A B) (q : S.Stair B D) :
    P φ (p ++ q) = P φ p ≫ P φ q := Path.fold_append _ _ _ p q

@[simp] theorem P_nil (A : S.Ob) : P φ (.nil A) = C.P.id (φ.ob A) := rfl

theorem ev_map {A B : S.Ob} (p : S.Stair A B) :
    C.ev (Path.map φ.ob (Step.map φ.ob φ.V φ.H) p) = P φ p :=
  Path.fold_map C.P _ _ _ _ p

/-- The image of a layer: its box whiskered by the images of its sides. -/
def layerCell {A B : S.Ob} (l : Layer S A B) : C.G.Cell (φ.ob A) (φ.ob B) :=
  C.S.W (P φ l.left) (φ.box l.box).2.2.1 (P φ l.right)

@[simp] theorem src_layerCell {A B : S.Ob} (l : Layer S A B) :
    C.G.src (layerCell φ l) = P φ l.src := by
  have e : C.ev (φ.box l.box).1 = P φ (S.dom l.box) :=
    (congrArg C.ev (φ.dom_box l.box)).trans (ev_map φ _)
  refine (C.S.src_W _ _ _).trans ?_
  rw [(φ.box l.box).2.2.2.1, e]
  simp [Layer.src]

@[simp] theorem tgt_layerCell {A B : S.Ob} (l : Layer S A B) :
    C.G.tgt (layerCell φ l) = P φ l.tgt := by
  have e : C.ev (φ.box l.box).2.1 = P φ (S.cod l.box) :=
    (congrArg C.ev (φ.cod_box l.box)).trans (ev_map φ _)
  refine (C.S.tgt_W _ _ _).trans ?_
  rw [(φ.box l.box).2.2.2.2, e]
  simp [Layer.tgt]

/-- The image of a chain of layers: the composite of their images. -/
noncomputable def evalT {A B : S.Ob} : S.Stair A B → List (Layer S A B) → C.G.Cell (φ.ob A) (φ.ob B)
  | s, [] => C.S.id (P φ s)
  | _, l :: L => C.S.vc (layerCell φ l) (evalT l.tgt L)

theorem src_tgt_evalT {A B : S.Ob} (L : List (Layer S A B)) (s : S.Stair A B) (h : Chain s L) :
    C.G.src (evalT φ s L) = P φ s ∧ C.G.tgt (evalT φ s L) = P φ (endOf s L) := by
  induction L generalizing s with
  | nil => exact ⟨C.S.src_id _, C.S.tgt_id _⟩
  | cons l L ih =>
    have ih' := ih l.tgt h.2
    have c : C.G.tgt (layerCell φ l) = C.G.src (evalT φ l.tgt L) := by simp [ih'.1]
    refine ⟨(C.S.src_vc _ _ c).trans (by simp [h.1]), (C.S.tgt_vc _ _ c).trans ih'.2⟩

theorem evalT_append {A B : S.Ob} (L L' : List (Layer S A B)) (s : S.Stair A B)
    (h : Chain s (L ++ L')) :
    evalT φ s (L ++ L') = C.S.vc (evalT φ s L) (evalT φ (endOf s L) L') := by
  obtain ⟨hL, hL'⟩ := (chain_append _ _ _).1 h
  induction L generalizing s with
  | nil => exact (C.S.id_vc _ _ (src_tgt_evalT φ L' s hL').1).symm
  | cons l L ih =>
    show C.S.vc _ (evalT φ l.tgt (L ++ L')) = C.S.vc (C.S.vc _ (evalT φ l.tgt L)) _
    rw [ih l.tgt ((chain_append _ _ _).2 ⟨hL.2, hL'⟩) hL.2 hL']
    refine (C.S.vc_assoc _ _ _ ?_ ?_).symm
    · simp [(src_tgt_evalT φ L l.tgt hL.2).1]
    · rw [(src_tgt_evalT φ L l.tgt hL.2).2]
      exact (src_tgt_evalT φ L' (endOf l.tgt L) hL').1.symm

theorem evalT_swap {A B : S.Ob} (s : S.Stair A B) (l1 l2 l2' l1' : Layer S A B)
    (L : List (Layer S A B)) (hs : Swap l1 l2 l2' l1') (h : Chain s (l1 :: l2 :: L)) :
    evalT φ s (l1 :: l2 :: L) = evalT φ s (l2' :: l1' :: L) := by
  have hi := Interchanged.swap [] L l1 l2 l2' l1' hs
  have h' : Chain s (l2' :: l1' :: L) := (hi.chain_iff s).1 h
  have e := evalT_append φ [l1, l2] L s h
  have e' := evalT_append φ [l2', l1'] L s h'
  have hend : endOf s [l1, l2] = endOf s [l2', l1'] := by
    have := hi.endOf_eq s
    simp only [List.nil_append, endOf_cons] at this ⊢
    obtain ⟨X, Y, X', Y', u0, b, w, b', v, e1, e2, e3, e4⟩ := hs
    subst e1 e2 e3 e4
    simp [Layer.tgt]
  simp only [List.cons_append, List.nil_append] at e e'
  rw [e, e', hend]
  congr 1
  obtain ⟨X, Y, X', Y', u0, b, w, b', v, e1, e2, e3, e4⟩ := hs
  subst e1 e2 e3 e4
  show C.S.vc (layerCell φ _) (C.S.vc (layerCell φ _) (C.S.id _))
    = C.S.vc (layerCell φ _) (C.S.vc (layerCell φ _) (C.S.id _))
  rw [C.S.vc_id _ _ (by simp), C.S.vc_id _ _ (by simp)]
  simp only [layerCell, P_append]
  have hb := (φ.box b).2.2.2
  have hb' := (φ.box b').2.2.2
  have ed : C.ev (φ.box b').1 = P φ (S.dom b') :=
    (congrArg C.ev (φ.dom_box b')).trans (ev_map φ _)
  have ec : C.ev (φ.box b).2.1 = P φ (S.cod b) :=
    (congrArg C.ev (φ.cod_box b)).trans (ev_map φ _)
  have ed' : C.ev (φ.box b).1 = P φ (S.dom b) :=
    (congrArg C.ev (φ.dom_box b)).trans (ev_map φ _)
  have ec' : C.ev (φ.box b').2.1 = P φ (S.cod b') :=
    (congrArg C.ev (φ.cod_box b')).trans (ev_map φ _)
  have := C.S.W_swap_vc (P φ u0) (φ.box b).2.2.1 (P φ w) (φ.box b').2.2.1 (P φ v)
  rw [hb'.1.trans ed, hb.2.trans ec, hb.1.trans ed', hb'.2.trans ec'] at this
  simpa only [C.P.assoc'] using this

theorem evalT_interchanged {A B : S.Ob} {L L' : List (Layer S A B)} (hi : Interchanged L L')
    (s : S.Stair A B) (h : Chain s L) : evalT φ s L = evalT φ s L' := by
  induction hi generalizing s with
  | swap L1 L2 l1 l2 l2' l1' hs =>
    have h' := ((Interchanged.swap L1 L2 _ _ _ _ hs).chain_iff s).1 h
    rw [evalT_append φ _ _ s h, evalT_append φ _ _ s h',
      evalT_swap φ _ _ _ _ _ _ hs ((chain_append _ _ _).1 h).2]
  | refl => rfl
  | symm hi ih => exact (ih s ((hi.chain_iff s).2 h)).symm
  | trans hi1 _ ih1 ih2 => exact (ih1 s h).trans (ih2 s ((hi1.chain_iff s).1 h))

theorem evalT_W {A A' B B' : S.Ob} (u : S.Stair A A') (v : S.Stair B B') (s : S.Stair A' B)
    (L : List (Layer S A' B)) (h : Chain s L) :
    evalT φ (u ++ (s ++ v)) ((L.map (Layer.wr · v)).map (Layer.wl u))
      = C.S.W (P φ u) (evalT φ s L) (P φ v) := by
  induction L generalizing s with
  | nil => exact ((C.S.W_idc _ _ _).trans (congrArg C.S.id (by simp))).symm
  | cons l L ih =>
    have e : (Layer.wl u (Layer.wr l v)).tgt = u ++ (l.tgt ++ v) := by simp
    show C.S.vc _ (evalT φ (Layer.wl u (Layer.wr l v)).tgt _) = C.S.W _ (C.S.vc _ _) _
    rw [e, ih l.tgt h.2, C.S.W_vc _ _ _ _ (by simp [(src_tgt_evalT φ L l.tgt h.2).1])]
    congr 1
    exact (C.S.W_congr (P_append φ u l.left) rfl (P_append φ l.right v)).trans
      (C.S.W_W _ _ _ _ _).symm

end lift

theorem _root_.DisCoLean.Double.Cat.Functor.map_fold {O O' O'' : Type u} {E : O → O → Type u}
    {C' : Cat.{u, u} O'} {D : Cat.{u, u} O''} {obF : O' → O''} (F : Cat.Functor C' D obF)
    (ob : O → O') (f : ∀ {A B : O}, E A B → C'.Hom (ob A) (ob B)) {A B : O} (p : Path E A B) :
    F.map (Path.fold C' ob f p) = Path.fold D (fun A => obF (ob A)) (fun e => F.map (f e)) p := by
  induction p with
  | nil => exact F.map_id _
  | cons p e ih => exact (F.map_comp _ _).trans (congrArg (D.comp · _) ih)

/-- The morphism of staircase categories from the free one that extends a
morphism of signatures. -/
noncomputable def lift (φ : Signature.Hom S C.sig) : StaircaseCat.Hom (free S) C where
  ob := φ.ob
  V := ⟨Path.fold C.V φ.ob φ.V, fun _ => rfl, fun p q => Path.fold_append _ _ _ p q⟩
  H := ⟨Path.fold C.H φ.ob φ.H, fun _ => rfl, fun p q => Path.fold_append _ _ _ p q⟩
  P := ⟨P φ, fun _ => rfl, fun p q => P_append φ p q⟩
  P_iV x := (Path.fold_map C.P _ _ _ _ x).trans (Cat.Functor.map_fold C.iV φ.ob φ.V x).symm
  P_iH y := (Path.fold_map C.P _ _ _ _ y).trans (Cat.Functor.map_fold C.iH φ.ob φ.H y).symm
  cell := Quot.lift (fun d => evalT φ d.src d.layers) (fun d d' r => by
    show evalT φ d.src d.layers = evalT φ d'.src d'.layers
    rw [← r.1]; exact evalT_interchanged φ r.2 d.src d.chain)
  src_cell c := by
    induction c using ind with
    | mk d => exact (src_tgt_evalT φ d.layers d.src d.chain).1
  tgt_cell c := by
    induction c using ind with
    | mk d => exact (src_tgt_evalT φ d.layers d.src d.chain).2
  cell_id _ := rfl
  cell_vcomp f g h h' := by
    induction f using ind with
    | mk d => induction g using ind with
      | mk e =>
        rw [← C.S.vc_eq _ _ h', free_vcomp, vcomp_mk]
        refine (evalT_append φ d.layers e.layers d.src (Diagram.concat d e h).chain).trans ?_
        rw [show endOf d.src d.layers = e.src from h]; rfl
  cell_W u f v := by
    induction f using ind with
    | mk d => rw [free_W]; exact evalT_W φ u v d.src d.layers d.chain

/-- The lift of a morphism of signatures sends a generator to the cell it
is sent to. -/
theorem lift_gen (φ : Signature.Hom S C.sig) {A B : S.Ob} (b : S.Box A B) :
    (lift φ).cell (gen b) = (φ.box b).2.2.1 := by
  show C.S.vc (layerCell φ _) (C.S.id _) = _
  rw [C.S.vc_id _ _ (by simp)]
  exact C.S.W_one _

theorem P_eq_ev (ψ : StaircaseCat.Hom (free S) C) {A B : S.Ob} (p : S.Stair A B) :
    ψ.P.map p = C.ev (Path.map ψ.ob
      (Step.map ψ.ob (fun x => ψ.V.map (Path.single x)) (fun y => ψ.H.map (Path.single y))) p) := by
  induction p with
  | nil => exact ψ.P.map_id _
  | cons p e ih =>
    show ψ.P.map ((free S).P.comp p (Path.single e)) = C.P.comp (C.ev _) (C.evStep _)
    rw [ψ.P.map_comp, ih]
    congr 1
    cases e with
    | inl x => exact ψ.P_iV (Path.single x)
    | inr y => exact ψ.P_iH (Path.single y)

/-- The morphism of signatures of a morphism from the free staircase category:
its values on the generators, i.e. `U_sig ψ` after the unit. -/
noncomputable def transpose (ψ : StaircaseCat.Hom (free S) C) : Signature.Hom S C.sig where
  ob := ψ.ob
  V x := ψ.V.map (Path.single x)
  H y := ψ.H.map (Path.single y)
  box b := ⟨_, _, ψ.cell (gen b), (ψ.src_cell _).trans (P_eq_ev ψ _),
    (ψ.tgt_cell _).trans ((congrArg ψ.P.map (tgt_gen b)).trans (P_eq_ev ψ _))⟩
  dom_box _ := rfl
  cod_box _ := rfl

theorem P_transpose (ψ : StaircaseCat.Hom (free S) C) {A B : S.Ob} (p : S.Stair A B) :
    P (transpose ψ) p = ψ.P.map p :=
  (ev_map (transpose ψ) p).symm.trans (P_eq_ev ψ p).symm

/-- `F_sig ⊣ U_sig`, one half: a morphism of signatures is the transpose of
its lift. -/
theorem transpose_lift (φ : Signature.Hom S C.sig) : transpose (lift φ) = φ := by
  have hS : ∀ {A B : S.Ob} (e : Step S.V S.H A B),
      Step.map φ.ob (transpose (lift φ)).V (transpose (lift φ)).H e = Step.map φ.ob φ.V φ.H e := by
    intro A B e
    cases e with
    | inl x => exact congrArg Sum.inl (C.V.id_comp _)
    | inr y => exact congrArg Sum.inr (C.H.id_comp _)
  refine Signature.Hom.ext' rfl (fun x => heq_of_eq (C.V.id_comp _))
    (fun y => heq_of_eq (C.H.id_comp _)) (fun b => heq_of_eq ?_)
  apply C.sig_box_ext
  · exact (Path.map_congr' φ.ob hS (S.dom b)).trans (φ.dom_box b).symm
  · exact (Path.map_congr' φ.ob hS (S.cod b)).trans (φ.cod_box b).symm
  · show C.S.vc (layerCell φ _) (C.S.id _) = _
    rw [C.S.vc_id _ _ (by simp)]
    exact C.S.W_one _

/-- `F_sig ⊣ U_sig`, the other half: a morphism from the free staircase
category is the lift of its transpose. -/
theorem lift_transpose (ψ : StaircaseCat.Hom (free S) C) : lift (transpose ψ) = ψ := by
  have hc : ∀ {A B : S.Ob} (L : List (Layer S A B)) (s : S.Stair A B) (h : Chain s L),
      evalT (transpose ψ) s L = ψ.cell (mk ⟨s, L, h⟩) := by
    intro A B L
    induction L with
    | nil => intro s _; exact (congrArg C.S.id (P_transpose ψ s)).trans (ψ.cell_id s).symm
    | cons l L ih =>
      intro s h
      have h' : C.G.tgt (ψ.cell ((free S).S.W l.left (gen l.box) l.right))
          = C.G.src (ψ.cell (mk ⟨l.tgt, L, h.2⟩)) := by
        rw [ψ.tgt_cell, ψ.src_cell]; congr 1; simp [Layer.tgt]
      rw [mk_cons s l L h, ψ.cell_vcomp _ _ _ h', ← C.S.vc_eq _ _ h', ψ.cell_W]
      show C.S.vc (C.S.W _ _ _) _ = _
      rw [ih l.tgt h.2, P_transpose, P_transpose]; rfl
  refine StaircaseCat.Hom.ext' rfl (fun x => heq_of_eq ?_) (fun x => heq_of_eq ?_)
    (fun x => heq_of_eq (P_transpose ψ x)) (fun c => heq_of_eq ?_)
  · exact (Path.fold_unique C.V ψ.ob ψ.V.map ψ.V.map_id (fun p q => ψ.V.map_comp p q) x).symm
  · exact (Path.fold_unique C.H ψ.ob ψ.H.map ψ.H.map_id (fun p q => ψ.H.map_comp p q) x).symm
  · induction c using ind with
    | mk d => exact hc d.layers d.src d.chain

end Free

end DisCoLean.Double
