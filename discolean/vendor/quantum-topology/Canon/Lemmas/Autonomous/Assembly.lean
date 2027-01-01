/-
Assembly of the category of diagrams modulo planar isotopy from the sweep of diagrams.
-/
import Canon.Autonomous.DiagramCategory
import Canon.Lemmas.Autonomous.Sweep.Defs
import Canon.Lemmas.Autonomous.WordFree

/-!
# The word category as the category of diagrams modulo planar isotopy

A diagram represents the morphism of the word category given by the class of its sweep
(`Diagram.Rep`).  This file derives every clause of `IsDiagramsModuloIsotopy`, for the word category
of an autonomous signature with its interpretation by strands and boxes, from the properties of
the sweep and of the standard diagrams of words (`isDiagramsModuloIsotopy_wordInterp_of`):

* the structural morphisms of the word category are classes of empty words, the evaluations and
  coevaluations of the chosen duals of a one-strand object are classes of one-slab words of caps
  and cups, and the interpretation of a morphism variable is the class of its box;
* two diagrams representing the same morphism are planar isotopic, since both are planar
  isotopic to standard diagrams of words in the same class (`Diagram.Rep.planarIsotopic`).
-/

universe u

open CategoryTheory MonoidalCategory

namespace Autonomous

open WordCat

namespace WordCat

variable {T : Sig.{u}}

/-- A list which is unchanged when two lists are put around it has empty lists around it. -/
theorem nil_of_append_eq_self {α : Type u} {l m r : List α} (h : l ++ (m ++ r) = m) :
    l = [] ∧ r = [] := by
  have h' := congrArg List.length h
  simp only [List.length_append] at h'
  exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩

end WordCat

variable {S : Signature.{u}}

/-- In a category of diagrams modulo planar isotopy, the value of an object term under the
interpretation is its sequence of wires. -/
theorem IsDiagramsModuloIsotopy.eval_eq_wires [Category.{u} (List (S.Obj × ℤ))]
    [MonoidalCategory (List (S.Obj × ℤ))] [RigidCategory (List (S.Obj × ℤ))]
    {i : Interpretation S (List (S.Obj × ℤ))} (h : IsDiagramsModuloIsotopy i)
    (t : ObjTerm S.Obj) : t.eval i.obj = t.wires := by
  obtain ⟨htensor, hunit, hright, hleft, hvar, -⟩ := h
  induction t with
  | var a => exact hvar a
  | unit => exact hunit
  | tensor s t ihs iht =>
    change s.eval i.obj ⊗ t.eval i.obj = s.wires ++ t.wires
    rw [ihs, iht, htensor]
  | leftDual t ih =>
    change (ᘁ(t.eval i.obj) : List (S.Obj × ℤ)) = _
    rw [ih, hleft]
    rfl
  | rightDual t ih =>
    change (t.eval i.obj)ᘁ = _
    rw [ih, hright]
    rfl

namespace Diagram

/-- The diagram `D` represents the morphism `f` of the word category: its domain and codomain
are those of `f`, and `f` is the class of the sweep of `D`. -/
def Rep {X Y : Obj S.wordSig} (f : X ⟶ Y) (D : Diagram S) : Prop :=
  D.dom = X.as ∧ D.cod = Y.as ∧ ∃ h : IsPath X.as D.sweep Y.as, homMk ⟨D.sweep, h⟩ = f

/-- A diagram represents at most one morphism. -/
theorem Rep.eq {X Y : Obj S.wordSig} {f g : X ⟶ Y} {D : Diagram S} (hf : Rep f D)
    (hg : Rep g D) : f = g := by
  obtain ⟨-, -, h, rfl⟩ := hf
  obtain ⟨-, -, h', rfl⟩ := hg
  rfl

/-- A diagram whose sweep is one slab of a generator, and whose domain and codomain are those
of the generator, represents the morphism of the generator. -/
theorem rep_gen (g : Gen S.wordSig) {X Y : Obj S.wordSig} (hX : X.as = g.dom)
    (hY : g.cod = Y.as) {D : Diagram S} (hp : IsPath D.dom D.sweep D.cod) (hd : D.dom = X.as)
    (hc : D.cod = Y.as) (hs : ∃ l r, D.sweep = [⟨l, g, r⟩]) :
    Rep (homMk (Word.gen g hX hY)) D := by
  obtain ⟨l, r, hs⟩ := hs
  rw [hs, hd] at hp
  obtain ⟨hl, hr⟩ := nil_of_append_eq_self (hp.1.symm.trans hX)
  subst hl hr
  refine ⟨hd, hc, ?_, homMk_congr hs⟩
  rw [hs]
  exact (Word.gen g hX hY).isPath

/-- A diagram with empty sweep represents the class of the empty word between its domain and
any object with the same strands. -/
theorem rep_ofEq {X Y : Obj S.wordSig} (e : X.as = Y.as) {D : Diagram S}
    (hp : IsPath D.dom D.sweep D.cod) (hs : D.sweep = []) (hd : D.dom = X.as) :
    Rep (homMk (Word.ofEq e)) D := by
  rw [hs] at hp
  have hc : D.cod = Y.as := (hp.symm.trans hd).trans e
  refine ⟨hd, hc, ?_, homMk_congr hs⟩
  rw [hs]
  exact e

/-- A diagram whose sweep is empty or one slab of a cup or a cap, with the domain and codomain
of a cap, represents the morphism of the cap. -/
theorem rep_cap (x : S.wordSig.Label) {X Y : Obj S.wordSig}
    (hX : X.as = (Gen.cap x : Gen S.wordSig).dom) (hY : (Gen.cap x : Gen S.wordSig).cod = Y.as)
    {D : Diagram S} (hp : IsPath D.dom D.sweep D.cod) (hd : D.dom = X.as) (hc : D.cod = Y.as)
    (hs : D.sweep = [] ∨ ∃ l y r, D.sweep = [⟨l, Gen.cup y, r⟩] ∨ D.sweep = [⟨l, Gen.cap y, r⟩]) :
    Rep (homMk (Word.gen (.cap x) hX hY)) D := by
  rcases hs with hs | ⟨l, y, r, hs | hs⟩
  · rw [hs, hd, hc, hX, ← hY] at hp
    exact absurd hp (by simp [IsPath, Gen.dom, Gen.cod])
  · rw [hs, hc, ← hY] at hp
    exact absurd hp.2 (by simp [IsPath, Slab.tgt, Gen.cod])
  · have hp' := hp
    rw [hs, hd, hc, hX, ← hY] at hp'
    obtain ⟨h1, h2⟩ := hp'
    have h2' : l ++ r = [] := by simpa [IsPath, Slab.tgt, Gen.cod] using h2
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h2'
    have h1' : x = y := by
      simp only [Slab.src, Gen.dom, List.nil_append, List.append_nil, List.cons.injEq,
        and_true] at h1
      exact h1.2
    subst h1'
    exact rep_gen (.cap x) hX hY hp hd hc ⟨[], [], hs⟩

/-- A diagram whose sweep is empty or one slab of a cup or a cap, with the domain and codomain
of a cup, represents the morphism of the cup. -/
theorem rep_cup (x : S.wordSig.Label) {X Y : Obj S.wordSig}
    (hX : X.as = (Gen.cup x : Gen S.wordSig).dom) (hY : (Gen.cup x : Gen S.wordSig).cod = Y.as)
    {D : Diagram S} (hp : IsPath D.dom D.sweep D.cod) (hd : D.dom = X.as) (hc : D.cod = Y.as)
    (hs : D.sweep = [] ∨ ∃ l y r, D.sweep = [⟨l, Gen.cup y, r⟩] ∨ D.sweep = [⟨l, Gen.cap y, r⟩]) :
    Rep (homMk (Word.gen (.cup x) hX hY)) D := by
  rcases hs with hs | ⟨l, y, r, hs | hs⟩
  · rw [hs, hd, hc, hX, ← hY] at hp
    exact absurd hp (by simp [IsPath, Gen.dom, Gen.cod])
  · have hp' := hp
    rw [hs, hd, hc, hX, ← hY] at hp'
    obtain ⟨h1, h2⟩ := hp'
    have h1' : l ++ r = [] := by simpa [Slab.src, Gen.dom] using h1.symm
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h1'
    have h2' : y = x := by
      simp only [IsPath, Slab.tgt, Gen.cod, List.nil_append, List.append_nil, List.cons.injEq,
        and_true] at h2
      exact h2.1
    subst h2'
    exact rep_gen (.cup y) hX hY hp hd hc ⟨[], [], hs⟩
  · rw [hs, hd, hX] at hp
    exact absurd hp.1 (by simp [Slab.src, Gen.dom])

/-- The class of the sweep of a diagram is represented by the diagram. -/
theorem rep_homMk_sweep (D : Diagram S) (hp : IsPath (S := S.wordSig) D.dom D.sweep D.cod) :
    Rep (X := Obj.mk D.dom) (Y := Obj.mk D.cod) (homMk ⟨D.sweep, hp⟩) D :=
  ⟨rfl, rfl, hp, rfl⟩

/-- A diagram with the domain, the codomain and the sweep of a typed word represents the class
of the word. -/
theorem rep_homMk {X Y : Obj S.wordSig} (w : Word X Y) {D : Diagram S} (hd : D.dom = X.as)
    (hc : D.cod = Y.as) (hs : D.sweep = w.slabs) : Rep (homMk w) D := by
  refine ⟨hd, hc, ?_, homMk_congr hs⟩
  rw [hs]
  exact w.isPath

/-- A diagram which is planar isotopic to a diagram representing a morphism represents the
same morphism, when planar isotopic diagrams have the same domain, the same codomain and sweeps
in the same class. -/
theorem Rep.of_planarIsotopic
    (h_path : ∀ D : Diagram S, IsPath (S := S.wordSig) D.dom D.sweep D.cod)
    (h_dom : ∀ D D' : Diagram S, D.PlanarIsotopic D' → D.dom = D'.dom)
    (h_cod : ∀ D D' : Diagram S, D.PlanarIsotopic D' → D.cod = D'.cod)
    (h_inv : ∀ D D' : Diagram S, D.PlanarIsotopic D' → ∀ {X Y : Obj S.wordSig}
      (p : IsPath X.as D.sweep Y.as) (p' : IsPath X.as D'.sweep Y.as),
      homMk (⟨D.sweep, p⟩ : Word X Y) = homMk ⟨D'.sweep, p'⟩)
    {X Y : Obj S.wordSig} {f : X ⟶ Y} {D D' : Diagram S} (h : Rep f D)
    (hi : D.PlanarIsotopic D') : Rep f D' := by
  obtain ⟨hd, hc, p, rfl⟩ := h
  have hd' : D'.dom = X.as := (h_dom D D' hi).symm.trans hd
  have hc' : D'.cod = Y.as := (h_cod D D' hi).symm.trans hc
  have p' : IsPath X.as D'.sweep Y.as := by
    have := h_path D'
    rwa [hd', hc'] at this
  exact ⟨hd', hc', p', (h_inv D D' hi p p').symm⟩

/-- A diagram made of a diagram of `f` followed by a diagram of `g` represents `f ≫ g`, when
the sweep of such a diagram is the concatenation of the two sweeps. -/
theorem Rep.comp (h_comp : ∀ D E F : Diagram S, F.IsComp D E → F.sweep = D.sweep ++ E.sweep)
    {X Y Z : Obj S.wordSig} {f : X ⟶ Y} {g : Y ⟶ Z} {D E F : Diagram S} (hf : Rep f D)
    (hg : Rep g E) (hF : F.IsComp D E) : Rep (f ≫ g) F := by
  obtain ⟨hd, hc, p, rfl⟩ := hf
  obtain ⟨hd', hc', p', rfl⟩ := hg
  have hFd : F.dom = X.as := (congrArg (List.map Prod.snd) hF.2.2.2.2.1).trans hd
  have hFc : F.cod = Z.as := (congrArg (List.map Prod.snd) hF.2.2.2.2.2.1).trans hc'
  exact rep_homMk (Word.comp ⟨D.sweep, p⟩ ⟨E.sweep, p'⟩) hFd hFc (h_comp D E F hF)

/-- A diagram made of a diagram of `f` drawn above a diagram of `g` represents `f ⊗ₘ g`, when
the sweep of such a diagram is in the class of the tensor product of the two sweeps. -/
theorem Rep.tensor (h_path : ∀ D : Diagram S, IsPath (S := S.wordSig) D.dom D.sweep D.cod)
    (h_tensor : ∀ D E F : Diagram S, F.IsTensor D E → ∀ {X Y X' Y' : Obj S.wordSig},
      D.dom = X.as → D.cod = Y.as → E.dom = X'.as → E.cod = Y'.as →
      ∀ (p : IsPath X.as D.sweep Y.as) (p' : IsPath X'.as E.sweep Y'.as)
      (q : IsPath (X ⊗ X').as F.sweep (Y ⊗ Y').as),
      homMk (⟨F.sweep, q⟩ : Word (X ⊗ X') (Y ⊗ Y')) =
        homMk (⟨D.sweep, p⟩ : Word X Y) ⊗ₘ homMk (⟨E.sweep, p'⟩ : Word X' Y'))
    {X Y X' Y' : Obj S.wordSig} {f : X ⟶ Y} {g : X' ⟶ Y'} {D E F : Diagram S} (hf : Rep f D)
    (hg : Rep g E) (hF : F.IsTensor D E) : Rep (f ⊗ₘ g) F := by
  obtain ⟨hd, hc, p, rfl⟩ := hf
  obtain ⟨hd', hc', p', rfl⟩ := hg
  have hFd : F.dom = (X ⊗ X').as := by
    change F.ins.map Prod.snd = X.as ++ X'.as
    rw [hF.2.2.2.2.2.1, List.map_append]
    exact congrArg₂ (· ++ ·) hd hd'
  have hFc : F.cod = (Y ⊗ Y').as := by
    change F.outs.map Prod.snd = Y.as ++ Y'.as
    rw [hF.2.2.2.2.2.2.1, List.map_append]
    exact congrArg₂ (· ++ ·) hc hc'
  have q : IsPath (X ⊗ X').as F.sweep (Y ⊗ Y').as := by
    have := h_path F
    rwa [hFd, hFc] at this
  exact ⟨hFd, hFc, q, h_tensor D E F hF hd hc hd' hc' p p' q⟩

end Diagram

/-- Two typed words with the same class have planar isotopic standard diagrams, when rewriting
steps give planar isotopic standard diagrams. -/
theorem planarIsotopic_of_homMk_eq (std : List (S.Obj × ℤ) → List (Slab S.wordSig) → Diagram S)
    (h_step : ∀ {X Y : List (S.Obj × ℤ)} {w w' : List (Slab S.wordSig)},
      IsPath (S := S.wordSig) X w Y → Step w w' → (std X w).PlanarIsotopic (std X w'))
    {X Y : Obj S.wordSig} {a b : Word X Y} (h : homMk a = homMk b) :
    (std X.as a.slabs).PlanarIsotopic (std X.as b.slabs) := by
  have h' : Relation.EqvGen (Word.Rel (X := X) (Y := Y)) a b := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel a b hab => exact h_step a.isPath hab
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Two diagrams representing the same morphism are planar isotopic, when every diagram is
planar isotopic to the standard diagram of a word, standard diagrams of words related by a
rewriting step are planar isotopic, and the sweep is invariant under planar isotopy. -/
theorem Diagram.Rep.planarIsotopic
    (std : List (S.Obj × ℤ) → List (Slab S.wordSig) → Diagram S)
    (h_inv : ∀ D D' : Diagram S, D.PlanarIsotopic D' → ∀ {X Y : Obj S.wordSig}
      (p : IsPath X.as D.sweep Y.as) (p' : IsPath X.as D'.sweep Y.as),
      homMk (⟨D.sweep, p⟩ : Word X Y) = homMk ⟨D'.sweep, p'⟩)
    (h_nf : ∀ D : Diagram S,
      ∃ w, IsPath (S := S.wordSig) D.dom w D.cod ∧ D.PlanarIsotopic (std D.dom w))
    (h_step : ∀ {X Y : List (S.Obj × ℤ)} {w w' : List (Slab S.wordSig)},
      IsPath (S := S.wordSig) X w Y → Step w w' → (std X w).PlanarIsotopic (std X w'))
    (h_std_sweep : ∀ {X Y : List (S.Obj × ℤ)} {w : List (Slab S.wordSig)},
      IsPath (S := S.wordSig) X w Y → (std X w).sweep = w)
    {X Y : Obj S.wordSig} {f : X ⟶ Y} {D D' : Diagram S} (h : Diagram.Rep f D)
    (h' : Diagram.Rep f D') : D.PlanarIsotopic D' := by
  obtain ⟨hd, hc, p, rfl⟩ := h
  obtain ⟨hd', hc', p', e⟩ := h'
  obtain ⟨w, hw, hDw⟩ := h_nf D
  obtain ⟨w', hw', hDw'⟩ := h_nf D'
  rw [hd] at hDw
  rw [hd, hc] at hw
  rw [hd'] at hDw'
  rw [hd', hc'] at hw'
  have e1 : homMk (⟨D.sweep, p⟩ : Word X Y) = homMk ⟨w, hw⟩ :=
    (h_inv D (std X.as w) hDw p (by rw [h_std_sweep hw]; exact hw)).trans
      (homMk_congr (h_std_sweep hw))
  have e2 : homMk (⟨D'.sweep, p'⟩ : Word X Y) = homMk ⟨w', hw'⟩ :=
    (h_inv D' (std X.as w') hDw' p' (by rw [h_std_sweep hw']; exact hw')).trans
      (homMk_congr (h_std_sweep hw'))
  have e3 : homMk (⟨w, hw⟩ : Word X Y) = homMk ⟨w', hw'⟩ := e1.symm.trans (e.symm.trans e2)
  exact Relation.EqvGen.trans _ _ _ hDw (Relation.EqvGen.trans _ _ _
    (planarIsotopic_of_homMk_eq std h_step e3) (Relation.EqvGen.symm _ _ hDw'))

section Assembly

variable (S)

/-- The word category of an autonomous signature, with the interpretation by strands and boxes,
is the category of diagrams modulo planar isotopy, once the sweep of a diagram is known to be a
typed word, invariant under planar isotopy up to the relations of the word category, compatible
with composition and tensor product of diagrams, and to consist of the slabs of the boxes and
turning points; and once every diagram is planar isotopic to the standard diagram of a word,
standard diagrams of words related by a rewriting step are planar isotopic, and standard
diagrams have the expected sweeps and can be placed side by side and one above the other. -/
theorem isDiagramsModuloIsotopy_wordInterp_of
    (std : List (S.Obj × ℤ) → List (Slab S.wordSig) → Diagram S)
    (h_path : ∀ D : Diagram S, IsPath (S := S.wordSig) D.dom D.sweep D.cod)
    (h_dom : ∀ D D' : Diagram S, D.PlanarIsotopic D' → D.dom = D'.dom)
    (h_cod : ∀ D D' : Diagram S, D.PlanarIsotopic D' → D.cod = D'.cod)
    (h_inv : ∀ D D' : Diagram S, D.PlanarIsotopic D' → ∀ {X Y : Obj S.wordSig}
      (p : IsPath X.as D.sweep Y.as) (p' : IsPath X.as D'.sweep Y.as),
      homMk (⟨D.sweep, p⟩ : Word X Y) = homMk ⟨D'.sweep, p'⟩)
    (h_comp : ∀ D E F : Diagram S, F.IsComp D E → F.sweep = D.sweep ++ E.sweep)
    (h_tensor : ∀ D E F : Diagram S, F.IsTensor D E → ∀ {X Y X' Y' : Obj S.wordSig},
      D.dom = X.as → D.cod = Y.as → E.dom = X'.as → E.cod = Y'.as →
      ∀ (p : IsPath X.as D.sweep Y.as) (p' : IsPath X'.as E.sweep Y'.as)
      (q : IsPath (X ⊗ X').as F.sweep (Y ⊗ Y').as),
      homMk (⟨F.sweep, q⟩ : Word (X ⊗ X') (Y ⊗ Y')) =
        homMk (⟨D.sweep, p⟩ : Word X Y) ⊗ₘ homMk (⟨E.sweep, p'⟩ : Word X' Y'))
    (h_none : ∀ D : Diagram S, D.boxes = [] → (∀ p, ¬ D.IsTurn p) → D.sweep = [])
    (h_turn : ∀ D : Diagram S, D.boxes = [] → (∀ p q, D.IsTurn p → D.IsTurn q → p = q) →
      D.sweep = [] ∨
        ∃ l y r, D.sweep = [⟨l, Gen.cup y, r⟩] ∨ D.sweep = [⟨l, Gen.cap y, r⟩])
    (h_box : ∀ (D : Diagram S) (f : S.Mor), D.boxes.map Prod.snd = [f] →
      (∀ p, ¬ D.IsTurn p) → ∃ l r, D.sweep = [⟨l, Gen.box f, r⟩])
    (h_nf : ∀ D : Diagram S,
      ∃ w, IsPath (S := S.wordSig) D.dom w D.cod ∧ D.PlanarIsotopic (std D.dom w))
    (h_step : ∀ {X Y : List (S.Obj × ℤ)} {w w' : List (Slab S.wordSig)},
      IsPath (S := S.wordSig) X w Y → Step w w' → (std X w).PlanarIsotopic (std X w'))
    (h_std_dom : ∀ {X Y : List (S.Obj × ℤ)} {w : List (Slab S.wordSig)},
      IsPath (S := S.wordSig) X w Y → (std X w).dom = X)
    (h_std_cod : ∀ {X Y : List (S.Obj × ℤ)} {w : List (Slab S.wordSig)},
      IsPath (S := S.wordSig) X w Y → (std X w).cod = Y)
    (h_std_sweep : ∀ {X Y : List (S.Obj × ℤ)} {w : List (Slab S.wordSig)},
      IsPath (S := S.wordSig) X w Y → (std X w).sweep = w)
    (h_ex_comp : ∀ {X Y Z : List (S.Obj × ℤ)} {w w' : List (Slab S.wordSig)},
      IsPath (S := S.wordSig) X w Y → IsPath (S := S.wordSig) Y w' Z →
      ∃ D E F : Diagram S, D.dom = X ∧ D.cod = Y ∧ E.dom = Y ∧ E.cod = Z ∧ D.sweep = w ∧
        E.sweep = w' ∧ F.IsComp D E)
    (h_ex_tensor : ∀ {X Y X' Y' : List (S.Obj × ℤ)} {w w' : List (Slab S.wordSig)},
      IsPath (S := S.wordSig) X w Y → IsPath (S := S.wordSig) X' w' Y' →
      ∃ D E F : Diagram S, D.dom = X ∧ D.cod = Y ∧ E.dom = X' ∧ E.cod = Y' ∧ D.sweep = w ∧
        E.sweep = w' ∧ F.IsTensor D E) :
    @IsDiagramsModuloIsotopy S (inferInstanceAs (Category (Obj S.wordSig)))
      (inferInstanceAs (MonoidalCategory (Obj S.wordSig)))
      (inferInstanceAs (RigidCategory (Obj S.wordSig))) (wordInterp S) := by
  refine ⟨fun _ _ => rfl, rfl, fun X => ?_, fun X => ?_, fun _ => rfl,
    @fun X Y f D => @Diagram.Rep S X Y f D, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact (rightDual_as (S := S.wordSig) (Obj.mk X)).trans (List.map_reverse ..).symm
  · exact (leftDual_as (S := S.wordSig) (Obj.mk X)).trans (List.map_reverse ..).symm
  · intro X Y f D h
    exact ⟨h.1, h.2.1⟩
  · intro D
    exact ⟨homMk ⟨D.sweep, h_path D⟩, Diagram.rep_homMk_sweep D (h_path D)⟩
  · intro X Y f
    obtain ⟨w, rfl⟩ : ∃ w : Word (S := S.wordSig) X Y, homMk w = f := Quot.exists_rep f
    exact ⟨std X w.slabs, Diagram.rep_homMk w (h_std_dom w.isPath) (h_std_cod w.isPath)
      (h_std_sweep w.isPath)⟩
  · intro X Y f D D' h
    exact ⟨fun h' => Diagram.Rep.planarIsotopic std h_inv h_nf h_step h_std_sweep h h',
      fun hi => Diagram.Rep.of_planarIsotopic h_path h_dom h_cod h_inv h hi⟩
  · intro X Y f g D hf hg
    exact Diagram.Rep.eq hf hg
  · intro X Y Z f g D E F hf hg hF
    exact Diagram.Rep.comp h_comp hf hg hF
  · intro X Y Z f g
    obtain ⟨w, rfl⟩ : ∃ w : Word (S := S.wordSig) X Y, homMk w = f := Quot.exists_rep f
    obtain ⟨w', rfl⟩ : ∃ w : Word (S := S.wordSig) Y Z, homMk w = g := Quot.exists_rep g
    obtain ⟨D, E, F, h1, h2, h3, h4, h5, h6, hF⟩ := h_ex_comp w.isPath w'.isPath
    exact ⟨D, E, F, Diagram.rep_homMk w h1 h2 h5, Diagram.rep_homMk w' h3 h4 h6, hF⟩
  · intro X Y X' Y' f g D E F hf hg hF
    exact Diagram.Rep.tensor h_path h_tensor hf hg hF
  · intro X Y X' Y' f g
    obtain ⟨w, rfl⟩ : ∃ w : Word (S := S.wordSig) X Y, homMk w = f := Quot.exists_rep f
    obtain ⟨w', rfl⟩ : ∃ w : Word (S := S.wordSig) X' Y', homMk w = g := Quot.exists_rep g
    obtain ⟨D, E, F, h1, h2, h3, h4, h5, h6, hF⟩ := h_ex_tensor w.isPath w'.isPath
    exact ⟨D, E, F, Diagram.rep_homMk w h1 h2 h5, Diagram.rep_homMk w' h3 h4 h6, hF⟩
  · intro X D hb ht hd
    exact Diagram.rep_ofEq (X := X) (Y := X) rfl (h_path D) (h_none D hb ht) hd
  · intro X Y Z D hb ht hd
    exact Diagram.rep_ofEq (X := (Obj.mk X ⊗ Obj.mk Y) ⊗ Obj.mk Z)
      (Y := Obj.mk X ⊗ (Obj.mk Y ⊗ Obj.mk Z)) (List.append_assoc _ _ _) (h_path D)
      (h_none D hb ht) hd
  · intro X D hb ht hd
    exact Diagram.rep_ofEq (X := 𝟙_ (Obj S.wordSig) ⊗ Obj.mk X) (Y := Obj.mk X)
      (List.nil_append _) (h_path D) (h_none D hb ht) hd
  · intro X D hb ht hd
    exact Diagram.rep_ofEq (X := Obj.mk X ⊗ 𝟙_ (Obj S.wordSig)) (Y := Obj.mk X)
      (List.append_nil _) (h_path D) (h_none D hb ht) hd
  · intro w D hb ht
    have hs := h_turn D hb ht
    refine ⟨fun hd hc => ?_, fun hd hc => ?_, fun hd hc => ?_, fun hd hc => ?_⟩
    · exact Diagram.rep_cap w (X := (Obj.mk [w] : Obj S.wordSig)ᘁ ⊗ Obj.mk [w])
        (Y := 𝟙_ (Obj S.wordSig)) rfl rfl (h_path D) hd hc hs
    · exact Diagram.rep_cup w (X := 𝟙_ (Obj S.wordSig))
        (Y := Obj.mk [w] ⊗ (Obj.mk [w] : Obj S.wordSig)ᘁ) rfl rfl (h_path D) hd hc hs
    · exact Diagram.rep_cap (S.wordSig.dual.symm w)
        (X := Obj.mk [w] ⊗ (ᘁ(Obj.mk [w] : Obj S.wordSig) : Obj S.wordSig))
        (Y := 𝟙_ (Obj S.wordSig))
        (congrArg (fun x => [x, S.wordSig.dual.symm w]) (S.wordSig.dual.apply_symm_apply w).symm)
        rfl (h_path D) hd hc hs
    · exact Diagram.rep_cup (S.wordSig.dual.symm w) (X := 𝟙_ (Obj S.wordSig))
        (Y := (ᘁ(Obj.mk [w] : Obj S.wordSig) : Obj S.wordSig) ⊗ Obj.mk [w]) rfl
        (congrArg (fun x => [S.wordSig.dual.symm w, x]) (S.wordSig.dual.apply_symm_apply w))
        (h_path D) hd hc hs
  · intro f D hb ht hd hc
    exact Diagram.rep_gen (Gen.box f : Gen S.wordSig) (eval_wordObj S (S.dom f))
      (eval_wordObj S (S.cod f)).symm (h_path D) hd hc (h_box D f hb ht)

end Assembly

end Autonomous