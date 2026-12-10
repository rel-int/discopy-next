import DisCoLean.Feedback.Model

/-!
# The pairs, as a theorem

A compact semicategory `D` over `P` contains the Int of `P`. A morphism
`a : A ⊗ ∂B' ⟶ B ⊗ A'` of `P` bends twice into a morphism from `ob A B` to
`ob A' B'`, `AbstractCompact.bend`, and that of a composition of the Int, a
feedback over the middle, is the composition of the two in `D`,
`AbstractCompact.bend_comp`. This is where every axiom of `AbstractCompact`
but the two on the unit is used.

So `ofInt : IntHom P → D.Hom` is a semifunctor, `ofInt_comp`, faithful,
`ofInt_faithful`, and full, `ofInt_full`: the morphisms of `D` from `ob A B`
to `ob A' B'` are those of `P` from `A ⊗ ∂B'` to `B ⊗ A'`, composed by
feedback. Nobody asked for the objects of `D` to be pairs. When every object
is an `ob A B`, every morphism of `D` is one of the Int, `ofInt_surjective`.

It preserves what a compact semicategory has: the positive morphisms,
`ofInt_pos`, the bends, `ofInt_bendCod` and `ofInt_bendDom`, and the
whiskerings, `ofInt_whiskerLeft` and `ofInt_whiskerRight`. It is the only map
that preserves the first three, `ofInt_unique`: the Int of `P` is the initial
compact semicategory over `P`.
-/

namespace DisCoLean.Feedback

universe u v u' v'

open DisCoLean.Cat DisCoLean.Monoidal

namespace AbstractCompact

variable {P : SymmetricFeedback.{u, v}} (D : AbstractCompact.{u, v, u', v'} P)

local infixr:80 " ≫ " => P.comp
local infixr:90 " ⊗ " => P.tensor
local infixr:81 " ◁ " => P.whiskerLeft
local infixl:81 " ▷ " => P.whiskerRight
local prefix:max "∂" => P.delayOb
local notation "σ" => P.swap
local notation "I" => P.unit

/-- `bend A B A' B' a : ob A B ⟶ ob A' B'` for `a : A ⊗ ∂B' ⟶ B ⊗ A'` in `P`:
its delayed input `B'` bent into the codomain, its output `B` into the
domain. -/
def bend (A B A' B' : P.Ob) (a : P.Hom) : D.Hom :=
  D.bendDom B A' (D.bendCod A B' (D.pos a))

section typed

variable {A B A' B' : P.Ob} {a : P.Hom}

theorem dom_bendCod_pos (dom_a : P.dom a = A ⊗ ∂B') (cod_a : P.cod a = B ⊗ A') :
    D.dom (D.bendCod A B' (D.pos a)) = D.ob A I :=
  D.dom_bendCod A B' I (B ⊗ A') _ (by rw [D.dom_pos, dom_a]) (by rw [D.cod_pos, cod_a])

theorem cod_bendCod_pos (dom_a : P.dom a = A ⊗ ∂B') (cod_a : P.cod a = B ⊗ A') :
    D.cod (D.bendCod A B' (D.pos a)) = D.ob (B ⊗ A') B' :=
  D.cod_bendCod A B' I (B ⊗ A') _ (by rw [D.dom_pos, dom_a]) (by rw [D.cod_pos, cod_a])

theorem dom_bendDom_pos (dom_a : P.dom a = A ⊗ ∂B') (cod_a : P.cod a = B ⊗ A') :
    D.dom (D.bendDom B A' (D.pos a)) = D.ob (A ⊗ ∂B') B :=
  D.dom_bendDom B A' (A ⊗ ∂B') I _ (by rw [D.dom_pos, dom_a]) (by rw [D.cod_pos, cod_a])

theorem cod_bendDom_pos (dom_a : P.dom a = A ⊗ ∂B') (cod_a : P.cod a = B ⊗ A') :
    D.cod (D.bendDom B A' (D.pos a)) = D.ob A' I :=
  D.cod_bendDom B A' (A ⊗ ∂B') I _ (by rw [D.dom_pos, dom_a]) (by rw [D.cod_pos, cod_a])

theorem dom_bend (dom_a : P.dom a = A ⊗ ∂B') (cod_a : P.cod a = B ⊗ A') :
    D.dom (D.bend A B A' B' a) = D.ob A B :=
  D.dom_bendDom B A' A B' _ (D.dom_bendCod_pos dom_a cod_a) (D.cod_bendCod_pos dom_a cod_a)

theorem cod_bend (dom_a : P.dom a = A ⊗ ∂B') (cod_a : P.cod a = B ⊗ A') :
    D.cod (D.bend A B A' B' a) = D.ob A' B' :=
  D.cod_bendDom B A' A B' _ (D.dom_bendCod_pos dom_a cod_a) (D.cod_bendCod_pos dom_a cod_a)

/-- The two bends of a positive morphism, in either order. -/
theorem bend_eq (dom_a : P.dom a = A ⊗ ∂B') (cod_a : P.cod a = B ⊗ A') :
    D.bend A B A' B' a = D.bendCod A B' (D.bendDom B A' (D.pos a)) :=
  (D.bendCod_bendDom A B' B A' _ (by rw [D.dom_pos, dom_a]) (by rw [D.cod_pos, cod_a])).symm

end typed

/-- Composition is feedback: the composition of two morphisms of `P`, each
bent twice, is their feedback over the object in the middle, bent twice. -/
theorem bend_comp (A B A' B' A'' B'' : P.Ob) (a b : P.Hom)
    (dom_a : P.dom a = A ⊗ ∂B') (cod_a : P.cod a = B ⊗ A')
    (dom_b : P.dom b = A' ⊗ ∂B'') (cod_b : P.cod b = B' ⊗ A'') :
    D.comp (D.bend A B A' B' a) (D.bend A' B' A'' B'' b)
      = D.bend A B A'' B'' (P.feedbackMid A (∂B'') B A'' B' (a ▷ ∂B'' ≫ B ◁ b)) := by
  have dom_p := D.dom_bendCod_pos dom_a cod_a
  have cod_p := D.cod_bendCod_pos dom_a cod_a
  have dom_h := D.dom_bend dom_b cod_b
  have cod_h := D.cod_bend dom_b cod_b
  have whisker : D.whiskerLeft B (D.bend A' B' A'' B'' b) = D.bendCod (B ⊗ A') B''
      (D.bendDom B' (B ⊗ A'') (D.pos (B ◁ b ≫ σ B B' ▷ A''))) := by
    rw [D.bend_eq dom_b cod_b, D.whiskerLeft_bendCod B A' B'' B' A'' _
      (D.dom_bendDom_pos dom_b cod_b) (D.cod_bendDom_pos dom_b cod_b),
      D.whiskerLeft_bendDom B (A' ⊗ ∂B'') B' A'' b dom_b cod_b]
  have dom_b' : P.dom (B ◁ b ≫ σ B B' ▷ A'') = (B ⊗ A') ⊗ ∂B'' := by typing
  have cod_b' : P.cod (B ◁ b ≫ σ B B' ▷ A'') = B' ⊗ B ⊗ A'' := by typing
  have dom_a' : P.dom (A ◁ σ (∂B'') (∂B') ≫ a ▷ ∂B'') = (A ⊗ ∂B'') ⊗ ∂B' := by typing
  have cod_a' : P.cod (A ◁ σ (∂B'') (∂B') ≫ a ▷ ∂B'') = (B ⊗ A') ⊗ ∂B'' := by typing
  rw [bend, D.bendDom_comp B A A' B' A'' B'' _ _ dom_p cod_p dom_h cod_h, whisker,
    D.comp_bendCod B'' A I (B ⊗ A') B' (B ⊗ A'') _ _ dom_p cod_p
      (D.dom_bendDom_pos dom_b' cod_b') (D.cod_bendDom_pos dom_b' cod_b'),
    D.bendCod_whiskerRight A B' (B ⊗ A') (∂B'') a dom_a cod_a,
    D.loop (A ⊗ ∂B'') ((B ⊗ A') ⊗ ∂B'') (B ⊗ A'') B' _ _ dom_a' cod_a' dom_b' cod_b',
    P.feedback_loop A B A' B' A'' B'' a b dom_a cod_a dom_b cod_b]
  rfl

/-- The Int of `P` in a compact semicategory over `P`: a morphism of the Int
is one of `P`, bent twice. -/
def ofInt (t : IntHom P) : D.Hom := D.bend t.dom.1 t.dom.2 t.cod.1 t.cod.2 t.hom

theorem dom_ofInt (t : IntHom P) : D.dom (D.ofInt t) = D.ob t.dom.1 t.dom.2 :=
  D.dom_bend t.dom_hom t.cod_hom

theorem cod_ofInt (t : IntHom P) : D.cod (D.ofInt t) = D.ob t.cod.1 t.cod.2 :=
  D.cod_bend t.dom_hom t.cod_hom

/-- The Int is in `D` as a semicategory: its composition, by feedback, is the
composition of `D`. -/
theorem ofInt_comp (s t : IntHom P) (composable : s.cod = t.dom) :
    D.ofInt (s.comp t) = D.comp (D.ofInt s) (D.ofInt t) := by
  have dom_t := t.dom_hom
  have cod_t := t.cod_hom
  rw [← composable] at dom_t cod_t
  unfold ofInt
  rw [IntHom.dom_comp composable, IntHom.cod_comp composable, IntHom.hom_comp composable,
    ← composable]
  exact (D.bend_comp _ _ _ _ _ _ _ _ s.dom_hom s.cod_hom dom_t cod_t).symm

/-- Faithful: two morphisms of the Int between the same pairs that are equal
in `D` are equal. -/
theorem ofInt_faithful (s t : IntHom P) (dom : s.dom = t.dom) (cod : s.cod = t.cod)
    (equal : D.ofInt s = D.ofInt t) : s = t := by
  have dom_s := s.dom_hom
  have cod_s := s.cod_hom
  have dom_t := t.dom_hom
  have cod_t := t.cod_hom
  rw [← dom, ← cod] at dom_t cod_t
  unfold ofInt bend at equal
  rw [← dom, ← cod] at equal
  have inner := D.bendDom_injective s.dom.2 s.cod.1 s.dom.1 s.cod.2 _ _
    (D.dom_bendCod_pos dom_s cod_s) (D.cod_bendCod_pos dom_s cod_s)
    (D.dom_bendCod_pos dom_t cod_t) (D.cod_bendCod_pos dom_t cod_t) equal
  have positive := D.bendCod_injective s.dom.1 s.cod.2 I (s.dom.2 ⊗ s.cod.1) _ _
    (by rw [D.dom_pos, dom_s]) (by rw [D.cod_pos, cod_s]) (by rw [D.dom_pos, dom_t])
    (by rw [D.cod_pos, cod_t]) inner
  exact IntHom.ext dom cod (D.pos_injective _ _ positive)

/-- Full: every morphism of `D` from `ob A B` to `ob A' B'` is a morphism of
the Int from `(A, B)` to `(A', B')`, i.e. one of `P` from `A ⊗ ∂B'` to
`B ⊗ A'`. -/
theorem ofInt_full (u : D.Hom) (A B A' B' : P.Ob) (dom_u : D.dom u = D.ob A B)
    (cod_u : D.cod u = D.ob A' B') :
    ∃ t : IntHom P, t.dom = (A, B) ∧ t.cod = (A', B') ∧ D.ofInt t = u := by
  obtain ⟨s, dom_s, cod_s, rfl⟩ := D.bendDom_surjective B A' A B' u dom_u cod_u
  obtain ⟨r, dom_r, cod_r, rfl⟩ := D.bendCod_surjective A B' I (B ⊗ A') s dom_s cod_s
  obtain ⟨a, dom_a, cod_a, rfl⟩ := D.pos_full r (A ⊗ ∂B') (B ⊗ A') dom_r cod_r
  exact ⟨⟨(A, B), (A', B'), a, dom_a, cod_a⟩, rfl, rfl, rfl⟩

/-- When every object of `D` is some `ob A B`, every morphism of `D` is one
of the Int. -/
theorem ofInt_surjective (generated : ∀ X : D.Ob, ∃ A B, X = D.ob A B) (u : D.Hom) :
    ∃ t : IntHom P, D.ofInt t = u := by
  obtain ⟨A, B, dom_u⟩ := generated (D.dom u)
  obtain ⟨A', B', cod_u⟩ := generated (D.cod u)
  obtain ⟨t, _, _, equal⟩ := D.ofInt_full u A B A' B' dom_u cod_u
  exact ⟨t, equal⟩

/-- The positive morphisms of the Int are those of `D`. -/
theorem ofInt_pos (a : P.Hom) : D.ofInt (IntHom.pos a) = D.pos a := by
  show D.bendDom I (P.cod a) (D.bendCod (P.dom a) I (D.pos a)) = D.pos a
  rw [D.bendCod_unit (P.dom a) I (P.cod a) _ (D.dom_pos a) (D.cod_pos a),
    D.bendDom_unit (P.dom a) (P.cod a) I _ (D.dom_pos a) (D.cod_pos a)]

/-- The bend of the codomain of the Int is that of `D`. -/
theorem ofInt_bendCod (A M B A' : P.Ob) (f : IntHom P) (dom_f : f.dom = (A ⊗ ∂M, B))
    (cod_f : f.cod = (A', I)) :
    D.ofInt (IntHom.bendCod A M f) = D.bendCod A M (D.ofInt f) := by
  have dom_hom : P.dom f.hom = A ⊗ ∂M := IntHom.typed_bendCod dom_f cod_f
  have cod_hom : P.cod f.hom = B ⊗ A' := by
    have cod_hom := f.cod_hom
    rw [dom_f, cod_f] at cod_hom
    exact cod_hom
  have dom_pos : D.dom (D.pos f.hom) = D.ob (A ⊗ ∂M) I := by rw [D.dom_pos, dom_hom]
  have cod_pos : D.cod (D.pos f.hom) = D.ob (B ⊗ A') I := by rw [D.cod_pos, cod_hom]
  unfold ofInt bend
  rw [IntHom.dom_bendCod dom_f cod_f, IntHom.cod_bendCod dom_f cod_f, IntHom.hom_bendCod,
    dom_f, cod_f]
  show D.bendDom B A' (D.bendCod A M (D.pos f.hom))
    = D.bendCod A M (D.bendDom B A' (D.bendCod (A ⊗ ∂M) I (D.pos f.hom)))
  rw [D.bendCod_unit (A ⊗ ∂M) I (B ⊗ A') _ dom_pos cod_pos,
    D.bendCod_bendDom A M B A' _ dom_pos cod_pos]

/-- The bend of the domain of the Int is that of `D`. -/
theorem ofInt_bendDom (M A' A B' : P.Ob) (f : IntHom P) (dom_f : f.dom = (A, I))
    (cod_f : f.cod = (M ⊗ A', B')) :
    D.ofInt (IntHom.bendDom M A' f) = D.bendDom M A' (D.ofInt f) := by
  have dom_hom : P.dom f.hom = A ⊗ ∂B' := by
    have dom_hom := f.dom_hom
    rw [dom_f, cod_f] at dom_hom
    exact dom_hom
  have cod_hom : P.cod f.hom = M ⊗ A' := IntHom.typed_bendDom dom_f cod_f
  have dom_pos : D.dom (D.pos f.hom) = D.ob (A ⊗ ∂B') I := by rw [D.dom_pos, dom_hom]
  have cod_pos : D.cod (D.pos f.hom) = D.ob (M ⊗ A') I := by rw [D.cod_pos, cod_hom]
  unfold ofInt bend
  rw [IntHom.dom_bendDom dom_f cod_f, IntHom.cod_bendDom dom_f cod_f, IntHom.hom_bendDom,
    dom_f, cod_f]
  show D.bendDom M A' (D.bendCod A B' (D.pos f.hom))
    = D.bendDom M A' (D.bendDom I (M ⊗ A') (D.bendCod A B' (D.pos f.hom)))
  rw [D.bendDom_unit A (M ⊗ A') B' _ (D.dom_bendCod A B' I (M ⊗ A') _ dom_pos cod_pos)
    (D.cod_bendCod A B' I (M ⊗ A') _ dom_pos cod_pos)]

/-- The whiskering of the Int on the left is that of `D`. -/
theorem ofInt_whiskerLeft (U : P.Ob) (f : IntHom P) :
    D.ofInt (IntHom.whiskerLeft U f) = D.whiskerLeft U (D.ofInt f) := by
  have dom_hom := f.dom_hom
  have cod_hom := f.cod_hom
  show D.bend (U ⊗ f.dom.1) f.dom.2 (U ⊗ f.cod.1) f.cod.2
      (U ◁ f.hom ≫ σ U f.dom.2 ▷ f.cod.1)
    = D.whiskerLeft U (D.bend f.dom.1 f.dom.2 f.cod.1 f.cod.2 f.hom)
  rw [D.bend_eq dom_hom cod_hom, D.whiskerLeft_bendCod U f.dom.1 f.cod.2 f.dom.2 f.cod.1 _
    (D.dom_bendDom_pos dom_hom cod_hom) (D.cod_bendDom_pos dom_hom cod_hom),
    D.whiskerLeft_bendDom U (f.dom.1 ⊗ ∂f.cod.2) f.dom.2 f.cod.1 f.hom dom_hom cod_hom]
  exact D.bend_eq (by typing) (by typing)

/-- The whiskering of the Int on the right is that of `D`. -/
theorem ofInt_whiskerRight (f : IntHom P) (U : P.Ob) :
    D.ofInt (IntHom.whiskerRight f U) = D.whiskerRight (D.ofInt f) U := by
  have dom_hom := f.dom_hom
  have cod_hom := f.cod_hom
  show D.bend (f.dom.1 ⊗ U) f.dom.2 (f.cod.1 ⊗ U) f.cod.2
      (f.dom.1 ◁ σ U (∂f.cod.2) ≫ f.hom ▷ U)
    = D.whiskerRight (D.bend f.dom.1 f.dom.2 f.cod.1 f.cod.2 f.hom) U
  rw [bend, bend, D.bendDom_whiskerRight f.dom.2 f.cod.1 f.dom.1 f.cod.2 U _
    (D.dom_bendCod_pos dom_hom cod_hom) (D.cod_bendCod_pos dom_hom cod_hom),
    D.bendCod_whiskerRight f.dom.1 f.cod.2 (f.dom.2 ⊗ f.cod.1) U f.hom dom_hom cod_hom]

/-- Initial: a map from the Int to `D` that preserves the positive morphisms
and the two bends is `ofInt`. -/
theorem ofInt_unique (G : IntHom P → D.Hom) (pos : ∀ a, G (IntHom.pos a) = D.pos a)
    (bendCod : ∀ A M B A' f, f.dom = (A ⊗ ∂M, B) → f.cod = (A', I) →
      G (IntHom.bendCod A M f) = D.bendCod A M (G f))
    (bendDom : ∀ M A' A B' f, f.dom = (A, I) → f.cod = (M ⊗ A', B') →
      G (IntHom.bendDom M A' f) = D.bendDom M A' (G f))
    (t : IntHom P) : G t = D.ofInt t := by
  have dom_pos : (IntHom.pos t.hom).dom = (t.dom.1 ⊗ ∂t.cod.2, I) := by
    simp only [IntHom.pos, t.dom_hom]
  have cod_pos : (IntHom.pos t.hom).cod = (t.dom.2 ⊗ t.cod.1, I) := by
    simp only [IntHom.pos, t.cod_hom]
  have key := congrArg G (IntHom.bend_pos t)
  rw [bendDom t.dom.2 t.cod.1 t.dom.1 t.cod.2 _ (IntHom.dom_bendCod dom_pos cod_pos)
    (IntHom.cod_bendCod dom_pos cod_pos),
    bendCod t.dom.1 t.cod.2 I (t.dom.2 ⊗ t.cod.1) _ dom_pos cod_pos, pos] at key
  exact key.symm

end AbstractCompact

end DisCoLean.Feedback
