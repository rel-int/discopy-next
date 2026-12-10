import DisCoLean.Feedback.Delayed
import DisCoLean.Feedback.Semicategory

/-!
# Compact semicategories, abstractly

Joyal, Street and Verity (1996) characterise the Int of a traced category
`P` as the compact closed category that has `P` as a full subcategory and in
which every object is `A ⊗ B*` for `A` and `B` in `P`, and the trace of `P`
is then a composition with its cup and its cap. `AbstractCompact P` is the
same for a symmetric category `P` with a delay, of which no feedback is
asked: a semicategory with objects `ob A B`, read `A ⊗ B*`, and

- the positive morphisms `pos a : ob X I ⟶ ob Y I` for `a : X ⟶ Y` in `P`, a
  full subcategory;
- whiskering by an object of `P` on either side, and by no other object: a
  negative object has no identity to whisker with;
- two bends, both bijections, which are the closure of a compact closed
  category with a delay:

      bendCod A M : Hom (ob (A ⊗ ∂M) B) (ob A' I) ≅ Hom (ob A B) (ob A' M)
      bendDom M A' : Hom (ob A I) (ob (M ⊗ A') B') ≅ Hom (ob A M) (ob A' B')

  a delayed input bends into a negative output, and an output into a
  negative input;
- the bends are natural on the side they leave alone, `comp_bendCod` and
  `bendDom_comp`, commute with each other and with the whiskerings, and do
  nothing to the unit;
- four laws of the loop, the composition of a positive morphism with `M` bent
  into its codomain and one with `M` bent into its domain: it is that of their
  composition with the cup, `balance`, a morphism slides around it, delayed
  on its way back in, `sliding`, the loop of a tensor is two loops,
  `joining`, and the delay preserves it, `delay_loop`.

Neither bend is natural in the object it bends, nor on the side it bends: a
morphism `k : N ⟶ M` of `P` gives none from `M*` to `N*`, and none is
whiskered by `M*`. What is left of the dinaturality of a cup and a cap is
`balance` and `sliding`, on the loop where the two meet.

Nothing is asked of an object that is not an `ob A B`, and `ob` need not be
injective: the pairs are not the objects by definition. That the positive
morphisms are whiskered as in `P` is derived, `whiskerLeft_pos` and
`pos_whiskerRight`. An identity is asked on no object, and the identities of
`P` are derived to be units, `pos_id_comp` and `comp_pos_id`. The cup
`ob M M ⟶ ob I I` and the cap `ob I I ⟶ ob (∂M) M` are the bends of two
identities.

The loop is a feedback on `P`, with every law of one, see
`DisCoLean.Feedback.Loop`. The Int of a symmetric feedback category is a
compact semicategory, `DisCoLean.Feedback.IntHom.abstractCompact`, and every
one contains the Int of its feedback, `DisCoLean.Feedback.AbstractCompact.ofInt`.
-/

namespace DisCoLean.Feedback

universe u v u' v'

open DisCoLean.Cat DisCoLean.Monoidal

section

variable (P : SymmetricDelay.{u, v})

local infixr:80 " ≫ " => P.comp
local infixr:90 " ⊗ " => P.tensor
local infixr:81 " ◁ " => P.whiskerLeft
local infixl:81 " ▷ " => P.whiskerRight
local prefix:max "∂" => P.delayOb
local notation "σ" => P.swap
local notation "I" => P.unit

/-- A compact semicategory over a symmetric category `P` with a delay, with
no assumption on what its objects are, nor a feedback on `P`. -/
structure AbstractCompact extends Semicategory.{u', v'} where
  /-- `ob A B` is the object `A ⊗ B*`. -/
  ob : P.Ob → P.Ob → Ob
  /-- The positive morphisms: `P` is a full subcategory. -/
  pos : P.Hom → Hom
  dom_pos : ∀ a, dom (pos a) = ob (P.dom a) I
  cod_pos : ∀ a, cod (pos a) = ob (P.cod a) I
  pos_comp : ∀ a b, P.cod a = P.dom b → pos (a ≫ b) = comp (pos a) (pos b)
  pos_injective : ∀ a b, pos a = pos b → a = b
  pos_full : ∀ t X Y, dom t = ob X I → cod t = ob Y I →
    ∃ a, P.dom a = X ∧ P.cod a = Y ∧ pos a = t
  /-- Whiskering by a positive object, on the left and on the right. -/
  whiskerLeft : P.Ob → Hom → Hom
  whiskerRight : Hom → P.Ob → Hom
  dom_whiskerLeft : ∀ U t A B, dom t = ob A B → dom (whiskerLeft U t) = ob (U ⊗ A) B
  cod_whiskerLeft : ∀ U t A B, cod t = ob A B → cod (whiskerLeft U t) = ob (U ⊗ A) B
  dom_whiskerRight : ∀ t U A B, dom t = ob A B → dom (whiskerRight t U) = ob (A ⊗ U) B
  cod_whiskerRight : ∀ t U A B, cod t = ob A B → cod (whiskerRight t U) = ob (A ⊗ U) B
  /-- Whiskering on the left preserves composition. -/
  whiskerLeft_comp : ∀ U s t, cod s = dom t →
    whiskerLeft U (comp s t) = comp (whiskerLeft U s) (whiskerLeft U t)
  /-- `bendCod A M t : ob A B ⟶ ob A' M` for `t : ob (A ⊗ ∂M) B ⟶ ob A' I`:
  a delayed input bends into a negative output. -/
  bendCod : P.Ob → P.Ob → Hom → Hom
  dom_bendCod : ∀ A M B A' t, dom t = ob (A ⊗ ∂M) B → cod t = ob A' I →
    dom (bendCod A M t) = ob A B
  cod_bendCod : ∀ A M B A' t, dom t = ob (A ⊗ ∂M) B → cod t = ob A' I →
    cod (bendCod A M t) = ob A' M
  bendCod_injective : ∀ A M B A' s t, dom s = ob (A ⊗ ∂M) B → cod s = ob A' I →
    dom t = ob (A ⊗ ∂M) B → cod t = ob A' I → bendCod A M s = bendCod A M t → s = t
  bendCod_surjective : ∀ A M B A' t, dom t = ob A B → cod t = ob A' M →
    ∃ s, dom s = ob (A ⊗ ∂M) B ∧ cod s = ob A' I ∧ bendCod A M s = t
  /-- `bendDom M A' t : ob A M ⟶ ob A' B'` for `t : ob A I ⟶ ob (M ⊗ A') B'`:
  an output bends into a negative input. -/
  bendDom : P.Ob → P.Ob → Hom → Hom
  dom_bendDom : ∀ M A' A B' t, dom t = ob A I → cod t = ob (M ⊗ A') B' →
    dom (bendDom M A' t) = ob A M
  cod_bendDom : ∀ M A' A B' t, dom t = ob A I → cod t = ob (M ⊗ A') B' →
    cod (bendDom M A' t) = ob A' B'
  bendDom_injective : ∀ M A' A B' s t, dom s = ob A I → cod s = ob (M ⊗ A') B' →
    dom t = ob A I → cod t = ob (M ⊗ A') B' → bendDom M A' s = bendDom M A' t → s = t
  bendDom_surjective : ∀ M A' A B' t, dom t = ob A M → cod t = ob A' B' →
    ∃ s, dom s = ob A I ∧ cod s = ob (M ⊗ A') B' ∧ bendDom M A' s = t
  /-- Bending the unit does nothing. -/
  bendCod_unit : ∀ A B A' t, dom t = ob A B → cod t = ob A' I → bendCod A I t = t
  bendDom_unit : ∀ A A' B' t, dom t = ob A I → cod t = ob A' B' → bendDom I A' t = t
  /-- Bending the codomain is natural in the domain. -/
  comp_bendCod : ∀ M A₀ B₀ A B A' g f, dom g = ob A₀ B₀ → cod g = ob A B →
    dom f = ob (A ⊗ ∂M) B → cod f = ob A' I →
    comp g (bendCod A M f) = bendCod A₀ M (comp (whiskerRight g (∂M)) f)
  /-- Bending the domain is natural in the codomain. -/
  bendDom_comp : ∀ M A A' B' A'' B'' p h, dom p = ob A I → cod p = ob (M ⊗ A') B' →
    dom h = ob A' B' → cod h = ob A'' B'' →
    comp (bendDom M A' p) h = bendDom M A'' (comp p (whiskerLeft M h))
  /-- The two bends commute. -/
  bendCod_bendDom : ∀ A N M A' p, dom p = ob (A ⊗ ∂N) I → cod p = ob (M ⊗ A') I →
    bendCod A N (bendDom M A' p) = bendDom M A' (bendCod A N p)
  /-- Whiskering on the left commutes with bending the codomain. -/
  whiskerLeft_bendCod : ∀ U A M B A' f, dom f = ob (A ⊗ ∂M) B → cod f = ob A' I →
    whiskerLeft U (bendCod A M f) = bendCod (U ⊗ A) M (whiskerLeft U f)
  /-- Whiskering on the right commutes with bending the domain. -/
  bendDom_whiskerRight : ∀ M A' A B' U p, dom p = ob A I → cod p = ob (M ⊗ A') B' →
    whiskerRight (bendDom M A' p) U = bendDom M (A' ⊗ U) (whiskerRight p U)
  /-- Whiskering on the right passes the delayed input that is bent. -/
  bendCod_whiskerRight : ∀ A M A' U a, P.dom a = A ⊗ ∂M → P.cod a = A' →
    whiskerRight (bendCod A M (pos a)) U
      = bendCod (A ⊗ U) M (pos (A ◁ σ U (∂M) ≫ a ▷ U))
  /-- Whiskering on the left passes the output that is bent. -/
  whiskerLeft_bendDom : ∀ U A M Z b, P.dom b = A → P.cod b = M ⊗ Z →
    whiskerLeft U (bendDom M Z (pos b))
      = bendDom M (U ⊗ Z) (pos (U ◁ b ≫ σ U M ▷ Z))
  /-- The loop of two morphisms is that of their composition with the cup:
  what comes between the two bends is on either side of them. -/
  balance : ∀ X Y Z M a b, P.dom a = X ⊗ ∂M → P.cod a = Y → P.dom b = Y →
    P.cod b = M ⊗ Z → comp (bendCod X M (pos a)) (bendDom M Z (pos b))
      = comp (bendCod X M (pos (a ≫ b))) (bendDom M Z (pos (P.id (M ⊗ Z))))
  /-- A morphism slides around the loop, delayed on its way back in. -/
  sliding : ∀ X Z M N a k, P.dom a = X ⊗ ∂M → P.cod a = N ⊗ Z → P.dom k = N →
    P.cod k = M →
    comp (bendCod X M (pos (a ≫ k ▷ Z))) (bendDom M Z (pos (P.id (M ⊗ Z))))
      = comp (bendCod X N (pos (X ◁ P.delay k ≫ a))) (bendDom N Z (pos (P.id (N ⊗ Z))))
  /-- The loop of a tensor is the loop of its second factor inside that of
  its first. -/
  joining : ∀ X Z M N g, P.dom g = X ⊗ ∂(M ⊗ N) → P.cod g = (M ⊗ N) ⊗ Z →
    comp (bendCod X (M ⊗ N) (pos g)) (bendDom (M ⊗ N) Z (pos (P.id ((M ⊗ N) ⊗ Z))))
      = comp (bendCod X M (comp (bendCod (X ⊗ ∂M) N (pos (g ≫ σ M N ▷ Z)))
          (bendDom N (M ⊗ Z) (pos (P.id (N ⊗ M ⊗ Z))))))
        (bendDom M Z (pos (P.id (M ⊗ Z))))
  /-- The delay preserves the loop. -/
  delay_loop : ∀ X Z M g c, P.dom g = X ⊗ ∂M → P.cod g = M ⊗ Z →
    comp (bendCod X M (pos g)) (bendDom M Z (pos (P.id (M ⊗ Z)))) = pos c →
    comp (bendCod (∂X) (∂M) (pos (P.delay g)))
        (bendDom (∂M) (∂Z) (pos (P.id (∂M ⊗ ∂Z))))
      = pos (P.delay c)

end

namespace AbstractCompact

variable {P : SymmetricDelay.{u, v}} (D : AbstractCompact.{u, v, u', v'} P)

local infixr:80 " ≫ " => P.comp
local infixr:90 " ⊗ " => P.tensor
local infixr:81 " ◁ " => P.whiskerLeft
local infixl:81 " ▷ " => P.whiskerRight
local prefix:max "∂" => P.delayOb
local notation "σ" => P.swap
local notation "I" => P.unit

/-- The cup of `M`, from `M ⊗ M*` to the unit: the identity of `M`, its
output bent. -/
def cup (M : P.Ob) : D.Hom := D.bendDom M I (D.pos (P.id M))

/-- The cap of `M`, from the unit to `∂M ⊗ M*`: the identity of the delay of
`M`, its input bent. -/
def cap (M : P.Ob) : D.Hom := D.bendCod I M (D.pos (P.id (∂M)))

theorem dom_cup (M : P.Ob) : D.dom (D.cup M) = D.ob M M :=
  D.dom_bendDom M I M I _ (by rw [D.dom_pos, P.dom_id]) (by rw [D.cod_pos]; typing)

theorem cod_cup (M : P.Ob) : D.cod (D.cup M) = D.ob I I :=
  D.cod_bendDom M I M I _ (by rw [D.dom_pos, P.dom_id]) (by rw [D.cod_pos]; typing)

theorem dom_cap (M : P.Ob) : D.dom (D.cap M) = D.ob I I :=
  D.dom_bendCod I M I (∂M) _ (by rw [D.dom_pos]; typing) (by rw [D.cod_pos, P.cod_id])

theorem cod_cap (M : P.Ob) : D.cod (D.cap M) = D.ob (∂M) M :=
  D.cod_bendCod I M I (∂M) _ (by rw [D.dom_pos]; typing) (by rw [D.cod_pos, P.cod_id])

section typed

variable {X Y Z M : P.Ob} {a : P.Hom}

theorem dom_bendCod_pos (dom_a : P.dom a = X ⊗ ∂M) (cod_a : P.cod a = Y) :
    D.dom (D.bendCod X M (D.pos a)) = D.ob X I :=
  D.dom_bendCod X M I Y _ (by rw [D.dom_pos, dom_a]) (by rw [D.cod_pos, cod_a])

theorem cod_bendCod_pos (dom_a : P.dom a = X ⊗ ∂M) (cod_a : P.cod a = Y) :
    D.cod (D.bendCod X M (D.pos a)) = D.ob Y M :=
  D.cod_bendCod X M I Y _ (by rw [D.dom_pos, dom_a]) (by rw [D.cod_pos, cod_a])

theorem dom_bendDom_pos (dom_a : P.dom a = Y) (cod_a : P.cod a = M ⊗ Z) :
    D.dom (D.bendDom M Z (D.pos a)) = D.ob Y M :=
  D.dom_bendDom M Z Y I _ (by rw [D.dom_pos, dom_a]) (by rw [D.cod_pos, cod_a])

theorem cod_bendDom_pos (dom_a : P.dom a = Y) (cod_a : P.cod a = M ⊗ Z) :
    D.cod (D.bendDom M Z (D.pos a)) = D.ob Z I :=
  D.cod_bendDom M Z Y I _ (by rw [D.dom_pos, dom_a]) (by rw [D.cod_pos, cod_a])

end typed

/-- Every morphism from `N ⊗ M*` to the unit is the bend of a morphism from
`N` to `M`: the cup is that of the identity. -/
theorem exists_cup (t : D.Hom) (N M : P.Ob) (dom_t : D.dom t = D.ob N M)
    (cod_t : D.cod t = D.ob I I) :
    ∃ k, P.dom k = N ∧ P.cod k = M ∧ D.bendDom M I (D.pos k) = t := by
  obtain ⟨s, dom_s, cod_s, rfl⟩ := D.bendDom_surjective M I N I t dom_t cod_t
  obtain ⟨k, dom_k, cod_k, rfl⟩ := D.pos_full s N (M ⊗ I) dom_s cod_s
  exact ⟨k, dom_k, cod_k.trans (P.tensor_unit M), rfl⟩

/-- A positive morphism is whiskered on the left as in `P`. -/
theorem whiskerLeft_pos (U : P.Ob) (a : P.Hom) : D.whiskerLeft U (D.pos a) = D.pos (U ◁ a) := by
  have key := D.whiskerLeft_bendDom U (P.dom a) I (P.cod a) a rfl (by typing)
  rw [D.bendDom_unit (P.dom a) (P.cod a) I _ (D.dom_pos a) (D.cod_pos a), P.swap_unit_right,
    P.id_whiskerRight, P.comp_id_of (by typing)] at key
  rw [key, D.bendDom_unit (U ⊗ P.dom a) (U ⊗ P.cod a) I _ (by rw [D.dom_pos]; typing)
    (by rw [D.cod_pos]; typing)]

/-- A positive morphism is whiskered on the right as in `P`. -/
theorem pos_whiskerRight (a : P.Hom) (U : P.Ob) :
    D.whiskerRight (D.pos a) U = D.pos (a ▷ U) := by
  have key := D.bendCod_whiskerRight (P.dom a) I (P.cod a) U a (by typing) rfl
  rw [D.bendCod_unit (P.dom a) I (P.cod a) _ (D.dom_pos a) (D.cod_pos a), P.delayOb_unit,
    P.swap_unit_right, P.whiskerLeft_id, P.id_comp_of (by typing)] at key
  rw [key, D.bendCod_unit (P.dom a ⊗ U) I (P.cod a ⊗ U) _ (by rw [D.dom_pos]; typing)
    (by rw [D.cod_pos]; typing)]

/-- The identity of a positive object is one for every morphism from it,
whatever its codomain. -/
theorem pos_id_comp (t : D.Hom) (X A' M : P.Ob) (dom_t : D.dom t = D.ob X I)
    (cod_t : D.cod t = D.ob A' M) : D.comp (D.pos (P.id X)) t = t := by
  obtain ⟨s, dom_s, cod_s, rfl⟩ := D.bendCod_surjective X M I A' t dom_t cod_t
  obtain ⟨a, dom_a, cod_a, rfl⟩ := D.pos_full s (X ⊗ ∂M) A' dom_s cod_s
  rw [D.comp_bendCod M X I X I A' _ _ (by rw [D.dom_pos, P.dom_id])
    (by rw [D.cod_pos, P.cod_id]) dom_s cod_s, D.pos_whiskerRight,
    ← D.pos_comp _ _ (by typing), P.id_whiskerRight, P.id_comp_of dom_a]

/-- The identity of a positive object is one for every morphism to it,
whatever its domain. -/
theorem comp_pos_id (t : D.Hom) (A M Z : P.Ob) (dom_t : D.dom t = D.ob A M)
    (cod_t : D.cod t = D.ob Z I) : D.comp t (D.pos (P.id Z)) = t := by
  obtain ⟨s, dom_s, cod_s, rfl⟩ := D.bendDom_surjective M Z A I t dom_t cod_t
  obtain ⟨b, dom_b, cod_b, rfl⟩ := D.pos_full s A (M ⊗ Z) dom_s cod_s
  rw [D.bendDom_comp M A Z I Z I _ _ dom_s cod_s (by rw [D.dom_pos, P.dom_id])
    (by rw [D.cod_pos, P.cod_id]), D.whiskerLeft_pos, ← D.pos_comp _ _ (by typing),
    P.whiskerLeft_id, P.comp_id_of cod_b]

end AbstractCompact

end DisCoLean.Feedback
