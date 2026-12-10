import DisCoLean.Feedback

/-!
# What is proved of the geometry of delayed interaction

A feedback category `C` generates a compact semicategory: its morphisms are
the terms of `DisCoLean.Feedback.Term` up to the equations `Eqv`, between
pairs of a positive and a negative object of `C`. The morphisms of `C` are
its positive morphisms and this inclusion is a fully faithful functor. The
well typed terms are a `CompactSemicategory`, the free one on `C`. Both
half-delays of a compact semicategory are feedback functors, which on the
terms is the law `StrictFeedback.delay_feedback` of `C`. The sliding of
the feedback is that of the cup then that of the cap, and every pair of
objects has an identity, so that the terms are a category. Strict
monoidal semicategories are defined with whiskerings in place of the tensor
with an identity. The Int of a symmetric feedback category, composed by
feedback, is a semicategory in which the feedback category is the full
subcategory of positive objects. It is a compact semicategory in an abstract
sense, with no assumption on the objects, every one of which contains it, and
the free one on the feedback category. The
definitions are restated by `rfl`, and `Audit.lean` covers this file. The
Python counterpart is `discopy.interaction.Semicompact`, over a symmetric
feedback category, and no theorem here is about it.
-/

namespace DisCoLean.Statements.Feedback

open _root_.DisCoLean.Feedback _root_.DisCoLean.Feedback.Term

variable {C : StrictFeedback}

/-! ## Definitions -/

/-- The boundary of the generators: a positive morphism between positive
objects, a negative one between negative objects and reversed, the cup from
an object on both sides and the cap to it, delayed on the positive side. -/
theorem boundary_def (f : C.Hom) (X : C.Ob) :
    (pos f).dom = (C.dom f, C.unit) ∧ (pos f).cod = (C.cod f, C.unit)
    ∧ (neg f).dom = (C.unit, C.cod f) ∧ (neg f).cod = (C.unit, C.dom f)
    ∧ (cup X).dom = (X, X) ∧ (cup X).cod = (C.unit, C.unit)
    ∧ (cap X).dom = (C.unit, C.unit) ∧ (cap X).cod = (C.delayOb X, X) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The boundary of a composition and of a whiskering, by a positive and a
negative object on the left. -/
theorem boundary_comp_def (t u : Term C) (P N : C.Ob) :
    (comp t u).dom = t.dom ∧ (comp t u).cod = u.cod
    ∧ (whisk P N t).dom = (C.tensor P t.dom.1, C.tensor N t.dom.2)
    ∧ (whisk P N t).cod = (C.tensor P t.cod.1, C.tensor N t.cod.2) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A term runs on a morphism `ψ : P ⊗ Y⁺ ⟶ B ⊗ N ⊗ Y⁻` of `C`: a positive
morphism is composed before it and a negative one after it, a cup whiskers
it and a cap feeds it back. -/
theorem run_def (f ψ : C.Hom) (X B P N : C.Ob) :
    (pos f).run B P N ψ = C.comp (C.whiskerLeft P f) ψ
    ∧ (neg f).run B P N ψ = C.comp ψ (C.whiskerLeft (C.tensor B N) f)
    ∧ (cup X).run B P N ψ = C.whiskerRight ψ X
    ∧ (cap X).run B P N ψ = C.feedback P (C.tensor B N) X ψ := ⟨rfl, rfl, rfl, rfl⟩

/-- A composition runs its second term first, and a whiskered term runs with
more whiskered on its left. -/
theorem run_comp_def (t u : Term C) (ψ : C.Hom) (B P N P' N' : C.Ob) :
    (comp t u).run B P N ψ = t.run B P N (u.run B P N ψ)
    ∧ (whisk P' N' t).run B P N ψ = t.run B (C.tensor P P') (C.tensor N N') ψ :=
  ⟨rfl, rfl⟩

/-! ## Theorems -/

/-- The equations are between parallel terms, well typed together. -/
theorem eqv_parallel {t u : Term C} (eqv : Eqv C t u) :
    t.dom = u.dom ∧ t.cod = u.cod ∧ (t.WellTyped ↔ u.WellTyped) :=
  ⟨eqv.dom_eq, eqv.cod_eq, eqv.wellTyped_iff⟩

/-- The geometry of delayed interaction is sound: equal terms run the same.
A broken model would be one where a law of feedback is not used, e.g. a cap
that does not feed back. -/
theorem interaction_sound {t u : Term C} (eqv : Eqv C t u)
    (wellTyped : t.WellTyped) {B P N : C.Ob} {ψ : C.Hom}
    (dom_ψ : C.dom ψ = C.tensor P t.cod.1)
    (cod_ψ : C.cod ψ = C.tensor B (C.tensor N t.cod.2)) :
    t.run B P N ψ = u.run B P N ψ :=
  eqv.run_eq wellTyped ⟨dom_ψ, cod_ψ⟩

/-- The inclusion is a functor, into the positive morphisms: it preserves
composition, and the identity of `C` on an object is one for every term from
or to it. -/
theorem inclusion_functor (f g : C.Hom) (composable : C.cod f = C.dom g)
    (t : Term C) (X : C.Ob) :
    Eqv C (pos (C.comp f g)) (comp (pos f) (pos g))
    ∧ (t.dom = (X, C.unit) → Eqv C (comp (pos (C.id X)) t) t)
    ∧ (t.cod = (X, C.unit) → Eqv C (comp t (pos (C.id X))) t) :=
  ⟨.pos_comp f g composable, .pos_id_comp t X, .comp_pos_id t X⟩

/-- The inclusion preserves the feedback: that of `C` is the loop of a cap
and a cup around the morphism. -/
theorem inclusion_feedback (X Y M : C.Ob) (f : C.Hom)
    (dom_f : C.dom f = C.tensor X (C.delayOb M)) (cod_f : C.cod f = C.tensor Y M) :
    Eqv C (pos (C.feedback X Y M f))
      (comp (comp (whisk X C.unit (cap M)) (whisk C.unit M (pos f)))
        (whisk Y C.unit (cup M))) :=
  .loop_pos X Y M f dom_f cod_f

/-- The inclusion is faithful: two morphisms of `C` equal as positive
morphisms are equal. The equations collapse nothing of `C`. -/
theorem inclusion_faithful {f g : C.Hom} (eqv : Eqv C (pos f) (pos g)) : f = g :=
  eqv.faithful

/-- The inclusion is full: a well typed term between positive objects, with
any caps, cups and negative morphisms inside, is a morphism of `C` between
them. -/
theorem inclusion_full (t : Term C) (wellTyped : t.WellTyped) {X Y : C.Ob}
    (dom_t : t.dom = (X, C.unit)) (cod_t : t.cod = (Y, C.unit)) :
    ∃ f, C.dom f = X ∧ C.cod f = Y ∧ Eqv C t (pos f) :=
  ⟨t.toHom, (t.toHom_into wellTyped dom_t cod_t).1,
    (t.toHom_into wellTyped dom_t cod_t).2, t.full wellTyped dom_t cod_t⟩

/-- The inclusion of the opposite of `C` as the negative morphisms is
faithful too. -/
theorem inclusion_faithful_neg {f g : C.Hom} (eqv : Eqv C (neg f) (neg g)) : f = g :=
  eqv.faithful_neg

/-! ## Freeness: definitions -/

/-- The compact semicategory of terms has `C` both positive and negative, the
half-delay from positive to negative its identity and the one back its delay,
which preserves the feedback by the law `delay_feedback` of `C`. -/
theorem compact_def (f : C.Hom) (X : C.Ob) :
    (Term.compact C).pos = C ∧ (Term.compact C).neg = C
    ∧ (Term.compact C).posHalf.ob X = X ∧ (Term.compact C).posHalf.map f = f
    ∧ (Term.compact C).negHalf.ob X = C.delayOb X
    ∧ (Term.compact C).negHalf.map f = C.delay f := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Its morphisms are the well typed terms, compared up to `Eqv`, with the
boundary and the generators of terms. -/
theorem compact_hom_def (t u : Typed C) (f : C.Hom) (X P N : C.Ob) :
    ((Term.compact C).eqv t u ↔ Eqv C t.1 u.1)
    ∧ (Term.compact C).dom t = t.1.dom ∧ (Term.compact C).cod t = t.1.cod
    ∧ ((Term.compact C).posHom f).1 = pos f ∧ ((Term.compact C).negHom f).1 = neg f
    ∧ ((Term.compact C).cup X).1 = cup X ∧ ((Term.compact C).cap X).1 = cap X
    ∧ ((Term.compact C).whisk P N t).1 = whisk P N t.1 :=
  ⟨Iff.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two well typed terms that compose have their composition for composite. -/
theorem compact_comp_def (t u : Typed C) (composable : t.1.cod = u.1.dom) :
    ((Term.compact C).comp t u).1 = comp t.1 u.1 := Typed.val_comp_of composable

/-- A feedback functor `F` into the positive category of a compact
semicategory evaluates a term there: the positive side by `F`, the negative
one by `F` then the half-delay. -/
theorem eval_def (D : CompactSemicategory) (F : StrictFeedback.Functor C D.pos)
    (f : C.Hom) (X P N : C.Ob) (t u : Term C) :
    (pos f).eval D F = D.posHom (F.map f)
    ∧ (neg f).eval D F = D.negHom (D.posHalf.map (F.map f))
    ∧ (cup X).eval D F = D.cup (F.ob X)
    ∧ (cap X).eval D F = D.cap (D.posHalf.ob (F.ob X))
    ∧ (comp t u).eval D F = D.comp (t.eval D F) (u.eval D F)
    ∧ (whisk P N t).eval D F
      = D.whisk (F.ob P) (D.posHalf.ob (F.ob N)) (t.eval D F) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Freeness: theorems -/

/-- The feedback category embeds in the compact semicategory of terms as its
positive morphisms, and its opposite as the negative ones: both inclusions
reflect the equivalence of terms. A broken model would add an equation that
identifies two morphisms of `C`. -/
theorem compact_subcategories {f g : C.Hom} :
    ((Term.compact C).eqv ((Term.compact C).posHom f) ((Term.compact C).posHom g) → f = g)
    ∧ ((Term.compact C).eqv ((Term.compact C).negHom f) ((Term.compact C).negHom g)
      → f = g) :=
  ⟨(Term.compact C).posHom_injective, (Term.compact C).negHom_injective⟩

/-- Both half-delays of a compact semicategory are feedback functors: each
preserves the delay, since either composite is the delay, and the feedback,
by its law. A broken definition would let a half-delay forget a loop, e.g.
the one back, which is the delay on the terms. -/
theorem half_delays_feedback (D : CompactSemicategory) :
    (∃ F : StrictFeedback.Functor D.pos D.neg, F.toFunctor = D.posHalf)
    ∧ ∃ G : StrictFeedback.Functor D.neg D.pos, G.toFunctor = D.negHalf :=
  ⟨⟨D.posHalfFunctor, rfl⟩, ⟨D.negHalfFunctor, rfl⟩⟩

/-- Evaluation is sound: equivalent well typed terms evaluate the same in
every compact semicategory. A broken presentation would have an equation
that some compact semicategory does not satisfy. -/
theorem eval_sound (D : CompactSemicategory) (F : StrictFeedback.Functor C D.pos)
    {t u : Term C} (eqv : Eqv C t u) (wellTyped : t.WellTyped) :
    D.eqv (t.eval D F) (u.eval D F) :=
  eqv.eval_eqv D F wellTyped

/-- Freeness, existence: a feedback functor from `C` into the positive
category of a compact semicategory, whose half-delays both preserve the
feedback, extends to a functor of compact semicategories from the terms, the
evaluation. -/
theorem free_exists (D : CompactSemicategory) (F : StrictFeedback.Functor C D.pos) :
    ∃ G : CompactSemicategory.Functor (Term.compact C) D,
      G.pos = F ∧ ∀ t, G.map t = t.1.eval D F :=
  ⟨Term.evalFunctor D F, rfl, fun _ => rfl⟩

/-- Freeness, uniqueness: two functors of compact semicategories from the
terms that agree on `C` agree on the negative category, and on every term up
to the equivalence of `D`. The terms are a compact semicategory under the law
of both half-delays, so freeness is among those. -/
theorem free_unique (D : CompactSemicategory)
    (G G' : CompactSemicategory.Functor (Term.compact C) D) (equal : G.pos = G'.pos) :
    (∀ X, G.neg.ob X = G'.neg.ob X) ∧ (∀ f, G.neg.map f = G'.neg.map f)
    ∧ ∀ t, D.eqv (G.map t) (G'.map t) := by
  refine ⟨fun X => ?_, fun f => ?_, G.unique G' equal⟩
  · exact (G.ob_posHalf X).trans ((congrArg (fun F => D.posHalf.ob (F.ob X)) equal).trans
      (G'.ob_posHalf X).symm)
  · exact (G.map_posHalf f).trans ((congrArg (fun F => D.posHalf.map (F.map f)) equal).trans
      (G'.map_posHalf f).symm)

/-- The sliding of the feedback is two slidings. A morphism `k : N ⟶ M` on
the memory of a loop slides through the cup to the negative morphism of its
half-delay, then through the cap to the positive morphism of the half-delay
of that, its delay, and the two loops are equal. The proof uses neither the
sliding law of the positive category nor that its inclusion is injective. A
broken definition would have a cup or a cap that is not dinatural, where a
loop would not slide. -/
theorem sliding_from_cup_and_cap (D : CompactSemicategory) (X Y M N : D.pos.Ob)
    (f k : D.pos.Hom) (dom_f : D.pos.dom f = D.pos.tensor X (D.pos.delayOb M))
    (cod_f : D.pos.cod f = D.pos.tensor Y N) (dom_k : D.pos.dom k = N)
    (cod_k : D.pos.cod k = M) :
    D.eqv
      (D.comp (D.whisk Y (D.posHalf.ob M) (D.posHom k)) (D.whisk Y D.neg.unit (D.cup M)))
      (D.comp (D.whisk (D.pos.tensor Y N) D.neg.unit (D.negHom (D.posHalf.map k)))
        (D.whisk Y D.neg.unit (D.cup N)))
    ∧ D.eqv
      (D.comp (D.whisk X D.neg.unit (D.cap (D.posHalf.ob M)))
        (D.whisk (D.pos.tensor X (D.pos.delayOb M)) D.neg.unit
          (D.negHom (D.posHalf.map k))))
      (D.comp (D.whisk X D.neg.unit (D.cap (D.posHalf.ob N)))
        (D.whisk X (D.posHalf.ob N) (D.posHom (D.pos.delay k))))
    ∧ D.eqv
      (D.posHom (D.pos.feedback X Y M (D.pos.comp f (D.pos.whiskerLeft Y k))))
      (D.posHom (D.pos.feedback X Y N
        (D.pos.comp (D.pos.whiskerLeft X (D.pos.delay k)) f))) :=
  ⟨D.cup_sliding Y M N k dom_k cod_k, D.cap_sliding X M N k dom_k cod_k,
    D.sliding_of_cup_cap X Y M N f k dom_f cod_f dom_k cod_k⟩

/-- Every pair of objects has an identity, that of the positive object
whiskered by the negative one: it is a unit for every term from the pair and
for every term to it. The equations ask for one on a positive and on a
negative object only, and the cup of the unit, its dinaturality and the
naturality of whiskering give the others, so that the terms are a category. A
broken reading would be one where composing with a mixed object costs a
delay, as it would if composition were a feedback. -/
theorem terms_have_identities (t : Term C) (X : C.Ob × C.Ob) :
    identity X = whisk C.unit X.2 (pos (C.id X.1))
    ∧ (identity X).dom = X ∧ (identity X).cod = X
    ∧ Eqv C (comp (identity t.dom) t) t ∧ Eqv C (comp t (identity t.cod)) t :=
  ⟨rfl, dom_identity X, cod_identity X, .identity_comp t, .comp_identity t⟩

/-! ## Monoidal semicategories -/

/-- A strict monoidal semicategory is a strict monoidal category without
identities, its tensor given by the whiskerings: a feedback category is one,
with its own composition, tensor and whiskerings. -/
theorem semicategory_def (f g : C.Hom) (X Y : C.Ob) :
    C.semicategory.comp f g = C.comp f g ∧ C.semicategory.unit = C.unit
    ∧ C.semicategory.tensor X Y = C.tensor X Y
    ∧ C.semicategory.whiskerLeft X f = C.whiskerLeft X f
    ∧ C.semicategory.whiskerRight f X = C.whiskerRight f X := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- In a strict monoidal semicategory an idempotent of the unit, e.g. an
identity of it, whiskers to an idempotent of every object that commutes with
every morphism: this is how the terms get their identities back. A broken
definition would drop the interchange law, where it need not commute. -/
theorem unit_idempotent_central (S : StrictMonoidalSemicategory) (e t : S.Hom) (X : S.Ob)
    (dom_e : S.dom e = S.unit) (cod_e : S.cod e = S.unit) (idempotent : S.comp e e = e) :
    S.comp (S.whiskerRight e (S.dom t)) t = S.comp t (S.whiskerRight e (S.cod t))
    ∧ S.comp (S.whiskerRight e X) (S.whiskerRight e X) = S.whiskerRight e X :=
  ⟨S.whiskerRight_central e t dom_e cod_e, S.whiskerRight_idempotent e X dom_e cod_e idempotent⟩

/-! ## The Int of a symmetric feedback category: definitions -/

section Int

variable {S : SymmetricFeedback}

/-- The feedback over a memory in the middle of
`f : X ⊗ ∂M ⊗ X' ⟶ Y ⊗ M ⊗ Y'` swaps it to the right on its way in and on its
way out. -/
theorem feedbackMid_def (X X' Y Y' M : S.Ob) (f : S.Hom) :
    S.feedbackMid X X' Y Y' M f = S.feedback (S.tensor X X') (S.tensor Y Y') M
      (S.comp (S.comp (S.whiskerLeft X (S.swap X' (S.delayOb M))) f)
        (S.whiskerLeft Y (S.swap M Y'))) := rfl

/-- A morphism of the Int from `(X⁺, X⁻)` to `(Y⁺, Y⁻)` is a morphism
`X⁺ ⊗ ∂Y⁻ ⟶ X⁻ ⊗ Y⁺`, and two that compose are composed side by side, the
negative object they share fed back from the middle. -/
theorem int_def (f g : IntHom S) :
    S.dom f.hom = S.tensor f.dom.1 (S.delayOb f.cod.2)
    ∧ S.cod f.hom = S.tensor f.dom.2 f.cod.1
    ∧ f.compHom g = S.feedbackMid f.dom.1 (S.delayOb g.cod.2) f.dom.2 g.cod.1 f.cod.2
      (S.comp (S.whiskerRight f.hom (S.delayOb g.cod.2)) (S.whiskerLeft f.dom.2 g.hom))
    ∧ (f.cod = g.dom → (f.comp g).hom = f.compHom g) :=
  ⟨f.dom_hom, f.cod_hom, rfl, IntHom.hom_comp⟩

/-- A morphism of the feedback category is one of its Int, between positive
objects. -/
theorem int_pos_def (f : S.Hom) :
    (IntHom.pos f).dom = (S.dom f, S.unit) ∧ (IntHom.pos f).cod = (S.cod f, S.unit)
    ∧ (IntHom.pos f).hom = f := ⟨rfl, rfl, rfl⟩

/-- A morphism `f : X ⊗ ∂M ⟶ P` bends into one from `(X, I)` to `(P, M)`. The
cup of `M` beside `Y` goes from `(Y ⊗ M, M)` to `(Y, I)` and is their
symmetry, and the cap of `M` goes from `(I, I)` to `(∂M, M)` and is the
identity of the delay of `M`. -/
theorem int_cup_cap_def (X P Y M : S.Ob) (f : S.Hom)
    (dom_f : S.dom f = S.tensor X (S.delayOb M)) (cod_f : S.cod f = P) :
    (IntHom.bend X P M f dom_f cod_f).dom = (X, S.unit)
    ∧ (IntHom.bend X P M f dom_f cod_f).cod = (P, M)
    ∧ (IntHom.bend X P M f dom_f cod_f).hom = f
    ∧ (IntHom.cup Y M).dom = (S.tensor Y M, M) ∧ (IntHom.cup Y M).cod = (Y, S.unit)
    ∧ (IntHom.cup Y M).hom = S.swap Y M
    ∧ (IntHom.cap M).dom = (S.unit, S.unit) ∧ (IntHom.cap M).cod = (S.delayOb M, M)
    ∧ (IntHom.cap M).hom = S.id (S.delayOb M) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The Int of a symmetric feedback category: theorems -/

/-- Two feedbacks over the middle commute: which of two memories is fed back
first does not matter. A broken definition would have a delay that does not
preserve the symmetry, where the two memories could not be exchanged. -/
theorem feedbacks_commute (A B A' B' Y Z : S.Ob) (f : S.Hom)
    (dom_f : S.dom f = S.tensor A (S.tensor (S.delayOb Y) (S.tensor (S.delayOb Z) B)))
    (cod_f : S.cod f = S.tensor A' (S.tensor Y (S.tensor Z B'))) :
    S.feedbackMid A B A' B' Z
        (S.feedbackMid A (S.tensor (S.delayOb Z) B) A' (S.tensor Z B') Y f)
      = S.feedbackMid A B A' B' Y
        (S.feedbackMid (S.tensor A (S.delayOb Y)) B (S.tensor A' Y) B' Z f) :=
  S.feedbackMid_comm A B A' B' Y Z f dom_f cod_f

/-- The Int is a semicategory: the composition of two morphisms that compose
goes from the domain of the first to the codomain of the second, and it is
associative. A broken composition would feed back with the memory undelayed,
which a feedback category cannot. -/
theorem int_semicategory (f g k : IntHom S) (composable : f.cod = g.dom)
    (composable' : g.cod = k.dom) :
    (f.comp g).dom = f.dom ∧ (f.comp g).cod = g.cod
    ∧ (f.comp g).comp k = f.comp (g.comp k) :=
  ⟨IntHom.dom_comp composable, IntHom.cod_comp composable,
    IntHom.assoc f g k composable composable'⟩

/-- The feedback category is a subcategory of its Int: the inclusion
preserves composition, and the identity of a positive object is one for every
morphism from or to it. -/
theorem int_inclusion_functor (f g : S.Hom) (composable : S.cod f = S.dom g)
    (t : IntHom S) (X : S.Ob) :
    IntHom.pos (S.comp f g) = (IntHom.pos f).comp (IntHom.pos g)
    ∧ (t.dom = (X, S.unit) → (IntHom.pos (S.id X)).comp t = t)
    ∧ (t.cod = (X, S.unit) → t.comp (IntHom.pos (S.id X)) = t) :=
  ⟨IntHom.pos_comp f g composable, IntHom.pos_id_comp t X, IntHom.comp_pos_id t X⟩

/-- The inclusion is fully faithful: equal positive morphisms are equal in
the feedback category, and every morphism of the Int between positive objects
is a morphism of the feedback category between them. -/
theorem int_inclusion_fully_faithful {f g : S.Hom} (t : IntHom S) (X Y : S.Ob) :
    (IntHom.pos f = IntHom.pos g → f = g)
    ∧ (t.dom = (X, S.unit) → t.cod = (Y, S.unit) →
      S.dom t.hom = X ∧ S.cod t.hom = Y ∧ t = IntHom.pos t.hom) :=
  ⟨IntHom.pos_injective, IntHom.full t X Y⟩

/-- A morphism between negative objects, from `(I, B)` to `(I, A)`, is a
morphism from the delay of `A` to `B`: the negative morphisms are not the
opposite of the feedback category, and an identity among them would be a
morphism from the delay of an object to it. -/
theorem int_negative (t : IntHom S) (A B : S.Ob) (dom_t : t.dom = (S.unit, B))
    (cod_t : t.cod = (S.unit, A)) : S.dom t.hom = S.delayOb A ∧ S.cod t.hom = B :=
  IntHom.negative t A B dom_t cod_t

/-- The inclusion sends the feedback to a composition: the feedback of `f` is
`f` with its memory bent into a negative output, then the cup of the memory,
which beside the unit is an identity. A broken composition would not delay
the negative object it feeds back, and `f` would not bend. -/
theorem int_feedback_is_composition (X Y M : S.Ob) (f : S.Hom)
    (dom_f : S.dom f = S.tensor X (S.delayOb M)) (cod_f : S.cod f = S.tensor Y M) :
    IntHom.pos (S.feedback X Y M f)
      = (IntHom.bend X (S.tensor Y M) M f dom_f cod_f).comp (IntHom.cup Y M)
    ∧ (IntHom.cup S.unit M).hom = S.id M :=
  ⟨IntHom.pos_feedback X Y M f dom_f cod_f, IntHom.hom_cup_unit M⟩

/-! ## Compact semicategories, abstractly: definitions -/

variable (D : AbstractCompact S)

/-- In a compact semicategory over `S` the object `ob A B` is read `A ⊗ B*`,
and the two bends are bijections: a morphism from `ob (A ⊗ ∂M) B` to
`ob A' I` bends into one from `ob A B` to `ob A' M`, and every morphism
between the latter is the bend of one; a morphism from `ob A I` to
`ob (M ⊗ A') B'` bends into one from `ob A M` to `ob A' B'`, and likewise. -/
theorem compact_bends_def (A M B A' B' : S.Ob) (t : D.Hom) :
    (D.dom t = D.ob (S.tensor A (S.delayOb M)) B → D.cod t = D.ob A' S.unit →
      D.dom (D.bendCod A M t) = D.ob A B ∧ D.cod (D.bendCod A M t) = D.ob A' M)
    ∧ (D.dom t = D.ob A B → D.cod t = D.ob A' M → ∃ s,
      D.dom s = D.ob (S.tensor A (S.delayOb M)) B ∧ D.cod s = D.ob A' S.unit
      ∧ D.bendCod A M s = t)
    ∧ (D.dom t = D.ob A S.unit → D.cod t = D.ob (S.tensor M A') B' →
      D.dom (D.bendDom M A' t) = D.ob A M ∧ D.cod (D.bendDom M A' t) = D.ob A' B')
    ∧ (D.dom t = D.ob A M → D.cod t = D.ob A' B' → ∃ s,
      D.dom s = D.ob A S.unit ∧ D.cod s = D.ob (S.tensor M A') B'
      ∧ D.bendDom M A' s = t) :=
  ⟨fun dom_t cod_t => ⟨D.dom_bendCod A M B A' t dom_t cod_t,
      D.cod_bendCod A M B A' t dom_t cod_t⟩,
    D.bendCod_surjective A M B A' t,
    fun dom_t cod_t => ⟨D.dom_bendDom M A' A B' t dom_t cod_t,
      D.cod_bendDom M A' A B' t dom_t cod_t⟩,
    D.bendDom_surjective M A' A B' t⟩

/-- The axiom that ties the composition to the feedback: a morphism
`a : X ⊗ ∂M ⟶ Y` with `M` bent into its codomain, then `b : Y ⟶ M ⊗ Z` with
`M` bent into its domain, is the feedback of `a` then `b` over `M`. -/
theorem compact_loop_def (X Y Z M : S.Ob) (a b : S.Hom)
    (dom_a : S.dom a = S.tensor X (S.delayOb M)) (cod_a : S.cod a = Y)
    (dom_b : S.dom b = Y) (cod_b : S.cod b = S.tensor M Z) :
    D.comp (D.bendCod X M (D.pos a)) (D.bendDom M Z (D.pos b))
      = D.pos (S.feedback X Z M (S.comp (S.comp a b) (S.swap M Z))) :=
  D.loop X Y Z M a b dom_a cod_a dom_b cod_b

/-- The cup and the cap are the bends of two identities, and a morphism
`a : A ⊗ ∂B' ⟶ B ⊗ A'` bends twice into one from `ob A B` to `ob A' B'`. -/
theorem compact_cup_cap_def (M A B A' B' : S.Ob) (a : S.Hom) :
    D.cup M = D.bendDom M S.unit (D.pos (S.id M))
    ∧ D.cap M = D.bendCod S.unit M (D.pos (S.id (S.delayOb M)))
    ∧ D.bend A B A' B' a = D.bendDom B A' (D.bendCod A B' (D.pos a)) :=
  ⟨rfl, rfl, rfl⟩

/-- The compact semicategory of the Int: the pair `(A, B)` is the object
`A ⊗ B*`, and both bends keep the morphism of the feedback category. An
object whiskers a morphism past its negative domain on the left, and past its
delayed negative codomain on the right. -/
theorem int_compact_def (A B M U : S.Ob) (f : IntHom S) :
    (IntHom.abstractCompact S).ob A B = (A, B)
    ∧ (IntHom.abstractCompact S).comp = IntHom.comp
    ∧ (IntHom.abstractCompact S).pos = IntHom.pos
    ∧ (IntHom.abstractCompact S).bendCod = IntHom.bendCod
    ∧ (IntHom.abstractCompact S).bendDom = IntHom.bendDom
    ∧ (IntHom.bendCod A M f).hom = f.hom ∧ (IntHom.bendDom M A f).hom = f.hom
    ∧ (IntHom.whiskerLeft U f).hom
      = S.comp (S.whiskerLeft U f.hom) (S.whiskerRight (S.swap U f.dom.2) f.cod.1)
    ∧ (IntHom.whiskerRight f U).hom
      = S.comp (S.whiskerLeft f.dom.1 (S.swap U (S.delayOb f.cod.2)))
        (S.whiskerRight f.hom U) :=
  ⟨rfl, rfl, rfl, rfl, rfl, IntHom.hom_bendCod A M f, IntHom.hom_bendDom M A f, rfl, rfl⟩

/-! ## Compact semicategories, abstractly: theorems -/

/-- The cup of `M` goes from `M ⊗ M*` to the unit and the cap from the unit
to `∂M ⊗ M*`: they do not compose into a snake. -/
theorem compact_cup_cap (M : S.Ob) :
    D.dom (D.cup M) = D.ob M M ∧ D.cod (D.cup M) = D.ob S.unit S.unit
    ∧ D.dom (D.cap M) = D.ob S.unit S.unit ∧ D.cod (D.cap M) = D.ob (S.delayOb M) M :=
  ⟨D.dom_cup M, D.cod_cup M, D.dom_cap M, D.cod_cap M⟩

/-- No identity is asked, and the identities of the feedback category are
units for every morphism from or to a positive object. -/
theorem compact_units (t : D.Hom) (X A M : S.Ob) :
    (D.dom t = D.ob X S.unit → D.cod t = D.ob A M → D.comp (D.pos (S.id X)) t = t)
    ∧ (D.dom t = D.ob A M → D.cod t = D.ob X S.unit → D.comp t (D.pos (S.id X)) = t) :=
  ⟨D.pos_id_comp t X A M, D.comp_pos_id t A M X⟩

/-- Not asked but proved: the positive morphisms compose as in the feedback
category, and are whiskered as in it. -/
theorem compact_positive (a b : S.Hom) (U : S.Ob) :
    (S.cod a = S.dom b → D.pos (S.comp a b) = D.comp (D.pos a) (D.pos b))
    ∧ D.whiskerLeft U (D.pos a) = D.pos (S.whiskerLeft U a)
    ∧ D.whiskerRight (D.pos a) U = D.pos (S.whiskerRight a U) :=
  ⟨D.pos_comp a b, D.whiskerLeft_pos U a, D.pos_whiskerRight a U⟩

/-- Composition is feedback: two morphisms of the feedback category, each
bent twice, compose into their feedback over the object in the middle, bent
twice. A broken definition would leave a bend unnatural, or the loop out. -/
theorem compact_composition_is_feedback (A B A' B' A'' B'' : S.Ob) (a b : S.Hom)
    (dom_a : S.dom a = S.tensor A (S.delayOb B')) (cod_a : S.cod a = S.tensor B A')
    (dom_b : S.dom b = S.tensor A' (S.delayOb B'')) (cod_b : S.cod b = S.tensor B' A'') :
    D.comp (D.bend A B A' B' a) (D.bend A' B' A'' B'' b)
      = D.bend A B A'' B'' (S.feedbackMid A (S.delayOb B'') B A'' B'
        (S.comp (S.whiskerRight a (S.delayOb B'')) (S.whiskerLeft B b))) :=
  D.bend_comp A B A' B' A'' B'' a b dom_a cod_a dom_b cod_b

/-- The pairs, as a theorem: a compact semicategory over `S` contains the Int
of `S`. The map from the Int is a semifunctor from the pair `(A, B)` to the
object `ob A B`, faithful and full, so that the morphisms from `ob A B` to
`ob A' B'` are those of `S` from `A ⊗ ∂B'` to `B ⊗ A'`, composed by
feedback. -/
theorem compact_contains_int (s t : IntHom S) (u : D.Hom) (A B A' B' : S.Ob) :
    D.dom (D.ofInt t) = D.ob t.dom.1 t.dom.2 ∧ D.cod (D.ofInt t) = D.ob t.cod.1 t.cod.2
    ∧ (s.cod = t.dom → D.ofInt (s.comp t) = D.comp (D.ofInt s) (D.ofInt t))
    ∧ (s.dom = t.dom → s.cod = t.cod → D.ofInt s = D.ofInt t → s = t)
    ∧ (D.dom u = D.ob A B → D.cod u = D.ob A' B' →
      ∃ r : IntHom S, r.dom = (A, B) ∧ r.cod = (A', B') ∧ D.ofInt r = u) :=
  ⟨D.dom_ofInt t, D.cod_ofInt t, D.ofInt_comp s t, D.ofInt_faithful s t,
    D.ofInt_full u A B A' B'⟩

/-- When every object is some `ob A B`, every morphism is one of the Int. -/
theorem compact_generated (generated : ∀ X : D.Ob, ∃ A B, X = D.ob A B) (u : D.Hom) :
    ∃ t : IntHom S, D.ofInt t = u :=
  D.ofInt_surjective generated u

/-- The map from the Int preserves the positive morphisms, both bends where
they are typed, and both whiskerings. -/
theorem compact_int_structure (a : S.Hom) (A M B A' B' U : S.Ob) (f : IntHom S) :
    D.ofInt (IntHom.pos a) = D.pos a
    ∧ (f.dom = (S.tensor A (S.delayOb M), B) → f.cod = (A', S.unit) →
      D.ofInt (IntHom.bendCod A M f) = D.bendCod A M (D.ofInt f))
    ∧ (f.dom = (A, S.unit) → f.cod = (S.tensor M A', B') →
      D.ofInt (IntHom.bendDom M A' f) = D.bendDom M A' (D.ofInt f))
    ∧ D.ofInt (IntHom.whiskerLeft U f) = D.whiskerLeft U (D.ofInt f)
    ∧ D.ofInt (IntHom.whiskerRight f U) = D.whiskerRight (D.ofInt f) U :=
  ⟨D.ofInt_pos a, D.ofInt_bendCod A M B A' f, D.ofInt_bendDom M A' A B' f,
    D.ofInt_whiskerLeft U f, D.ofInt_whiskerRight f U⟩

/-- The Int is the initial compact semicategory over `S`: a map from it that
preserves the positive morphisms and the two bends is the one above. -/
theorem int_initial (G : IntHom S → D.Hom) (pos : ∀ a, G (IntHom.pos a) = D.pos a)
    (bendCod : ∀ A M B A' f, f.dom = (S.tensor A (S.delayOb M), B) → f.cod = (A', S.unit) →
      G (IntHom.bendCod A M f) = D.bendCod A M (G f))
    (bendDom : ∀ M A' A B' f, f.dom = (A, S.unit) → f.cod = (S.tensor M A', B') →
      G (IntHom.bendDom M A' f) = D.bendDom M A' (G f))
    (t : IntHom S) : G t = D.ofInt t :=
  D.ofInt_unique G pos bendCod bendDom t

/-- The Int is the free compact semicategory on a symmetric feedback
category: a symmetric feedback functor `F` from `T` to `S` lifts to a
semifunctor from the Int of `T` to a compact semicategory over `S`, which is
`F` on the positive morphisms and preserves the bends, and it is the only map
that does. With `int_inclusion_fully_faithful`, a feedback category is a full
subcategory of the free compact semicategory it generates. -/
theorem int_free {T : SymmetricFeedback} (F : SymmetricFeedback.Functor T S)
    (s t : IntHom T) (a : T.Hom) (G : IntHom T → D.Hom) :
    (s.cod = t.dom → D.lift F (s.comp t) = D.comp (D.lift F s) (D.lift F t))
    ∧ D.lift F (IntHom.pos a) = D.pos (F.map a)
    ∧ (∀ A M B A' f, f.dom = (T.tensor A (T.delayOb M), B) → f.cod = (A', T.unit) →
      D.lift F (IntHom.bendCod A M f) = D.bendCod (F.ob A) (F.ob M) (D.lift F f))
    ∧ (∀ M A' A B' f, f.dom = (A, T.unit) → f.cod = (T.tensor M A', B') →
      D.lift F (IntHom.bendDom M A' f) = D.bendDom (F.ob M) (F.ob A') (D.lift F f))
    ∧ ((∀ a, G (IntHom.pos a) = D.pos (F.map a)) →
      (∀ A M B A' f, f.dom = (T.tensor A (T.delayOb M), B) → f.cod = (A', T.unit) →
        G (IntHom.bendCod A M f) = D.bendCod (F.ob A) (F.ob M) (G f)) →
      (∀ M A' A B' f, f.dom = (A, T.unit) → f.cod = (T.tensor M A', B') →
        G (IntHom.bendDom M A' f) = D.bendDom (F.ob M) (F.ob A') (G f)) →
      G t = D.lift F t) :=
  ⟨D.lift_comp F s t, D.lift_pos F a, D.lift_bendCod F, D.lift_bendDom F,
    fun pos bendCod bendDom => D.lift_unique F G pos bendCod bendDom t⟩

end Int

end DisCoLean.Statements.Feedback
