import DisCoLean.Double

/-!
# What is proved of staircase categories

`discopy.abc.StaircaseCategory` states nine laws on cells whose boundaries are
two staircases, paths of arrows and proarrows with the same ends. Its free
instances are the partial double diagrams of `discopy.double.monoidal`. This
file restates, in core Lean and with no Mathlib:

- the laws present the strict 2-categories on the staircases, and two of them
  are not independent: `fit_identity` follows from the others, `fit_whisker`
  does not;
- diagrams up to interchange are the free staircase category on a signature,
  `F_sig ⊣ U_sig`, every cell is built from boxes by fits, and a model of
  printing that fits one box at a time evaluates back to the same cell;
- the squares of a staircase category are a strict double category `U_dbl`,
  and it has a left adjoint `F_dbl`, `F_dbl ⊣ U_dbl`;
- on a signature of squares `Q`, the free double category `Free_dbl Q` has
  the double functors out of it given by the squares of `Q`,
  `Free_dbl ⊣ U_sq` as a bijection of hom-sets;
- on a signature of squares, the free staircase category on the free double
  category is the free staircase category, `F_dbl (Free_dbl Q) ≅ F_sig Q`;
- `T = U_dbl F_dbl` is a monad on double categories, `T D` is the free
  `T`-algebra on `D`, and the squares `U_dbl F_sig Q` of the free staircase
  category on a signature of squares are the free `T`-algebra on `Q`.

Each of `F_sig ⊣ U_sig` and `F_dbl ⊣ U_dbl` is stated three ways: the unit
`S → U (F S)` is universal, `F` is a functor, and `transpose`, with inverse
`lift`, is a bijection `(F S ⟶ C) ≃ (S ⟶ U C)` natural in `S` and in `C`.
`Free_dbl ⊣ U_sq` is stated as the bijection alone, which is what
`F_dbl (Free_dbl Q) ≅ F_sig Q` uses. Nothing here says that the unit
`D → U_dbl (F_dbl D)` is an isomorphism, which is not proved. No theorem is
about the Python, which the property matrix tests.
-/

namespace DisCoLean.Statements.Double

open _root_.DisCoLean.Double

universe u v w

/-- The laws of a staircase category are equivalent to a strict 2-category on
the same staircases, with the same cells. -/
theorem staircase_iff_twoCategory {O : Type u} {P : Cat.{u, v} O} (G : Cells.{u, v, w} P) :
    (∀ s : Staircase G, s.toTwo.ofTwo = s) ∧ (∀ t : TwoCategory G, t.ofTwo.toTwo = t) :=
  ⟨Staircase.ofTwo_toTwo, TwoCategory.toTwo_ofTwo⟩

/-- The law `fit_identity` follows from `fit_whisker` and `fit_unitality`. -/
theorem fit_identity {O : Type u} {P : Cat.{u, v} O} {G : Cells.{u, v, w} P} (s : Staircase G)
    {A B C : O} (x : P.Hom A B) (y : P.Hom B C) h1 h2 :
    s.right (s.id x) (s.id y) x (P.id B) y h1 h2 = s.id (x ≫ y) :=
  s.fit_identity x y h1 h2

/-- Without `fit_whisker`, the other laws have a model with one object and
one wire, whose fits do not whisker. -/
theorem fit_whisker_needed : ∃ s : PreStaircase Counterexample.cells, ¬ s.WhiskerLaw :=
  ⟨Counterexample.pre, Counterexample.pre_not_whisker⟩

/-- `F_sig ⊣ U_sig`, by its unit: every morphism of signatures `S → U_sig C`
is `U_sig ψ` after the unit for exactly one `ψ : F_sig S → C`. -/
theorem free_sig_universal (S : Signature.{u}) (C : StaircaseCat.{u})
    (φ : Signature.Hom S C.sig) :
    (Free.unit S).comp (Free.lift φ).sig = φ
      ∧ ∀ ψ : StaircaseCat.Hom (Free.free S) C, (Free.unit S).comp ψ.sig = φ → ψ = Free.lift φ :=
  Free.universal φ

/-- `F_sig` is a functor, and its unit is natural. -/
theorem free_sig_functor {S T R : Signature.{u}} (f : Signature.Hom S T)
    (g : Signature.Hom T R) :
    Free.fmap (Signature.Hom.id S) = StaircaseCat.Hom.id (Free.free S)
      ∧ Free.fmap (f.comp g) = (Free.fmap f).comp (Free.fmap g)
      ∧ (Free.unit S).comp (Free.fmap f).sig = f.comp (Free.unit T) :=
  ⟨Free.fmap_id S, Free.fmap_comp f g, Free.unit_natural f⟩

/-- `F_sig ⊣ U_sig`, by its hom-sets: `transpose` is a bijection from the
morphisms `F_sig S → C` to the morphisms of signatures `S → U_sig C`, with
inverse `lift`, natural in the signature and in the staircase category. -/
theorem free_sig_adjunction {S T : Signature.{u}} {C D : StaircaseCat.{u}} :
    (∀ φ : Signature.Hom S C.sig, Free.transpose (Free.lift φ) = φ)
      ∧ (∀ ψ : StaircaseCat.Hom (Free.free S) C, Free.lift (Free.transpose ψ) = ψ)
      ∧ (∀ (ψ : StaircaseCat.Hom (Free.free S) C) (χ : StaircaseCat.Hom C D),
          Free.transpose (ψ.comp χ) = (Free.transpose ψ).comp χ.sig)
      ∧ (∀ (f : Signature.Hom S T) (ψ : StaircaseCat.Hom (Free.free T) C),
          Free.transpose ((Free.fmap f).comp ψ) = f.comp (Free.transpose ψ)) :=
  ⟨Free.transpose_lift, Free.lift_transpose, Free.transpose_comp, Free.transpose_fmap⟩

/-- Every cell of the free staircase category is built from boxes and
identities by `then` with an offset: a term fits one layer at a time with
`inside` alone, the other three fits being whiskered `inside`s. -/
theorem decompose (S : Signature.{u}) {A B : S.Ob} (c : (Free.cells S).Cell A B) :
    ∃ t : Free.Term S A B, t.eval = c :=
  Free.decompose c

/-- Printing a diagram and evaluating it gives back its class: `eval(str(f))
== f` up to interchange.

This is about a model of printing, `Diagram.print`: the identity on the
source, then one fit for each layer, with one box per layer built into the
type of layers. It is not the Python's `decompose`, which cuts a diagram
recursively and prints `>>` and `@` without an offset, e.g. `f @ g >> h @ k`;
how it chooses its cuts is not proved here, and neither is the parsing of
the string. -/
theorem eval_print (S : Signature.{u}) {A B : S.Ob} (d : Free.Diagram S A B) :
    d.print.eval = Free.mk d :=
  Free.eval_print d

/-- The squares of a staircase category satisfy the interchange law of a
double category: a 2×2 grid read by rows or by columns. The other laws are
the fields of `StaircaseCat.dbl : DoubleCat`. -/
theorem interchanging (C : StaircaseCat.{u}) {A B C' D E F G K I : C.Ob}
    (f : C.Square A B D E) (g : C.Square B C' E F) (h : C.Square D E G K)
    (k : C.Square E F K I) h1 h2 h3 h4 h5 h6 :
    (f.tensor g h1).comp (h.tensor k h2) h3 = (f.comp h h4).tensor (g.comp k h5) h6 :=
  StaircaseCat.Square.interchanging f g h k h1 h2 h3 h4 h5 h6

/-- `F_dbl ⊣ U_dbl`, by its unit: every double functor `D → U_dbl C` is
`U_dbl ψ` after the unit for exactly one `ψ : F_dbl D → C`. -/
theorem free_dbl_universal (D : DoubleCat.{u}) (C : StaircaseCat.{u})
    (φ : DoubleCat.Hom D C.dbl) :
    (FreeDbl.unit D).comp (FreeDbl.lift φ).dbl = φ
      ∧ ∀ ψ : StaircaseCat.Hom (FreeDbl.free D) C,
          (FreeDbl.unit D).comp ψ.dbl = φ → ψ = FreeDbl.lift φ :=
  FreeDbl.universal φ

/-- `F_dbl` is a functor, and its unit is natural. -/
theorem free_dbl_functor {D E K : DoubleCat.{u}} (F : DoubleCat.Hom D E)
    (G : DoubleCat.Hom E K) :
    FreeDbl.fmap (DoubleCat.Hom.id D) = StaircaseCat.Hom.id (FreeDbl.free D)
      ∧ FreeDbl.fmap (F.comp G) = (FreeDbl.fmap F).comp (FreeDbl.fmap G)
      ∧ (FreeDbl.unit D).comp (FreeDbl.fmap F).dbl = F.comp (FreeDbl.unit E) :=
  ⟨FreeDbl.fmap_id D, FreeDbl.fmap_comp F G, FreeDbl.unit_natural F⟩

/-- `F_dbl ⊣ U_dbl`, by its hom-sets: `transpose` is a bijection from the
morphisms `F_dbl D → C` to the double functors `D → U_dbl C`, with inverse
`lift`, natural in the double category and in the staircase category. -/
theorem free_dbl_adjunction {D E : DoubleCat.{u}} {C C' : StaircaseCat.{u}} :
    (∀ φ : DoubleCat.Hom D C.dbl, FreeDbl.transpose (FreeDbl.lift φ) = φ)
      ∧ (∀ ψ : StaircaseCat.Hom (FreeDbl.free D) C, FreeDbl.lift (FreeDbl.transpose ψ) = ψ)
      ∧ (∀ (ψ : StaircaseCat.Hom (FreeDbl.free D) C) (χ : StaircaseCat.Hom C C'),
          FreeDbl.transpose (ψ.comp χ) = (FreeDbl.transpose ψ).comp χ.dbl)
      ∧ (∀ (F : DoubleCat.Hom D E) (ψ : StaircaseCat.Hom (FreeDbl.free E) C),
          FreeDbl.transpose ((FreeDbl.fmap F).comp ψ) = F.comp (FreeDbl.transpose ψ)) :=
  ⟨FreeDbl.transpose_lift, FreeDbl.lift_transpose, FreeDbl.transpose_comp,
    FreeDbl.transpose_fmap⟩

/-- `Free_dbl ⊣ U_sq` as a bijection of hom-sets: the double functors from
the free double category on a signature of squares `Q` to `E` are the
morphisms from `Q` to the squares of `E`. -/
theorem free_sq_bijection (Q : SqSig.{u}) (E : DoubleCat.{u}) :
    (∀ m : SqSig.Map Q E, FreeSq.transpose (FreeSq.lift m) = m)
      ∧ (∀ F : DoubleCat.Hom (FreeSq.free Q) E, FreeSq.lift (FreeSq.transpose F) = F) :=
  ⟨FreeSq.transpose_lift, FreeSq.lift_transpose⟩

/-- Statement 5: for a signature of squares `Q`, the free staircase category
on the free double category on `Q` is isomorphic to the free staircase
category on `Q` read as a staircase signature, `F_dbl (Free_dbl Q) ≅ F_sig Q`:
`α` and `β` send each generator to the other's and are inverse. -/
theorem free_dbl_free_sq_iso (Q : SqSig.{u}) :
    (FreeIso.α Q).comp (FreeIso.β Q) = StaircaseCat.Hom.id (FreeIso.FS Q)
      ∧ (FreeIso.β Q).comp (FreeIso.α Q) = StaircaseCat.Hom.id (FreeIso.FD Q) :=
  FreeIso.iso Q

/-- `T = U_dbl F_dbl` is a monad: `μ` is natural, unital on both sides and
associative. -/
theorem monad {D E : DoubleCat.{u}} (F : DoubleCat.Hom D E) :
    (Monad.map (Monad.map F)).comp (Monad.μ E) = (Monad.μ D).comp (Monad.map F)
      ∧ (FreeDbl.unit (Monad.T D)).comp (Monad.μ D) = DoubleCat.Hom.id (Monad.T D)
      ∧ (Monad.map (FreeDbl.unit D)).comp (Monad.μ D) = DoubleCat.Hom.id (Monad.T D)
      ∧ (Monad.map (Monad.μ D)).comp (Monad.μ D) = (Monad.μ (Monad.T D)).comp (Monad.μ D) :=
  ⟨Monad.μ_natural F, Monad.μ_η D, Monad.μ_map_η D, Monad.μ_assoc D⟩

/-- `T D` is the free `T`-algebra on a double category `D`: a double functor
from `D` into an algebra is the restriction of exactly one morphism of
algebras. -/
theorem free_algebra {D : DoubleCat.{u}} (A : Alg.{u}) (φ : DoubleCat.Hom D A.carrier) :
    (FreeDbl.unit D).comp (Alg.lift A φ).map = φ
      ∧ ∀ h : Alg.Hom (Alg.free D) A, (FreeDbl.unit D).comp h.map = φ → h.map = (Alg.lift A φ).map :=
  Alg.free_universal A φ

/-- The squares `U_dbl F_sig Q` of the free staircase category on a signature
of squares `Q`, with the composites they get from `F_dbl (Free_dbl Q) ≅ F_sig Q`,
are the free `T`-algebra on `Q`: a map of signatures of squares from `Q` into
an algebra is the restriction of exactly one morphism of algebras. -/
theorem free_sq_algebra (Q : SqSig.{u}) (A : Alg.{u}) (m : SqSig.Map Q A.carrier) :
    ∃ h : Alg.Hom (Alg.freeSq Q) A, FreeSq.transpose ((Alg.gen Q).comp h.map) = m
      ∧ ∀ h' : Alg.Hom (Alg.freeSq Q) A,
          FreeSq.transpose ((Alg.gen Q).comp h'.map) = m → h'.map = h.map :=
  Alg.freeSq_universal Q A m

end DisCoLean.Statements.Double
