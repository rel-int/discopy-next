import Mathlib.CategoryTheory.Adjunction.Quadruple
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Extensive
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.GaloisConnection.Basic

/-! # Axiomatic cohesion

The definitions of F. William Lawvere, *Axiomatic cohesion* (2007,
[TAC 19(3)](http://www.tac.mta.ca/tac/volumes/19/3/19-03.pdf)), with the numbers of the paper, in
the form M. Menni, *Continuous cohesion over sets* (2014,
[TAC 29(20)](http://www.tac.mta.ca/tac/volumes/29/20/29-20.pdf)),
section 2, splits Definition 2 into: pre-cohesion (clauses (a) and (c)) and Continuity (clause (b)).

A category of cohesion `E` over `S` is an adjoint string `p_! ⊣ p^* ⊣ p_* ⊣ p^!`, here
`pieces ⊣ disc ⊣ points ⊣ codisc`, Mathlib's `Adjunction.Quadruple`. Composing it gives the adjoint
modalities shape `ʃ = p^* p_!`, flat `♭ = p^* p_*` and sharp `♯ = p^! p_*`, with `ʃ ⊣ ♭ ⊣ ♯` and a
counit `♭ ⟶ 𝟭`. On the poset of a Boolean algebra any such triple is the identity in the middle
(`Modality.flat_eq_of_booleanAlgebra`), which is `flat_eq` of the nLab dictionary of Hegel's
*Logic* (rel-int/wiki#293) as a corollary (`flat_eq`).

The paper takes `E` and `S` cartesian closed and extensive throughout. The definitions below ask
only for the structure each one uses: a Boolean algebra is cartesian closed but, as a category, not
extensive, so the modalities are stated for any category.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe v v' v'' u u' u''

namespace DisCoLean.Cohesion

/-! ## Adjoint modalities -/

section Modality

variable {C : Type u} [Category.{v} C]

/-- An adjoint triple `shape ⊣ flat ⊣ sharp` of endofunctors with a counit `flat ⟶ 𝟭`: the shape
of the modalities of cohesion, and of the infinitesimal ones with a unit instead (`CoModality`).
Nothing here asks for idempotence: the Boolean theorem below does not need it. -/
structure Modality (C : Type u) [Category.{v} C] where
  /-- `ʃ`, the left adjoint. -/
  shape : C ⥤ C
  /-- `♭`, the middle modality. -/
  flat : C ⥤ C
  /-- `♯`, the right adjoint. -/
  sharp : C ⥤ C
  /-- `ʃ ⊣ ♭ ⊣ ♯`. -/
  triple : Adjunction.Triple shape flat sharp
  /-- The counit `♭ X ⟶ X`. -/
  counit : flat ⟶ 𝟭 C

/-- An adjoint triple `l ⊣ g ⊣ r` of endofunctors with a unit `𝟭 ⟶ g`: reduction `ℜ`,
infinitesimal shape `ʃ_inf` and infinitesimal flat `♭_inf`. -/
structure CoModality (C : Type u) [Category.{v} C] where
  /-- The left adjoint. -/
  left : C ⥤ C
  /-- The middle modality. -/
  middle : C ⥤ C
  /-- The right adjoint. -/
  right : C ⥤ C
  /-- `left ⊣ middle ⊣ right`. -/
  triple : Adjunction.Triple left middle right
  /-- The unit `X ⟶ middle X`. -/
  unit : 𝟭 C ⟶ middle

variable {B : Type u} [BooleanAlgebra B]

/-- In a Boolean algebra the middle of an adjoint triple with a counit is the identity: it
preserves joins (left adjoint) and the top (right adjoint), so `♭ p ⊔ ♭ pᶜ = ⊤`, and below the
identity that forces `♭ p = p`. -/
theorem Modality.flat_eq_of_booleanAlgebra (m : Modality B) (p : B) : m.flat.obj p = p := by
  have lg := m.triple.adj₁.gc
  have gr := m.triple.adj₂.gc
  have counit : ∀ q, m.flat.obj q ≤ q := fun q => (m.counit.app q).le
  refine le_antisymm (counit p) ?_
  have h : m.flat.obj p ⊔ m.flat.obj pᶜ = ⊤ := by
    rw [← gr.l_sup, sup_compl_eq_top, lg.u_top]
  calc p = p ⊓ (m.flat.obj p ⊔ m.flat.obj pᶜ) := by rw [h, inf_top_eq]
    _ ≤ m.flat.obj p := by
      rw [inf_sup_left]
      exact sup_le inf_le_right ((inf_le_inf_left p (counit _)).trans (by simp))

/-- Dually, the middle of an adjoint triple with a unit is the identity on a Boolean algebra. -/
theorem CoModality.middle_eq_of_booleanAlgebra (m : CoModality B) (p : B) :
    m.middle.obj p = p := by
  have lg := m.triple.adj₁.gc
  have gr := m.triple.adj₂.gc
  have unit : ∀ q, q ≤ m.middle.obj q := fun q => (m.unit.app q).le
  refine le_antisymm ?_ (unit p)
  have h : m.middle.obj p ⊓ m.middle.obj pᶜ = ⊥ := by
    rw [← lg.u_inf, inf_compl_eq_bot, gr.l_bot]
  calc m.middle.obj p = m.middle.obj p ⊓ (p ⊔ pᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
    _ ≤ p := by
      rw [inf_sup_left]
      exact sup_le inf_le_right ((inf_le_inf_left _ (unit _)).trans (by simp [h]))

variable {l g r : B → B}

/-- `flat_eq` of rel-int/wiki#293, rows 22 to 28 and 31 of the nLab dictionary of Hegel's *Logic*,
as a corollary: Galois connections are adjunctions of the poset, so `l ⊣ g ⊣ r` with `g p ≤ p` is
a `Modality`. -/
theorem flat_eq (lg : GaloisConnection l g) (gr : GaloisConnection g r)
    (counit : ∀ p, g p ≤ p) (p : B) : g p = p :=
  Modality.flat_eq_of_booleanAlgebra
    { shape := lg.monotone_l.functor, flat := lg.monotone_u.functor, sharp := gr.monotone_u.functor
      triple := ⟨lg.adjunction, gr.adjunction⟩
      counit := { app := fun q => homOfLE (counit q) } } p

/-- `infinitesimal_eq` of rel-int/wiki#293, rows 32 to 38, as a corollary of the same kind. -/
theorem infinitesimal_eq (lg : GaloisConnection l g) (gr : GaloisConnection g r)
    (unit : ∀ p, p ≤ g p) (p : B) : g p = p :=
  CoModality.middle_eq_of_booleanAlgebra
    { left := lg.monotone_l.functor, middle := lg.monotone_u.functor, right := gr.monotone_u.functor
      triple := ⟨lg.adjunction, gr.adjunction⟩
      unit := { app := fun q => homOfLE (unit q) } } p

end Modality

/-! ## Categories of cohesion -/

/-- The adjoint string of Definition 2, `p_! ⊣ p^* ⊣ p_* ⊣ p^!`, with `p^*` full and faithful.
The paper asks for `p^!` full and faithful; in an adjoint triple `p^* ⊣ p_* ⊣ p^!` that is the
same (Mathlib's `Adjunction.Triple.fullyFaithfulEquiv`). -/
structure AdjointString (E : Type u) (S : Type u') [Category.{v} E] [Category.{v'} S] where
  /-- `p_!`, the pieces of a space. -/
  pieces : E ⥤ S
  /-- `p^*`, the discrete space on a set. -/
  disc : S ⥤ E
  /-- `p_*`, the points of a space. -/
  points : E ⥤ S
  /-- `p^!`, the codiscrete space on a set. -/
  codisc : S ⥤ E
  /-- The three adjunctions. -/
  string : Adjunction.Quadruple pieces disc points codisc
  /-- `p^*` is full. -/
  [disc_full : disc.Full]
  /-- `p^*` is faithful. -/
  [disc_faithful : disc.Faithful]

attribute [instance] AdjointString.disc_full AdjointString.disc_faithful

namespace AdjointString

variable {E : Type u} {S : Type u'} [Category.{v} E] [Category.{v'} S] (p : AdjointString E S)

/-- The canonical map `p_* ⟶ p_!` that sends a point to the piece it lies in, written `θ` by Menni:
Mathlib's `rightToLeft` of the triple `p_! ⊣ p^* ⊣ p_*`. -/
noncomputable def θ : p.points ⟶ p.pieces := p.string.leftTriple.rightToLeft

/-- Clause (c), the Nullstellensatz: every piece has a point. -/
def Nullstellensatz : Prop := ∀ X, Epi (p.θ.app X)

/-- Definition 2.1 of Menni, clauses (a) and (c) of Definition 2: `p_!` preserves finite products
and the Nullstellensatz holds. -/
structure IsPreCohesive : Prop where
  preservesFiniteProducts : PreservesFiniteProducts p.pieces
  nullstellensatz : p.Nullstellensatz

/-- An object is connected when it has one piece. -/
def Connected (X : E) : Prop := Nonempty (IsTerminal (p.pieces.obj X))

/-- Definition 2.3 of Menni: a quality type, where every piece has exactly one point. -/
def IsQualityType : Prop := ∀ X, IsIso (p.θ.app X)

/-- The modalities `ʃ ⊣ ♭ ⊣ ♯` of the string. -/
@[simps]
def modality : Modality E where
  shape := p.pieces ⋙ p.disc
  flat := p.points ⋙ p.disc
  sharp := p.points ⋙ p.codisc
  triple := ⟨p.string.adj₁.comp p.string.adj₂, p.string.adj₃.comp p.string.adj₂⟩
  counit := p.string.adj₂.counit

/-- Cohesion on a Boolean algebra has no content: its flat modality is the identity. -/
theorem flat_eq_of_booleanAlgebra {B : Type u} [BooleanAlgebra B] {S : Type u'} [Category.{v'} S]
    (p : AdjointString B S) (b : B) : p.disc.obj (p.points.obj b) = b :=
  p.modality.flat_eq_of_booleanAlgebra b

section Closed

variable [CartesianMonoidalCategory E] [CartesianMonoidalCategory S] [MonoidalClosed E]
  [MonoidalClosed S]

/-- The canonical map `p_!(X ^ p^* W) ⟶ (p_! X) ^ W` of clause (b): the transpose of
`W × p_!(X ^ p^* W) ≅ p_!(p^* W × X ^ p^* W) ⟶ p_! X`, which uses that `p_!` preserves finite
products and `p_! p^* ≅ 𝟭`. -/
noncomputable def continuityMap [PreservesFiniteProducts p.pieces] (X : E) (W : S) :
    p.pieces.obj ((ihom (p.disc.obj W)).obj X) ⟶ (ihom W).obj (p.pieces.obj X) :=
  MonoidalClosed.curry (inv (p.string.adj₁.counit.app W) ▷ _ ≫
    inv (prodComparison p.pieces (p.disc.obj W) ((ihom (p.disc.obj W)).obj X)) ≫
      p.pieces.map ((ihom.ev (p.disc.obj W)).app X))

/-- Clause (b), Continuity (Definition 2.5 of Menni): `p_!` preserves `S`-parametrised powers. -/
def Continuity : Prop :=
  ∃ _ : PreservesFiniteProducts p.pieces, ∀ (X : E) (W : S), IsIso (p.continuityMap X W)

/-- Definition 2, a category of cohesion (Definition 2.6 of Menni): pre-cohesive, with the
continuity maps of its finite-product-preserving `p_!` invertible. -/
structure IsCohesive : Prop extends p.IsPreCohesive where
  continuity : letI := preservesFiniteProducts
    ∀ (X : E) (W : S), IsIso (p.continuityMap X W)

end Closed

section ClosedSpace

variable [CartesianMonoidalCategory E] [MonoidalClosed E]

/-- An object `Y` is contractible when `Y ^ A` is connected for every `A`. -/
def Contractible (Y : E) : Prop := ∀ A : E, p.Connected ((ihom A).obj Y)

/-- Definition 5, clause (d), Sufficient Cohesion: every object embeds in a contractible one. -/
def SufficientlyCohesive : Prop := ∀ X : E, ∃ (Y : E) (m : X ⟶ Y), Mono m ∧ p.Contractible Y

end ClosedSpace

end AdjointString

/-! ## Quality types -/

/-- Definition 1: a full and faithful `q^* : S ⥤ F` that is reflective and coreflective by a single
functor `q_! = q_*`. The paper asks for `S` and `F` extensive; nothing here uses it. -/
structure QualityType {S : Type u'} {F : Type u''} [Category.{v'} S] [Category.{v''} F]
    (q : S ⥤ F) [q.Full] [q.Faithful] where
  /-- `q_! = q_*`. -/
  L : F ⥤ S
  /-- `q_! ⊣ q^*`. -/
  left : L ⊣ q
  /-- `q^* ⊣ q_*`. -/
  right : q ⊣ L

/-- A central idempotent: an idempotent natural endomorphism of the identity functor. -/
def IsCentralIdempotent {F : Type u''} [Category.{v''} F] (θ : 𝟭 F ⟶ 𝟭 F) : Prop := θ ≫ θ = θ

/-- An extensive quality, Definition 3: a functor `h` to a quality type that preserves finite
coproducts and has as many pieces, `q_! h ≅ p_!`. -/
structure ExtensiveQuality {E : Type u} {S : Type u'} {F : Type u''} [Category.{v} E]
    [Category.{v'} S] [Category.{v''} F] (p : AdjointString E S) {q : S ⥤ F} [q.Full] [q.Faithful]
    (Q : QualityType q) (h : E ⥤ F) : Prop where
  preservesFiniteCoproducts : PreservesFiniteCoproducts h
  pieces : Nonempty (h ⋙ Q.L ≅ p.pieces)

/-- An intensive quality, Definition 4: a functor `s_*` to a quality type that preserves finite
products and coproducts and has as many points, `q_* s_* ≅ p_*`. -/
structure IntensiveQuality {E : Type u} {S : Type u'} {F : Type u''} [Category.{v} E]
    [Category.{v'} S] [Category.{v''} F] (p : AdjointString E S) {q : S ⥤ F} [q.Full] [q.Faithful]
    (Q : QualityType q) (s : E ⥤ F) : Prop where
  preservesFiniteProducts : PreservesFiniteProducts s
  preservesFiniteCoproducts : PreservesFiniteCoproducts s
  points : Nonempty (s ⋙ Q.L ≅ p.points)

namespace QualityType

variable {S : Type u'} {F : Type u''} [Category.{v'} S] [Category.{v''} F] {q : S ⥤ F}
  [q.Full] [q.Faithful] (Q : QualityType q)

/-- The adjoint triple `q_! ⊣ q^* ⊣ q_*` of a quality type. -/
def triple : Adjunction.Triple Q.L q Q.L := ⟨Q.left, Q.right⟩

/-- The canonical map `q_* ⟶ q_!`, whose image under `q^*` is `q^* q_* Y ⟶ Y ⟶ q^* q_! Y`. -/
noncomputable def canonical : Q.L ⟶ Q.L := Q.triple.rightToLeft

theorem map_canonical_app (Y : F) :
    q.map (Q.canonical.app Y) = Q.right.counit.app Y ≫ Q.left.unit.app Y :=
  Q.triple.map_rightToLeft_app Y

/-- The canonical map of a quality type is invertible: `q_!` inverts both adjunction maps, and
`q_! q^* ≅ 𝟭`. -/
instance isIso_canonical_app (Y : F) : IsIso (Q.canonical.app Y) := by
  have nat := Q.left.counit.naturality (Q.canonical.app Y)
  simp only [Functor.comp_map, Functor.id_map, map_canonical_app, Functor.map_comp] at nat
  have : IsIso (Q.left.counit.app (Q.L.obj Y) ≫ Q.canonical.app Y) := by
    rw [← nat]; infer_instance
  exact IsIso.of_isIso_comp_left (Q.left.counit.app (Q.L.obj Y)) _

instance : IsIso Q.canonical := NatIso.isIso_of_isIso_app _

/-- The central idempotent of Proposition 1: `Y ⟶ q^* q_! Y ≅ q^* q_* Y ⟶ Y`. -/
noncomputable def θ : 𝟭 F ⟶ 𝟭 F :=
  Q.left.unit ≫ Functor.whiskerRight (inv Q.canonical) q ≫ Q.right.counit

theorem θ_app (Y : F) : Q.θ.app Y =
    Q.left.unit.app Y ≫ q.map (inv (Q.canonical.app Y)) ≫ Q.right.counit.app Y := by
  simp [θ]

/-- The two adjunction maps split `θ`: `Y` is a retract of `q^* q_! Y` with `θ_Y` as idempotent. -/
theorem θ_split (Y : F) :
    (q.map (inv (Q.canonical.app Y)) ≫ Q.right.counit.app Y) ≫ Q.left.unit.app Y = 𝟙 _ := by
  rw [Category.assoc, ← map_canonical_app, ← q.map_comp, IsIso.inv_hom_id, q.map_id]

theorem θ_idempotent : IsCentralIdempotent Q.θ := by
  ext Y
  simp only [NatTrans.comp_app, θ_app, Category.assoc]
  have h := Q.θ_split Y
  simp only [Category.assoc] at h
  rw [reassoc_of% h]

/-- The objects `θ` fixes are those of the subcategory. -/
theorem θ_app_eq_id_iff (Y : F) : Q.θ.app Y = 𝟙 Y ↔ q.essImage Y := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [θ_app] at h
    exact ⟨Q.L.obj Y, ⟨⟨_, _, Q.θ_split Y, h⟩⟩⟩
  · have : IsIso (Q.left.unit.app Y) := (Q.left.isIso_unit_app_iff_mem_essImage).2 h
    have : IsIso (Q.right.counit.app Y) := (Q.right.isIso_counit_app_iff_mem_essImage).2 h
    have : IsIso (Q.θ.app Y) := by rw [θ_app]; infer_instance
    have idem := congr_app Q.θ_idempotent Y
    rw [NatTrans.comp_app] at idem
    simpa using (cancel_epi (Q.θ.app Y)).1 (idem.trans (Category.comp_id _).symm)

/-- Proposition 1: a quality type has a central idempotent, split by the adjunction maps, whose
fixed objects are those of the subcategory. The paper also calls it minimal, which is not stated
here. -/
theorem exists_centralIdempotent : ∃ θ : 𝟭 F ⟶ 𝟭 F, IsCentralIdempotent θ ∧
    (∀ Y, θ.app Y = 𝟙 Y ↔ q.essImage Y) ∧
    ∀ Y, ∃ (r : Y ⟶ q.obj (Q.L.obj Y)) (s : q.obj (Q.L.obj Y) ⟶ Y), r ≫ s = θ.app Y ∧
      s ≫ r = 𝟙 _ :=
  ⟨Q.θ, Q.θ_idempotent, Q.θ_app_eq_id_iff, fun Y => ⟨_, _, (Q.θ_app Y).symm, Q.θ_split Y⟩⟩

end QualityType

/-- The argument of Proposition 2: if the objects with no idempotent but the identity separate the
maps of `F`, every central idempotent of `F` is the identity. -/
theorem centralIdempotent_eq_id {F : Type u''} [Category.{v''} F] (P : F → Prop)
    (separating : ∀ {X Y : F} (f g : X ⟶ Y), (∀ A, P A → ∀ x : A ⟶ X, x ≫ f = x ≫ g) → f = g)
    (rigid : ∀ A, P A → ∀ e : A ⟶ A, e ≫ e = e → e = 𝟙 A) {θ : 𝟭 F ⟶ 𝟭 F}
    (hθ : IsCentralIdempotent θ) : θ = 𝟙 _ := by
  ext X
  refine separating _ _ fun A hA x => ?_
  have : θ.app A = 𝟙 A := rigid A hA _ (congr_app hθ A)
  simpa [this] using θ.naturality x

/-- Proposition 2: such a category is a quality type only over an equivalent base. The paper
names the toposes it applies to (localic, groupoidal, petit étale, étendues, locally separable),
each of which has a separating subcategory without idempotents; that is the hypothesis here. -/
theorem QualityType.isEquivalence {S : Type u'} {F : Type u''} [Category.{v'} S] [Category.{v''} F]
    {q : S ⥤ F} [q.Full] [q.Faithful] (Q : QualityType q) (P : F → Prop)
    (separating : ∀ {X Y : F} (f g : X ⟶ Y), (∀ A, P A → ∀ x : A ⟶ X, x ≫ f = x ≫ g) → f = g)
    (rigid : ∀ A, P A → ∀ e : A ⟶ A, e ≫ e = e → e = 𝟙 A) : q.IsEquivalence := by
  have hθ := centralIdempotent_eq_id P separating rigid Q.θ_idempotent
  have : q.EssSurj := ⟨fun Y => (Q.θ_app_eq_id_iff Y).1 (by rw [hθ]; rfl)⟩
  exact { }

namespace AdjointString

variable {E : Type u} {S : Type u'} [Category.{v} E] [Category.{v'} S] (p : AdjointString E S)

/-- `p^!` is full and faithful, as `p^*` is. -/
noncomputable def codiscFullyFaithful : p.codisc.FullyFaithful :=
  p.string.rightTriple.fullyFaithfulEquiv (Functor.FullyFaithful.ofFullyFaithful _)

instance : p.codisc.Full := p.codiscFullyFaithful.full
instance : p.codisc.Faithful := p.codiscFullyFaithful.faithful
instance : p.points.IsRightAdjoint := ⟨_, ⟨p.string.adj₂⟩⟩

/-- After Definition 2, (c): the Nullstellensatz holds iff the other canonical map `p^* ⟶ p^!` in
`E` is mono. Mathlib proves it. -/
theorem nullstellensatz_iff_mono :
    p.Nullstellensatz ↔ ∀ X, Mono (p.string.rightTriple.leftToRight.app X) :=
  p.string.epi_leftTriple_rightToLeft_app_iff_mono_rightTriple_leftToRight_app

/-- In a quality type (Menni) pieces are points: `p_! ≅ p_*`. -/
noncomputable def piecesIsoPoints (h : p.IsQualityType) : p.pieces ≅ p.points :=
  haveI : ∀ X, IsIso (p.θ.app X) := h
  haveI : IsIso p.θ := NatIso.isIso_of_isIso_app p.θ
  (asIso p.θ).symm

/-- After Definition 2: if (c) is an isomorphism then (a) follows, since `p_* ≅ p_!` is a right
adjoint. -/
theorem IsQualityType.preservesFiniteProducts (h : p.IsQualityType) :
    PreservesFiniteProducts p.pieces :=
  ⟨fun _ => preservesLimitsOfShape_of_natIso (p.piecesIsoPoints h).symm⟩

/-- A quality type in Menni's sense (Definition 2.3) is one in Lawvere's (Definition 1). -/
noncomputable def IsQualityType.qualityType (h : p.IsQualityType) : QualityType p.disc where
  L := p.points
  left := p.string.adj₁.ofNatIsoLeft (p.piecesIsoPoints h)
  right := p.string.adj₂

section Closed

variable [CartesianMonoidalCategory E] [MonoidalClosed E]

/-- Proposition 3: if `E` is sufficiently cohesive and a quality type then every object of `S` is
subterminal. The paper says `S` is inconsistent; its proof shows exactly this. -/
theorem subterminal_of_sufficientlyCohesive (hs : p.SufficientlyCohesive) (hq : p.IsQualityType)
    {Z B : S} (f g : Z ⟶ B) : f = g := by
  obtain ⟨Y, m, hm, hY⟩ := hs (p.codisc.obj B)
  obtain ⟨t⟩ := hY (𝟙_ E)
  have t : IsTerminal (p.points.obj Y) :=
    t.ofIso ((p.pieces.mapIso (MonoidalClosed.unitNatIso.app Y)).symm ≪≫
      (p.piecesIsoPoints hq).app Y)
  have e : p.points.obj (p.codisc.obj B) ≅ B := asIso (p.string.adj₃.counit.app B)
  rw [← cancel_mono e.inv, ← cancel_mono (p.points.map m)]
  exact t.hom_ext _ _

/-- Proposition 3 as the paper says it: over an extensive base, `S` is inconsistent, its terminal
object initial. The two injections `1 ⟶ 1 + 1` are equal and disjoint. -/
theorem inconsistent_of_sufficientlyCohesive [HasTerminal S] [FinitaryExtensive S]
    (hs : p.SufficientlyCohesive) (hq : p.IsQualityType) :
    Nonempty (IsInitial (⊤_ S)) := by
  have hpb := FinitaryExtensive.isPullback_initial_to_binaryCofan (coprodIsCoprod (⊤_ S) (⊤_ S))
  have heq : (coprod.inl : ⊤_ S ⟶ _) = coprod.inr := p.subterminal_of_sufficientlyCohesive hs hq _ _
  exact ⟨IsInitial.ofStrict (hpb.lift (𝟙 _) (𝟙 _) (by simpa using heq)) initialIsInitial⟩

end Closed

end AdjointString

end DisCoLean.Cohesion
