import Mathlib.CategoryTheory.Category.Cat.Colimit
import Mathlib.CategoryTheory.Category.Cat.Limit
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Data.ZMod.Defs

/-! # Algebraic theories

Chapter II, section 1 of F. William Lawvere, *Functorial semantics of algebraic theories* (thesis,
Columbia, 1963; [TAC Reprints 5](http://www.tac.mta.ca/tac/reprints/articles/5/tr5abs.html),
pages 61 to 69), with the numbers of the paper. Mathlib has no algebraic theories, so they are
defined here.

Lawvere writes composition from left to right, `θφ` for `θ` then `φ`, which is Mathlib's
`θ ≫ φ`. A theory is a functor *out of* finite sets that commutes with coproducts, so that an
`n`-ary operation is a map `1 → n` and the projections `πⁿᵢ` are the coproduct injections; its
algebras are the functors from the dual that commute with products (Chapter III). "Left"
continuity and completeness concern inverse limits, "right" ones direct limits, and "complete"
means both (Chapter I.2).

Left out: the first half of Theorem 1.1, that the category of theories is complete, and with it
Lemma 1.1, which builds coproducts of theories by strings of operations (pages 65 to 68). The
second half of Theorem 1.1 is here, and so are coequalizers (Lemma 1.2).

Proposition 1.3 is proved by another route than the paper's: two distinct maps of `S₀` with the
same value give `π²₀ = π²₁`, so that every hom-set has at most one element.
-/

open CategoryTheory Limits

universe u v w

noncomputable section

namespace DisCoLean.FunctorialSemantics

/-- `S₀`, the finite sets `n = {0, …, n - 1}` and all maps between them: Mathlib's standard
skeleton of finite sets, whose objects are the naturals. -/
abbrev S0 : Cat.{u, u} := Cat.of FintypeCat.Skeleton.{u}

/-- The object `n` of `S₀`. -/
abbrev fin (n : ℕ) : FintypeCat.Skeleton.{u} := FintypeCat.Skeleton.mk n

/-- The map `1 → n` of `S₀` with value `i`. -/
def pick {n : ℕ} (i : Fin n) : fin.{u} 1 ⟶ fin n := fun _ => ⟨i⟩

/-- The map `0 → n` of `S₀`. -/
def fromZero (n : ℕ) : fin.{u} 0 ⟶ fin n := fun x => x.down.elim0

/-- In `S₀`, `n` is the `n`-fold coproduct of `1`, with injections `pick i`. -/
def isColimitPick (n : ℕ) : IsColimit (Cofan.mk (fin.{u} n) (pick (n := n))) :=
  Cofan.IsColimit.mk _ (fun s x => s.inj x.down ⟨0, Nat.zero_lt_one⟩)
    (fun s i => by
      funext ⟨x⟩
      obtain rfl := Fin.fin_one_eq_zero x
      rfl)
    (fun s m hm => by
      funext x
      have := congrFun (hm x.down) ⟨0, Nat.zero_lt_one⟩
      exact this)

/-- The inclusion `a → a + b`. -/
def inl (a b : ℕ) : fin.{u} a ⟶ fin (a + b) := fun i => ⟨Fin.castAdd b i.down⟩
/-- The inclusion `b → a + b`. -/
def inr (a b : ℕ) : fin.{u} b ⟶ fin (a + b) := fun j => ⟨Fin.natAdd a j.down⟩

theorem pick_inl {a b : ℕ} (i : Fin a) : pick.{u} i ≫ inl a b = pick (Fin.castAdd b i) := rfl
theorem pick_inr {a b : ℕ} (j : Fin b) : pick.{u} j ≫ inr a b = pick (Fin.natAdd a j) := rfl

/-- The map out of `a + b` that is `f` on the first `a` and `g` on the last `b`. -/
def split {X : Sort*} {a b : ℕ} (f : Fin a → X) (g : Fin b → X) (k : Fin (a + b)) : X :=
  Sum.elim f g (finSumFinEquiv.symm k)

@[simp] theorem split_castAdd {X : Sort*} {a b : ℕ} (f : Fin a → X) (g : Fin b → X) (i : Fin a) :
    split f g (Fin.castAdd b i) = f i := by simp [split]

@[simp] theorem split_natAdd {X : Sort*} {a b : ℕ} (f : Fin a → X) (g : Fin b → X) (j : Fin b) :
    split f g (Fin.natAdd a j) = g j := by simp [split]

/-- In `S₀`, `a + b` is the coproduct of `a` and `b`. -/
def isColimitInlInr (a b : ℕ) : IsColimit (BinaryCofan.mk (inl.{u} a b) (inr a b)) :=
  BinaryCofan.IsColimit.mk _
    (fun {T} f g => fun k => split (fun i => f ⟨i⟩) (fun j => g ⟨j⟩) (k.down : Fin (a + b)))
    (fun {T} f g => by funext ⟨i⟩; exact split_castAdd _ _ i)
    (fun {T} f g => by funext ⟨j⟩; exact split_natAdd _ _ j)
    (fun {T} f g _ h1 h2 => by
      funext ⟨k⟩
      change Fin (a + b) at k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · exact (congrFun h1 ⟨i⟩).trans
          (split_castAdd (fun i => f ⟨i⟩) (fun j => g ⟨j⟩) i).symm
      · exact (congrFun h2 ⟨j⟩).trans
          (split_natAdd (fun i => f ⟨i⟩) (fun j => g ⟨j⟩) j).symm)

/-- `0` is initial in `S₀`. -/
def isInitialFin0 : IsInitial (fin.{u} 0) :=
  IsInitial.ofUniqueHom (fun _ => fromZero _) fun _ _ => funext fun x => x.down.elim0

instance (X Y : FintypeCat.Skeleton.{u}) : HasColimit (pair X Y) :=
  HasColimit.mk ⟨_, isColimitInlInr X.len Y.len⟩

instance : HasBinaryCoproducts FintypeCat.Skeleton.{u} :=
  ⟨fun K => hasColimit_of_iso (diagramIsoPair K)⟩

instance : HasInitial FintypeCat.Skeleton.{u} := isInitialFin0.hasInitial

instance : HasFiniteCoproducts FintypeCat.Skeleton.{u} :=
  hasFiniteCoproducts_of_has_binary_and_initial

/-- Page 63: a functor `F : S₀ → C` commutes with finite coproducts as soon as each `n` goes to the
`n`-fold coproduct of `1`, with the images of `1 → n` as injections. -/
theorem preservesFiniteCoproducts_of_isColimit {C : Type v} [Category.{w} C]
    (F : FintypeCat.Skeleton.{u} ⥤ C)
    (h : ∀ n, IsColimit (Cofan.mk (F.obj (fin n)) fun i : Fin n => F.map (pick i))) :
    PreservesFiniteCoproducts F := by
  have : PreservesColimitsOfShape (Discrete.{0} PEmpty) F := by
    have : PreservesColimit (Functor.empty _) F :=
      preservesColimit_of_preserves_colimit_cocone isInitialFin0 <|
        (isColimitMapCoconeEmptyCoconeEquiv F _).symm <|
          IsInitial.ofUniqueHom (fun _ => Cofan.IsColimit.desc (h 0) fun i => i.elim0)
            fun _ _ => Cofan.IsColimit.hom_ext (h 0) _ _ fun i => i.elim0
    exact preservesColimitsOfShape_pempty_of_preservesInitial F
  have : PreservesColimitsOfShape (Discrete WalkingPair) F := ⟨fun {K} => by
    suffices PreservesColimit (pair (K.obj ⟨.left⟩) (K.obj ⟨.right⟩)) F from
      preservesColimit_of_iso_diagram F (diagramIsoPair K).symm
    let a := (K.obj ⟨.left⟩).len; let b := (K.obj ⟨.right⟩).len
    refine preservesColimit_of_preserves_colimit_cocone (isColimitInlInr a b) ?_
    refine (isColimitMapCoconeBinaryCofanEquiv F _ _).symm ?_
    refine BinaryCofan.IsColimit.mk _
      (fun {T} f g => Cofan.IsColimit.desc (h (a + b))
        (split (fun i => F.map (pick i) ≫ f) (fun j => F.map (pick j) ≫ g)))
      (fun f g => Cofan.IsColimit.hom_ext (h a) _ _ fun i => by
        change F.map (pick i) ≫ F.map (inl a b) ≫ _ = F.map (pick i) ≫ f
        rw [← Functor.map_comp_assoc, pick_inl]
        exact (Cofan.IsColimit.fac (h (a + b)) _ _).trans (split_castAdd _ _ i))
      (fun f g => Cofan.IsColimit.hom_ext (h b) _ _ fun j => by
        change F.map (pick j) ≫ F.map (inr a b) ≫ _ = F.map (pick j) ≫ g
        rw [← Functor.map_comp_assoc, pick_inr]
        exact (Cofan.IsColimit.fac (h (a + b)) _ _).trans (split_natAdd _ _ j))
      (fun f g m h1 h2 => Cofan.IsColimit.hom_ext (h (a + b)) _ _ fun k => by
        refine (?_ : _ = _).trans (Cofan.IsColimit.fac (h (a + b)) _ k).symm
        change F.map (pick k) ≫ m = _
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · rw [split_castAdd, ← pick_inl, Functor.map_comp_assoc]
          exact congrArg _ h1
        · rw [split_natAdd, ← pick_inr, Functor.map_comp_assoc]
          exact congrArg _ h2)⟩
  exact ⟨fun n => PreservesFiniteCoproducts.of_preserves_binary_and_initial F (Fin n)⟩

/-! ## 1. The category of algebraic theories -/

/-- Definition, page 62: an algebraic theory is an object `S₀ → A` of `({S₀}, C₁)`, Mathlib's
category `Under S₀` of categories under `S₀`, that commutes with finite coproducts and is a
bijection on objects. -/
def IsAlgebraicTheory : ObjectProperty (Under S0.{u}) := fun A =>
  Function.Bijective A.hom.toFunctor.obj ∧ PreservesFiniteCoproducts A.hom.toFunctor

/-- The category `𝒯` of algebraic theories, a full subcategory of `({S₀}, C₁)`. -/
abbrev Theory := IsAlgebraicTheory.{u}.FullSubcategory

namespace Theory

variable (A : Theory.{u})

/-- The category `A` of a theory `S₀ → A`. -/
abbrev C : Type u := A.obj.right

/-- The functor `S₀ → A` of a theory. -/
abbrev incl : FintypeCat.Skeleton.{u} ⥤ A.C := A.obj.hom.toFunctor

instance : PreservesFiniteCoproducts A.incl := A.property.2

/-- The object `n_A`, the value of the theory at `n`. -/
abbrev ob (n : ℕ) : A.C := A.incl.obj (fin n)

/-- Definition, page 61: an `n`-ary operation is a map `1_A → n_A`. -/
abbrev Operation (n : ℕ) : Type u := A.ob 1 ⟶ A.ob n

/-- The `n`-ary variable `πⁿᵢ`, the value of `i : 1 → n`. -/
def π (n : ℕ) (i : Fin n) : A.Operation n := A.incl.map (pick i)

/-- Every object of a theory is some `n_A`. -/
theorem exists_ob (X : A.C) : ∃ n, A.ob n = X := by
  obtain ⟨k, hk⟩ := A.property.1.2 X
  exact ⟨k.len, by rw [← hk]; rfl⟩

/-- Page 63: `n_A` is the `n`-fold coproduct of `1_A`, with injections the variables `πⁿᵢ`. -/
def isColimitπ (n : ℕ) : IsColimit (Cofan.mk (A.ob n) (A.π n)) :=
  isColimitCofanMkObjOfIsColimit A.incl (fun _ : Fin n => fin 1) _ (isColimitPick n)

/-- The map `{θ₀ … θₙ₋₁} : n → m` of `n` operations, page 68. -/
def tuple {n m : ℕ} (θ : Fin n → A.Operation m) : A.ob n ⟶ A.ob m :=
  Cofan.IsColimit.desc (A.isColimitπ n) θ

@[reassoc (attr := simp)]
theorem π_tuple {n m : ℕ} (θ : Fin n → A.Operation m) (i : Fin n) :
    A.π n i ≫ A.tuple θ = θ i :=
  Cofan.IsColimit.fac (A.isColimitπ n) θ i

theorem hom_ext {n m : ℕ} {f g : A.ob n ⟶ A.ob m} (h : ∀ i, A.π n i ≫ f = A.π n i ≫ g) :
    f = g :=
  Cofan.IsColimit.hom_ext (A.isColimitπ n) _ _ h

/-- Page 63: the maps `n → m` are the `n`-tuples of `m`-ary operations. -/
def homEquiv (n m : ℕ) : (A.ob n ⟶ A.ob m) ≃ (Fin n → A.Operation m) where
  toFun f i := A.π n i ≫ f
  invFun := A.tuple
  left_inv f := A.hom_ext fun i => by simp
  right_inv θ := funext fun i => by simp

/-- Page 63: `0_A` is initial in `A`. -/
def isInitialOb0 : IsInitial (A.ob 0) :=
  IsInitial.ofUniqueHom (fun _ => Cofan.IsColimit.desc (A.isColimitπ 0) fun i => i.elim0)
    fun _ _ => Cofan.IsColimit.hom_ext (A.isColimitπ 0) _ _ fun i => i.elim0

/-- A map of theories, a functor `A → B` under `S₀`, sends `n_A` to `n_B`. -/
theorem map_ob {A B : Theory.{u}} (f : A ⟶ B) (n : ℕ) :
    f.hom.right.toFunctor.obj (A.ob n) = B.ob n :=
  congrArg (fun F : S0 ⟶ B.obj.right => F.toFunctor.obj (fin n)) (Under.w f.hom)

/-- The value of a map of theories on a map `n_A → m_A`. -/
def mapHom {A B : Theory.{u}} (f : A ⟶ B) {n m : ℕ} (θ : A.ob n ⟶ A.ob m) : B.ob n ⟶ B.ob m :=
  eqToHom (map_ob f n).symm ≫ f.hom.right.toFunctor.map θ ≫ eqToHom (map_ob f m)

@[simp]
theorem mapHom_id {n m : ℕ} (θ : A.ob n ⟶ A.ob m) : mapHom (𝟙 A) θ = θ := by
  simp [mapHom]

@[simp]
theorem mapHom_comp {A B D : Theory.{u}} (f : A ⟶ B) (g : B ⟶ D) {n m : ℕ}
    (θ : A.ob n ⟶ A.ob m) : mapHom (f ≫ g) θ = mapHom g (mapHom f θ) := by
  simp only [mapHom, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans]
  rfl

@[simp]
theorem mapHom_comp_hom {A B : Theory.{u}} (f : A ⟶ B) {n m k : ℕ} (θ : A.ob n ⟶ A.ob m)
    (φ : A.ob m ⟶ A.ob k) : mapHom f (θ ≫ φ) = mapHom f θ ≫ mapHom f φ := by
  simp [mapHom]

@[simp]
theorem mapHom_incl {A B : Theory.{u}} (f : A ⟶ B) {n m : ℕ} (σ : fin n ⟶ fin m) :
    mapHom f (A.incl.map σ) = B.incl.map σ := by
  have h := Functor.congr_hom (congrArg Cat.Hom.toFunctor (Under.w f.hom)) σ
  simp only [mapHom]
  erw [h]
  simp

/-- Every object of a theory is named by a unique `n`. -/
theorem ob_injective (A : Theory.{u}) {n m : ℕ} (h : A.ob n = A.ob m) : n = m :=
  congrArg FintypeCat.Skeleton.len (A.property.1.1 h)

/-- Two maps of theories are equal when they agree on every map `n → m`. -/
theorem hom_ext' {A B : Theory.{u}} {f g : A ⟶ B}
    (h : ∀ {n m : ℕ} (θ : A.ob n ⟶ A.ob m), mapHom f θ = mapHom g θ) : f = g := by
  apply ObjectProperty.hom_ext
  apply Under.UnderMorphism.ext
  apply Cat.ext
  have hobj (X : A.C) : f.hom.right.toFunctor.obj X = g.hom.right.toFunctor.obj X := by
    obtain ⟨n, rfl⟩ := A.exists_ob X
    rw [map_ob, map_ob]
  refine CategoryTheory.Functor.ext hobj fun X Y θ => ?_
  obtain ⟨n, rfl⟩ := A.exists_ob X
  obtain ⟨m, rfl⟩ := A.exists_ob Y
  have := congrArg (fun k => eqToHom (map_ob f n) ≫ k ≫ eqToHom (map_ob f m).symm) (h θ)
  simpa [mapHom] using this

/-- A map of theories from a functor that commutes with the functors out of `S₀`. -/
def homMk {A B : Theory.{u}} (F : A.C ⥤ B.C) (w : A.incl ⋙ F = B.incl) : A ⟶ B :=
  ObjectProperty.homMk (Under.homMk F.toCatHom (Cat.ext w))

theorem mapHom_tuple {A B : Theory.{u}} (f : A ⟶ B) {n m : ℕ} (θ : Fin n → A.Operation m) :
    mapHom f (A.tuple θ) = B.tuple fun i => mapHom f (θ i) :=
  B.hom_ext fun i => by
    rw [π_tuple, π, ← mapHom_incl f, ← mapHom_comp_hom, ← π, π_tuple]

theorem tuple_π_comp (B : Theory.{u}) {n m : ℕ} (θ : B.ob n ⟶ B.ob m) :
    B.tuple (fun i => B.π n i ≫ θ) = θ :=
  (B.homEquiv n m).left_inv θ

@[reassoc (attr := simp)]
theorem π_desc (B : Theory.{u}) {n : ℕ} {Y : B.C} (f : Fin n → (B.ob 1 ⟶ Y)) (i : Fin n) :
    B.π n i ≫ Cofan.IsColimit.desc (B.isColimitπ n) f = f i :=
  Cofan.IsColimit.fac (B.isColimitπ n) f i

/-- Proposition 1.1, the first half: `({S₀}, C₁)` has products and coproducts, and the codomain
functor to `C₁` is left continuous. -/
theorem under_complete :
    HasLimits (Under S0.{u}) ∧ HasColimits (Under S0.{u}) ∧
      PreservesLimits (Under.forget S0.{u}) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- In a category under `X`, the binary coproduct is the pushout of the two maps out of `X`. -/
theorem _root_.CategoryTheory.Under.isPushout_coprod {T : Type v} [Category.{w} T] {X : T}
    (A B : Under X)
    [HasBinaryCoproduct A B] :
    IsPushout A.hom B.hom (coprod.inl : A ⟶ A ⨿ B).right (coprod.inr : B ⟶ A ⨿ B).right := by
  have eq : A.hom ≫ (coprod.inl : A ⟶ A ⨿ B).right = B.hom ≫ (coprod.inr : B ⟶ A ⨿ B).right := by
    rw [Under.w, Under.w]
  let W (s : PushoutCocone A.hom B.hom) : Under X := Under.mk (A.hom ≫ s.inl)
  let u (s : PushoutCocone A.hom B.hom) : A ⟶ W s := Under.homMk s.inl
  let v (s : PushoutCocone A.hom B.hom) : B ⟶ W s := Under.homMk s.inr s.condition.symm
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk eq
    (fun s => (coprod.desc (u s) (v s)).right)
    (fun s => by rw [← Under.comp_right, coprod.inl_desc]; rfl)
    (fun s => by rw [← Under.comp_right, coprod.inr_desc]; rfl)
    (fun s m h1 h2 => ?_))
  let m' : A ⨿ B ⟶ W s := Under.homMk m (by
    change _ = A.hom ≫ s.inl
    rw [← Under.w (coprod.inl : A ⟶ A ⨿ B), Category.assoc, h1])
  have : m' = coprod.desc (u s) (v s) :=
    coprod.hom_ext (by ext; rw [coprod.inl_desc]; exact h1) (by ext; rw [coprod.inr_desc]; exact h2)
  exact congrArg CommaMorphism.right this

/-- Proposition 1.1, the second half: a binary coproduct in `({S₀}, C₁)` is the comeet, that is
the pushout, of the two functors out of `S₀`. -/
theorem under_coprod_isPushout (A B : Under S0.{u}) :
    IsPushout A.hom B.hom (coprod.inl : A ⟶ A ⨿ B).right (coprod.inr : B ⟶ A ⨿ B).right :=
  Under.isPushout_coprod A B

/-- Proposition 1.2, the first half: `0_A → 1_A` is a monomorphism. -/
theorem mono_fromZero : Mono (A.incl.map (fromZero 1)) := by
  constructor
  intro Y g h hgh
  obtain ⟨k, rfl⟩ := A.exists_ob Y
  cases k with
  | zero => exact A.isInitialOb0.hom_ext g h
  | succ k =>
    by_cases hx : Nonempty (A.ob 1 ⟶ A.ob 0)
    · obtain ⟨x⟩ := hx
      have hex : A.incl.map (fromZero 1) ≫ x = 𝟙 _ := A.isInitialOb0.hom_ext _ _
      have := congrArg (· ≫ x) hgh
      simpa only [Category.assoc, hex, Category.comp_id] using this
    · exact (hx ⟨A.π (k + 1) 0 ≫ g⟩).elim

/-- Proposition 1.2, the second half: when there is a map `1_A → 0_A`, the map `0_A → 1_A` is a
retract, that is a split monomorphism. -/
theorem isSplitMono_fromZero (x : A.ob 1 ⟶ A.ob 0) : IsSplitMono (A.incl.map (fromZero 1)) :=
  ⟨⟨⟨x, A.isInitialOb0.hom_ext _ _⟩⟩⟩

/-- Page 63: `S₀` itself, the theory of equality. -/
def equality : Theory.{u} :=
  ⟨Under.mk (𝟙 S0), Function.bijective_id, inferInstanceAs (PreservesFiniteCoproducts (𝟭 _))⟩

/-- Page 63: the theory of equality is initial in `𝒯`. -/
def isInitialEquality : IsInitial equality.{u} :=
  IsInitial.ofUniqueHom (fun A => ⟨Under.homMk A.obj.hom (by simp [equality])⟩) fun A f => by
    apply ObjectProperty.hom_ext
    apply Under.UnderMorphism.ext
    exact (by simpa [equality] using Under.w f.hom : f.hom.right = A.obj.hom)

/-- The arrow category `2 = {0 → 1}` of Chapter I, page 30. -/
abbrev Two := Fin 2

/-- Page 63: a theory is inconsistent when its category is equivalent to `1` or to `2`. -/
def Inconsistent : Prop :=
  Nonempty (A.C ≌ Discrete PUnit.{1}) ∨ Nonempty (A.C ≌ Two)

/-- Two maps out of `1_A`, as one map out of `2_A`. -/
abbrev pair' {X : A.C} (φ ψ : A.ob 1 ⟶ X) : A.ob 2 ⟶ X :=
  Cofan.IsColimit.desc (A.isColimitπ 2) ![φ, ψ]

/-- When `π²₀ = π²₁`, every hom-set of the theory has at most one element. -/
theorem subsingleton_of_π_eq (h : A.π 2 0 = A.π 2 1) (X Y : A.C) : Subsingleton (X ⟶ Y) := by
  have one (Y : A.C) : Subsingleton (A.ob 1 ⟶ Y) := ⟨fun φ ψ => by
    have h0 := A.π_desc ![φ, ψ] 0
    have h1 := A.π_desc ![φ, ψ] 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    calc φ = A.π 2 0 ≫ pair' A φ ψ := h0.symm
      _ = A.π 2 1 ≫ pair' A φ ψ := by rw [h]
      _ = ψ := h1⟩
  obtain ⟨k, rfl⟩ := A.exists_ob X
  exact ⟨fun f g => Cofan.IsColimit.hom_ext (A.isColimitπ k) _ _ fun _ => Subsingleton.elim _ _⟩

/-- A map `n_A → X` whose components are all `φ`. -/
abbrev const {k : ℕ} {X : A.C} (φ : A.ob 1 ⟶ X) : A.ob k ⟶ X :=
  Cofan.IsColimit.desc (A.isColimitπ k) fun _ => φ

open Classical in
/-- Proposition 1.3: a theory that identifies two distinct maps of `S₀` is inconsistent. -/
theorem inconsistent_of_map_eq {m n : ℕ} (σ τ : fin m ⟶ fin n) (hστ : σ ≠ τ)
    (h : A.incl.map σ = A.incl.map τ) : A.Inconsistent := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
    by_contra hc
    push Not at hc
    exact hστ (funext hc)
  obtain ⟨j, rfl⟩ : ∃ j : Fin m, i = ⟨j⟩ := ⟨i.down, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin n, σ ⟨j⟩ = ⟨a⟩ := ⟨(σ ⟨j⟩).down, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin n, τ ⟨j⟩ = ⟨b⟩ := ⟨(τ ⟨j⟩).down, rfl⟩
  have hab : a ≠ b := fun e => hi (by rw [ha, hb, e])
  have hπ : A.π n a = A.π n b := by
    have e1 : pick a = pick j ≫ σ := funext fun _ => ha.symm
    have e2 : pick b = pick j ≫ τ := funext fun _ => hb.symm
    change A.incl.map (pick a) = A.incl.map (pick b)
    rw [e1, e2, Functor.map_comp, Functor.map_comp, h]
  have h01 : A.π 2 0 = A.π 2 1 := by
    let t := Cofan.IsColimit.desc (A.isColimitπ n)
      fun k => if k = a then A.π 2 0 else A.π 2 1
    have h0 : A.π n a ≫ t = A.π 2 0 := by rw [π_desc, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    have h1 : A.π n b ≫ t = A.π 2 1 := by
      rw [π_desc, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hab))]
    rw [← h0, ← h1, hπ]
  have := A.subsingleton_of_π_eq h01
  by_cases hx : Nonempty (A.ob 1 ⟶ A.ob 0)
  · obtain ⟨x⟩ := hx
    have hom (X Y : A.C) : Nonempty (X ⟶ Y) := by
      obtain ⟨k, rfl⟩ := A.exists_ob X
      exact ⟨A.const (k := k) x ≫ A.isInitialOb0.to Y⟩
    let F : A.C ⥤ Discrete PUnit.{1} := (Functor.const A.C).obj ⟨PUnit.unit⟩
    have : F.Full := ⟨fun {X Y} _ => ⟨(hom X Y).some, Subsingleton.elim _ _⟩⟩
    have : F.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
    have : F.EssSurj := ⟨fun Y => ⟨A.ob 0, ⟨eqToIso (Discrete.ext (Subsingleton.elim _ _))⟩⟩⟩
    have : F.IsEquivalence := {}
    exact Or.inl ⟨F.asEquivalence⟩
  · have toZero {X Y : A.C} (f : X ⟶ Y) : Nonempty (Y ⟶ A.ob 0) → Nonempty (X ⟶ A.ob 0) :=
      fun ⟨g⟩ => ⟨f ≫ g⟩
    let F : A.C ⥤ Two :=
      { obj := fun X => if Nonempty (X ⟶ A.ob 0) then 0 else 1
        map := fun {X Y} f => homOfLE (by
          by_cases hY : Nonempty (Y ⟶ A.ob 0)
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hY),
              ite_eq_left_of_eq_true _ _ (eq_true (toZero f hY))]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hY)]
            split_ifs <;> decide) }
    have : F.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
    have : F.Full := ⟨fun {X Y} f => by
      obtain ⟨k, rfl⟩ := A.exists_ob X
      obtain ⟨l, rfl⟩ := A.exists_ob Y
      refine ⟨?_, Subsingleton.elim _ _⟩
      by_cases hX : Nonempty (A.ob k ⟶ A.ob 0)
      · exact hX.some ≫ A.isInitialOb0.to _
      have hY : ¬Nonempty (A.ob l ⟶ A.ob 0) := fun hY => by
        have := leOfHom f
        change (if Nonempty (A.ob k ⟶ A.ob 0) then (0 : Two) else 1) ≤
          (if Nonempty (A.ob l ⟶ A.ob 0) then (0 : Two) else 1) at this
        rw [ite_eq_right_of_eq_false _ _ (eq_false hX),
          ite_eq_left_of_eq_true _ _ (eq_true hY)] at this
        exact absurd this (by decide)
      cases l with
      | zero => exact (hY ⟨𝟙 _⟩).elim
      | succ l => exact A.const (A.π (l + 1) 0)⟩
    have : F.EssSurj := ⟨fun Y => by
      fin_cases Y
      · exact ⟨A.ob 0, ⟨eqToIso (by simp [F]; exact ⟨𝟙 _⟩)⟩⟩
      · exact ⟨A.ob 1, ⟨eqToIso (by simp [F, hx])⟩⟩⟩
    have : F.IsEquivalence := {}
    exact Or.inr ⟨F.asEquivalence⟩

/-- Page 64: a definable constant is a unary operation `θ` with `θπ²₀ = θπ²₁`. -/
def IsDefinableConstant (θ : A.Operation 1) : Prop :=
  θ ≫ A.π 2 0 = θ ≫ A.π 2 1

/-- Page 64: the definable constant `x(0 → 1)` of an expressible constant `x : 1_A → 0_A`. -/
def express (x : A.ob 1 ⟶ A.ob 0) : A.Operation 1 :=
  x ≫ A.incl.map (fromZero 1)

/-- Page 64: every expressible constant determines a definable one. -/
theorem isDefinableConstant_express (x : A.ob 1 ⟶ A.ob 0) :
    A.IsDefinableConstant (A.express x) := by
  simp only [IsDefinableConstant, express, Category.assoc]
  congr 1
  exact A.isInitialOb0.hom_ext _ _

/-- Proposition 1.4: if `θ` is a definable constant and `φ` a unary operation, then `φθ` is a
definable constant and `θφ = θ`. -/
theorem IsDefinableConstant.comp {A : Theory.{u}} {θ : A.Operation 1} (hθ : A.IsDefinableConstant θ)
    (φ : A.Operation 1) : A.IsDefinableConstant (φ ≫ θ) ∧ θ ≫ φ = θ := by
  refine ⟨by simp only [IsDefinableConstant, Category.assoc] at hθ ⊢; rw [hθ], ?_⟩
  let t := A.tuple ![𝟙 (A.ob 1), φ]
  have h0 : A.π 2 0 ≫ t = 𝟙 _ := A.π_tuple _ 0
  have h1 : A.π 2 1 ≫ t = φ := A.π_tuple _ 1
  calc θ ≫ φ = θ ≫ A.π 2 1 ≫ t := by rw [h1]
    _ = θ ≫ A.π 2 0 ≫ t := by rw [← Category.assoc, ← hθ, Category.assoc]
    _ = θ := by rw [h0, Category.comp_id]

/-- Proposition 1.5: either every definable constant is expressible or none is, that is either
`(1_A, 0_A) ≅ K` by the map `x ↦ x(0 → 1)`, or `(1_A, 0_A)` is empty. -/
theorem express_bijective_or_isEmpty :
    Function.Bijective (fun x => (⟨A.express x, A.isDefinableConstant_express x⟩ :
      {θ // A.IsDefinableConstant θ})) ∨ IsEmpty (A.ob 1 ⟶ A.ob 0) := by
  by_cases hx : Nonempty (A.ob 1 ⟶ A.ob 0)
  · obtain ⟨x⟩ := hx
    refine Or.inl ⟨fun y z h => ?_, fun ⟨θ, hθ⟩ => ⟨θ ≫ x, Subtype.ext ?_⟩⟩
    · have := A.mono_fromZero
      exact cancel_mono _ |>.1 (congrArg Subtype.val h)
    · simpa [express] using (hθ.comp (x ≫ A.incl.map (fromZero 1))).2
  · exact Or.inr (not_nonempty_iff.1 hx)

/-- The codiscrete category on the objects of `S₀`: one map between any two objects. -/
def Chaotic : Type u := FintypeCat.Skeleton.{u}

instance : SmallCategory Chaotic.{u} where
  Hom _ _ := PUnit
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

/-- `S₀ → Chaotic`, the identity on objects. -/
def toChaotic : FintypeCat.Skeleton.{u} ⥤ Chaotic.{u} where
  obj k := k
  map _ := ⟨⟩

/-- The terminal theory, with one map between any two objects: it is inconsistent. -/
def terminal : Theory.{u} :=
  ⟨Under.mk toChaotic.toCatHom, Function.bijective_id,
    preservesFiniteCoproducts_of_isColimit _ fun _ =>
      Cofan.IsColimit.mk _ (fun _ => ⟨⟩) (fun _ _ => rfl) (fun _ _ _ => rfl)⟩

/-- The terminal theory is terminal in `𝒯`. -/
def isTerminalTerminal : IsTerminal terminal.{u} := by
  refine IsTerminal.ofUniqueHom (fun A => homMk
    { obj := (Equiv.ofBijective _ A.property.1).symm
      map := fun _ => (⟨⟩ : PUnit) } ?_) fun _ _ => hom_ext' fun _ => rfl
  refine CategoryTheory.Functor.ext (fun k => (Equiv.ofBijective _ A.property.1).symm_apply_apply k)
    fun _ _ _ => rfl

/-- Theorem 1.1, the second half: neither the inclusion `𝒯 → ({S₀}, C₁)` nor its composite with
the codomain functor `({S₀}, C₁) → C₁` is left continuous. -/
theorem not_left_continuous :
    ¬PreservesLimits IsAlgebraicTheory.{u}.ι ∧
      ¬PreservesLimits (IsAlgebraicTheory.{u}.ι ⋙ Under.forget S0) := by
  have two : ¬PreservesLimits (IsAlgebraicTheory.{u}.ι ⋙ Under.forget S0) := fun h => by
    have := preservesLimitsOfSize_shrink.{0, u, 0, u} (IsAlgebraicTheory.{u}.ι ⋙ Under.forget S0)
    have hT := isTerminalTerminal.isTerminalObj (IsAlgebraicTheory.{u}.ι ⋙ Under.forget S0)
    let p (k : ℕ) : Cat.of (Discrete PUnit.{u + 1}) ⟶ (IsAlgebraicTheory.ι ⋙ Under.forget S0).obj
        terminal :=
      Functor.toCatHom (C := Discrete PUnit.{u + 1}) (D := Chaotic.{u})
        ((Functor.const _).obj (fin k))
    have := congrArg (fun F => (F.toFunctor.obj ⟨⟨⟩⟩ : Chaotic.{u}).len) (hT.hom_ext (p 0) (p 1))
    exact absurd this (by decide : (0 : ℕ) ≠ 1)
  exact ⟨fun _ => two inferInstance, two⟩

/-- Definition, page 68: a congruence relation `R` in a theory `B`, a relation `Rₙ,ₘ` on the maps
`n → m` that is an equivalence and is closed under composition and tuples. -/
structure Congruence (B : Theory.{u}) where
  /-- The relation `Rₙ,ₘ` on the maps `n_B → m_B`. -/
  rel : ∀ n m : ℕ, (B.ob n ⟶ B.ob m) → (B.ob n ⟶ B.ob m) → Prop
  /-- Condition (1). -/
  comp : ∀ {n n' n'' : ℕ} {θ θ' : B.ob n ⟶ B.ob n'} {φ φ' : B.ob n' ⟶ B.ob n''},
    rel n n' θ θ' → rel n' n'' φ φ' → rel n n'' (θ ≫ φ) (θ' ≫ φ')
  /-- Condition (2). -/
  tuple : ∀ {n m : ℕ} {θ θ' : Fin n → B.Operation m},
    (∀ i, rel 1 m (θ i) (θ' i)) → rel n m (B.tuple θ) (B.tuple θ')
  /-- Condition (3). -/
  equivalence : ∀ n m : ℕ, Equivalence (rel n m)

/-- Page 69: a map of theories identifies the pairs of a relation. -/
def Identifies {B Q : Theory.{u}} (R : ∀ n m : ℕ, (B.ob n ⟶ B.ob m) → (B.ob n ⟶ B.ob m) → Prop)
    (η : B ⟶ Q) : Prop :=
  ∀ n m θ θ', R n m θ θ' → mapHom η θ = mapHom η θ'

namespace Congruence

variable {B : Theory.{u}} (R : Congruence B)

/-- The congruence as a relation on the maps of `B`, read through any names `n_B` of its ends. -/
def homRel : HomRel B.C := fun X Y f g => ∀ (n m : ℕ) (hX : B.ob n = X) (hY : B.ob m = Y),
  R.rel n m (eqToHom hX ≫ f ≫ eqToHom hY.symm) (eqToHom hX ≫ g ≫ eqToHom hY.symm)

theorem homRel_iff {n m : ℕ} (θ θ' : B.ob n ⟶ B.ob m) : R.homRel θ θ' ↔ R.rel n m θ θ' := by
  refine ⟨fun h => by simpa using h n m rfl rfl, fun h n' m' hX hY => ?_⟩
  obtain rfl := B.ob_injective hX
  obtain rfl := B.ob_injective hY
  simpa using h

instance : HomRel.IsStableUnderPrecomp R.homRel where
  comp_left {X Y Z} f g g' h := fun n m hX hZ => by
    obtain ⟨k, rfl⟩ := B.exists_ob Y
    have := R.comp ((R.equivalence n k).refl (eqToHom hX ≫ f)) (h k m rfl hZ)
    simpa using this

instance : HomRel.IsStableUnderPostcomp R.homRel where
  comp_right {X Y Z} f f' g h := fun n m hX hZ => by
    obtain ⟨k, rfl⟩ := B.exists_ob Y
    have := R.comp (h n k hX rfl) ((R.equivalence k m).refl (g ≫ eqToHom hZ.symm))
    simpa using this

instance : CategoryTheory.Congruence R.homRel where
  equivalence := ⟨fun _ n m _ _ => (R.equivalence n m).refl _,
    fun h n m hX hY => (R.equivalence n m).symm (h n m hX hY),
    fun h h' n m hX hY => (R.equivalence n m).trans (h n m hX hY) (h' n m hX hY)⟩

/-- The functor `B → B/R`. -/
abbrev functor : B.C ⥤ CategoryTheory.Quotient R.homRel := Quotient.functor R.homRel

theorem functor_map_eq_iff {n m : ℕ} (θ θ' : B.ob n ⟶ B.ob m) :
    R.functor.map θ = R.functor.map θ' ↔ R.rel n m θ θ' :=
  (Quotient.functor_map_eq_iff _ _ _).trans (R.homRel_iff θ θ')

theorem rel_of_π {n m : ℕ} {θ θ' : B.ob n ⟶ B.ob m}
    (h : ∀ i, R.rel 1 m (B.π n i ≫ θ) (B.π n i ≫ θ')) : R.rel n m θ θ' := by
  have := R.tuple h
  rwa [tuple_π_comp, tuple_π_comp] at this

/-- The quotient theory `B/R`, page 69. -/
def quotient : Theory.{u} :=
  ⟨Under.mk (B.incl ⋙ R.functor).toCatHom, by
    change Function.Bijective (fun k => (⟨B.incl.obj k⟩ : CategoryTheory.Quotient R.homRel))
    refine ⟨fun a b h => B.property.1.1 (congrArg Quotient.as h), fun Y => ?_⟩
    obtain ⟨k, hk⟩ := B.property.1.2 Y.as
    exact ⟨k, Quotient.ext hk⟩,
    preservesFiniteCoproducts_of_isColimit _ fun n => by
      refine Cofan.IsColimit.mk _
        (fun s => R.functor.map (Cofan.IsColimit.desc (B.isColimitπ n)
          fun i => R.functor.preimage (s.inj i)))
        (fun s i => by
          change R.functor.map (B.π n i) ≫ _ = _
          rw [← Functor.map_comp, π_desc]
          simp)
        (fun s h' hh => ?_)
      rw [← R.functor.map_preimage h']
      refine (Quotient.functor_map_eq_iff _ _ _).2 fun n' m' hX hY => ?_
      cases B.ob_injective hX
      refine R.rel_of_π fun i => ?_
      have hi : R.functor.map (B.π _ i ≫ R.functor.preimage h') =
          R.functor.map (B.π _ i ≫ Cofan.IsColimit.desc (B.isColimitπ _)
            fun i => R.functor.preimage (s.inj i)) := by
        rw [π_desc, Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
        exact hh i
      simpa using (Quotient.functor_map_eq_iff _ _ _).1 hi 1 m' rfl hY⟩

/-- The map `η : B → B/R`. -/
def η : B ⟶ R.quotient := homMk R.functor rfl

theorem mapHom_η {n m : ℕ} (θ : B.ob n ⟶ B.ob m) : mapHom R.η θ = R.functor.map θ := by
  change (𝟙 _ ≫ R.functor.map θ ≫ 𝟙 _ : R.functor.obj (B.ob n) ⟶ R.functor.obj (B.ob m)) = _
  rw [Category.id_comp, Category.comp_id]

theorem identifies : Identifies R.rel R.η := fun n m θ θ' h => by
  rw [mapHom_η, mapHom_η]
  exact (R.functor_map_eq_iff θ θ').2 h

theorem identifies_iff {n m : ℕ} (θ θ' : B.ob n ⟶ B.ob m) :
    mapHom R.η θ = mapHom R.η θ' ↔ R.rel n m θ θ' := by
  rw [mapHom_η, mapHom_η]
  exact R.functor_map_eq_iff θ θ'

theorem lift_compat {D : Theory.{u}} (f : B ⟶ D) (hf : Identifies R.rel f) (X Y : B.C)
    (θ θ' : X ⟶ Y) (h : R.homRel θ θ') :
    f.hom.right.toFunctor.map θ = f.hom.right.toFunctor.map θ' := by
  obtain ⟨n, rfl⟩ := B.exists_ob X
  obtain ⟨m, rfl⟩ := B.exists_ob Y
  have := congrArg (fun k => eqToHom (map_ob f n) ≫ k ≫ eqToHom (map_ob f m).symm)
    (hf n m θ θ' ((R.homRel_iff θ θ').1 h))
  simpa [mapHom] using this

/-- The functor `B/R → D` of a map `f : B → D` that identifies the pairs of `R`. -/
abbrev liftFunctor {D : Theory.{u}} (f : B ⟶ D) (hf : Identifies R.rel f) : R.quotient.C ⥤ D.C :=
  CategoryTheory.Quotient.lift R.homRel f.hom.right.toFunctor (R.lift_compat f hf)

theorem functor_liftFunctor {D : Theory.{u}} (f : B ⟶ D) (hf : Identifies R.rel f) :
    R.functor ⋙ R.liftFunctor f hf = f.hom.right.toFunctor :=
  CategoryTheory.Quotient.lift_spec _ _ _

/-- The map `B/R → D` of a map `f : B → D` that identifies the pairs of `R`. -/
def lift {D : Theory.{u}} (f : B ⟶ D) (hf : Identifies R.rel f) : R.quotient ⟶ D :=
  homMk (R.liftFunctor f hf) (by
    change B.incl ⋙ R.functor ⋙ R.liftFunctor f hf = _
    rw [R.functor_liftFunctor]
    exact congrArg Cat.Hom.toFunctor (Under.w f.hom))

theorem η_lift {D : Theory.{u}} (f : B ⟶ D) (hf : Identifies R.rel f) : R.η ≫ R.lift f hf = f := by
  apply ObjectProperty.hom_ext
  apply Under.UnderMorphism.ext
  apply Cat.ext
  exact R.functor_liftFunctor f hf

theorem hom_ext_η {D : Theory.{u}} {g g' : R.quotient ⟶ D} (h : R.η ≫ g = R.η ≫ g') : g = g' := by
  apply ObjectProperty.hom_ext
  apply Under.UnderMorphism.ext
  apply Cat.ext
  have h' := congrArg (fun k => k.hom.right.toFunctor) h
  refine CategoryTheory.Quotient.lift_unique' R.homRel _ _ h'

end Congruence

/-- Page 69: the quotient `η : B → B/R` of a theory by a congruence: it identifies the pairs of
`R`, every map of theories that does factors through it uniquely, and it is full. -/
theorem Congruence.exists_quotient {B : Theory.{u}} (R : Congruence B) :
    ∃ (Q : Theory.{u}) (η : B ⟶ Q), Identifies R.rel η ∧
      (∀ (D : Theory.{u}) (f : B ⟶ D), Identifies R.rel f → ∃! g : Q ⟶ D, η ≫ g = f) ∧
      η.hom.right.toFunctor.Full :=
  ⟨R.quotient, R.η, R.identifies, fun _ f hf =>
    ⟨R.lift f hf, R.η_lift f hf, fun _ hg => R.hom_ext_η (hg.trans (R.η_lift f hf).symm)⟩,
    inferInstanceAs (CategoryTheory.Quotient.functor R.homRel).Full⟩

/-- The relation of Lemma 1.2 before closure: the pairs `⟨φf, φg⟩` for `φ` a map of `A`. -/
inductive Generated {A B : Theory.{u}} (f g : A ⟶ B) : ∀ n m : ℕ, (B.ob n ⟶ B.ob m) →
    (B.ob n ⟶ B.ob m) → Prop
  | image {n m : ℕ} (φ : A.ob n ⟶ A.ob m) : Generated f g n m (mapHom f φ) (mapHom g φ)
  | refl {n m : ℕ} (θ : B.ob n ⟶ B.ob m) : Generated f g n m θ θ
  | symm {n m : ℕ} {θ θ'} : Generated f g n m θ θ' → Generated f g n m θ' θ
  | trans {n m : ℕ} {θ θ' θ''} : Generated f g n m θ θ' → Generated f g n m θ' θ'' →
      Generated f g n m θ θ''
  | comp {n n' n'' : ℕ} {θ θ' φ φ'} : Generated f g n n' θ θ' → Generated f g n' n'' φ φ' →
      Generated f g n n'' (θ ≫ φ) (θ' ≫ φ')
  | tuple {n m : ℕ} {θ θ' : Fin n → B.Operation m} : (∀ i, Generated f g 1 m (θ i) (θ' i)) →
      Generated f g n m (B.tuple θ) (B.tuple θ')

/-- Lemma 1.2: the relation `R` generated by the pairs `⟨φf, φg⟩` is a congruence relation. -/
def generatedCongruence {A B : Theory.{u}} (f g : A ⟶ B) : Congruence B where
  rel := Generated f g
  comp := Generated.comp
  tuple := Generated.tuple
  equivalence _ _ := ⟨Generated.refl, Generated.symm, Generated.trans⟩

/-- A map that coequalizes `f` and `g` identifies the pairs of Lemma 1.2. -/
theorem generated_identifies {A B D : Theory.{u}} {f g : A ⟶ B} (h : B ⟶ D)
    (w : f ≫ h = g ≫ h) : Identifies (Generated f g) h := by
  intro n m θ θ' hθ
  induction hθ with
  | image φ => rw [← mapHom_comp, ← mapHom_comp, w]
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ ih ih' => rw [mapHom_comp_hom, mapHom_comp_hom, ih, ih']
  | tuple _ ih => rw [mapHom_tuple, mapHom_tuple]; exact congrArg _ (funext ih)

/-- Lemma 1.2, continued: the quotient map `η : B → B/R` by the congruence `R` the pairs generate
is the coequalizer of `f` and `g`, and it identifies exactly the pairs of `R`. -/
theorem generated_coequalizer {A B : Theory.{u}} (f g : A ⟶ B) :
    ∃ (Q : Theory.{u}) (η : B ⟶ Q) (w : f ≫ η = g ≫ η),
      Nonempty (IsColimit (Cofork.ofπ η w)) ∧
      ∀ n m θ θ', Generated f g n m θ θ' ↔ mapHom η θ = mapHom η θ' := by
  let R := generatedCongruence f g
  have w : f ≫ R.η = g ≫ R.η := hom_ext' fun θ => by
    rw [mapHom_comp, mapHom_comp]
    exact R.identifies _ _ _ _ (Generated.image θ)
  refine ⟨R.quotient, R.η, w, ⟨Cofork.IsColimit.ofExistsUnique fun s => ?_⟩,
    fun n m θ θ' => (R.identifies_iff θ θ').symm⟩
  have hs := generated_identifies s.π s.condition
  exact ⟨R.lift s.π hs, R.η_lift s.π hs,
    fun k hk => R.hom_ext_η (hk.trans (R.η_lift s.π hs).symm)⟩


end Theory

end DisCoLean.FunctorialSemantics

end
