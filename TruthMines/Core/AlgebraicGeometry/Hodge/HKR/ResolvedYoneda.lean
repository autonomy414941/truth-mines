module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.CategoryTheory.Abelian.Projective.Ext

/-!
# Computing derived Yoneda products on a projective resolution

A closed shifted endomorphism gives a genuine derived extension class
after augmentation. Left composition with it is computed on projective
cocycles by the corresponding component of the endomorphism. An exact
adjunction whose two objects are related by a pair of adjoint isomorphisms
transports this endomorphism product and unit.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex HomComplex

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedYoneda

universe u v w

variable {C : Type u} [Category.{v} C]

/-- Equal projective cocycles define the same native Ext class. -/
theorem extMk_congr {C : Type*} [Category C] [Abelian C] [HasExt C]
    {X Y : C} (Q : ProjectiveResolution X) {n : ℕ}
    {x y : Q.complex.X n ⟶ Y} (hx : Q.complex.d (n + 1) n ≫ x = 0)
    (hy : Q.complex.d (n + 1) n ≫ y = 0) (h : x = y) :
    Q.extMk x (n + 1) rfl hx = Q.extMk y (n + 1) rfl hy := by
  subst y
  rfl

section Shift

variable [HasShift C ℤ]

/-- Transport a shifted morphism along two ordinary isomorphisms. -/
@[expose] def shiftedTransport {X Y X' Y' : C} (eX : X ≅ X') (eY : Y ≅ Y')
    {n : ℤ} (f : ShiftedHom X Y n) : ShiftedHom X' Y' n :=
  eX.inv ≫ f ≫ eY.hom⟦n⟧'

/-- Transport along endpoint isomorphisms respects the graded composition
of shifted morphisms in diagrammatic order. -/
theorem shiftedTransport_comp {X Y Z X' Y' Z' : C}
    (eX : X ≅ X') (eY : Y ≅ Y') (eZ : Z ≅ Z') {a b c : ℤ}
    (f : ShiftedHom X Y a) (g : ShiftedHom Y Z b) (h : b + a = c) :
    (shiftedTransport eX eY f).comp (shiftedTransport eY eZ g) h =
      shiftedTransport eX eZ (f.comp g h) := by
  simp only [shiftedTransport, ShiftedHom.comp, Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, (shiftFunctor C a).map_id Y, Category.id_comp]
  have ht := (shiftFunctorAdd' C b a c h).inv.naturality eZ.hom
  simp only [Functor.comp_map] at ht
  rw [ht]

end Shift

section Components

variable [Abelian C] {K L T : CochainComplex C ℤ}

/-- The morphism represented by an endococycle has the indicated component. -/
theorem cocycleToShift_f {n : ℤ} (x : Cocycle K L n) (p : ℤ) :
    (Cocycle.equivHomShift.symm x).f p = (x : Cochain K L n).v p (p + n) rfl := by
  change ((x : Cochain K L n).rightShift n 0 (zero_add n)).v p p (add_zero p) = _
  simp only [Cochain.rightShift_v _ _ _ _ _ _ (add_zero p) _ rfl,
    CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_inv, Category.comp_id]

private theorem cocycleOfShift_v {n : ℤ} (f : ShiftedHom K L n) (p q : ℤ) (h : p + n = q) :
    (Cocycle.equivHomShift f : Cochain K L n).v p q h =
      f.f p ≫ (L.XIsoOfEq h).hom := by
  change ((Cochain.ofHom f).rightUnshift n (zero_add n)).v p q h = _
  rw [Cochain.rightUnshift_v _ _ _ _ _ _ p (add_zero p), Cochain.ofHom_v]
  rfl

/-- Components of shifting and composing two cocycles. -/
private theorem shiftedComposition_v {a b c : ℤ} (x : Cocycle K L a) (y : Cocycle L T b)
    (h : b + a = c) (p q r : ℤ) (hp : p + a = q) (hq : q + b = r) :
    ((Cocycle.equivHomShift (ShiftedHom.comp (Cocycle.equivHomShift.symm x)
        (Cocycle.equivHomShift.symm y) h) : Cocycle K T c) : Cochain K T c).v p r (by omega) =
    (x : Cochain K L a).v p q hp ≫ (y : Cochain L T b).v q r hq := by
  subst q r
  rw [cocycleOfShift_v, ShiftedHom.comp]
  simp only [HomologicalComplex.comp_f, CochainComplex.shiftFunctor_map_f',
    CochainComplex.shiftFunctorAdd'_inv_app_f', cocycleToShift_f]
  simp [HomologicalComplex.XIsoOfEq, Category.assoc]

end Components

section Resolution

open DerivedCategory

variable [Abelian C] [HasExt.{w} C] {X : C} (P : ProjectiveResolution X)

/-- The native Ext class of a resolution cocycle into the coefficient single. -/
private def nativeCocycleClass {Y : C} {n : ℕ}
    (x : Cocycle P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) n) : Ext X Y n :=
  P.extEquivCohomologyClass.symm (.mk x)

/-- The Ext class of a closed shifted endomorphism of a projective resolution,
via its genuine augmentation. -/
def nativeClass {n : ℕ} (x : Cocycle P.cochainComplex P.cochainComplex n) : Ext X X n :=
  nativeCocycleClass P (x.postcomp P.π')

/-- The actual derived isomorphism induced by the augmentation. -/
@[expose] def resolutionIso [HasDerivedCategory C] :
    Q.obj P.cochainComplex ≅ (DerivedCategory.singleFunctor C 0).obj X :=
  asIso (Q.map P.π') ≪≫ (DerivedCategory.singleFunctorIsoCompQ C 0).symm.app X

private theorem nativeCocycleClass_hom [HasDerivedCategory C] {Y : C} {n : ℕ}
    (x : Cocycle P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) n) :
    (nativeCocycleClass P x).hom =
      shiftedTransport (resolutionIso P) ((DerivedCategory.singleFunctorIsoCompQ C 0).symm.app Y)
        (ShiftedHom.map (Cocycle.equivHomShift.symm x) Q) := by
  rw [nativeCocycleClass, P.extEquivCohomologyClass_symm_mk_hom]
  rw [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
  rfl

/-- A closed endomorphism represents its own shifted derived map
transported through the augmentation isomorphism. -/
theorem nativeClass_hom [HasDerivedCategory C] {n : ℕ}
    (x : Cocycle P.cochainComplex P.cochainComplex n) :
    (nativeClass P x).hom =
      shiftedTransport (resolutionIso P) (resolutionIso P)
        (ShiftedHom.map (Cocycle.equivHomShift.symm x) Q) := by
  rw [nativeClass, nativeCocycleClass_hom, Cocycle.equivHomShift_symm_postcomp,
    ← ShiftedHom.comp_mk₀ _ 0 rfl, ShiftedHom.map_comp, ShiftedHom.map_mk₀]
  simp only [shiftedTransport, resolutionIso, ShiftedHom.comp_mk₀,
    Iso.trans_inv, Iso.trans_hom, asIso_inv, asIso_hom, Functor.map_comp, Category.assoc]

private theorem nativeClass_comp_cocycle {Y : C} {a b c : ℕ}
    (x : Cocycle P.cochainComplex P.cochainComplex a)
    (y : Cocycle P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) b) (h : a + b = c) :
    (nativeClass P x).comp (nativeCocycleClass P y) h =
      nativeCocycleClass P (Cocycle.equivHomShift
        (ShiftedHom.comp (Cocycle.equivHomShift.symm x) (Cocycle.equivHomShift.symm y)
          (show (b : ℤ) + (a : ℤ) = (c : ℤ) by omega))) := by
  let := HasDerivedCategory.standard C
  apply Ext.ext
  rw [Ext.comp_hom, nativeClass_hom, nativeCocycleClass_hom, nativeCocycleClass_hom,
    AddEquiv.symm_apply_apply, ShiftedHom.map_comp, shiftedTransport_comp]

private def representative (Y : C) (n : ℕ) (f : P.complex.X n ⟶ Y)
    (hf : P.complex.d (n + 1) n ≫ f = 0) :
    Cocycle P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) n :=
  Cocycle.toSingleMk ((P.cochainComplexXIso (-n) n rfl).hom ≫ f) (by simp)
    (-((n + 1 : ℕ) : ℤ)) (by omega)
    (by rw [P.cochainComplex_d _ _ (n + 1) n rfl rfl]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, hf, Limits.comp_zero])

set_option backward.isDefEq.respectTransparency false in
/-- Composition with a closed shifted endomorphism computes on a projective
cocycle by its component in the relevant source degree. -/
theorem nativeClass_comp_extMk {Y : C} {a b c : ℕ}
    (x : Cocycle P.cochainComplex P.cochainComplex a) (f : P.complex.X b ⟶ Y)
    (s : P.complex.X c ⟶ P.complex.X b) (h : a + b = c)
    (hx : (x : Cochain P.cochainComplex P.cochainComplex a).v
        (-(c : ℤ)) (-(b : ℤ)) (by omega) =
      (P.cochainComplexXIso (-c) c rfl).hom ≫ s ≫ (P.cochainComplexXIso (-b) b rfl).inv)
    (hf : P.complex.d (b + 1) b ≫ f = 0) (hsf : P.complex.d (c + 1) c ≫ s ≫ f = 0) :
    (nativeClass P x).comp (P.extMk f (b + 1) rfl hf) h =
      P.extMk (s ≫ f) (c + 1) rfl hsf := by
  change (nativeClass P x).comp (nativeCocycleClass P (representative P Y b f hf)) h =
    nativeCocycleClass P (representative P Y c (s ≫ f) hsf)
  rw [nativeClass_comp_cocycle]
  congr 1
  ext : 1
  apply (Cochain.toSingleEquiv (p := -(c : ℤ)) (q := 0) (by omega)).injective
  let Z := (CochainComplex.singleFunctor C 0).obj Y
  let t := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Y
  let y := representative P Y b f hf
  let z : Cocycle P.cochainComplex Z (c : ℤ) :=
    Cocycle.equivHomShift (ShiftedHom.comp (Cocycle.equivHomShift.symm x)
      (Cocycle.equivHomShift.symm y) (by omega))
  change (z : Cochain P.cochainComplex Z (c : ℤ)).v (-(c : ℤ)) 0 (by omega) ≫ t.hom =
    (representative P Y c (s ≫ f) hsf : Cochain P.cochainComplex Z (c : ℤ)).v
      (-(c : ℤ)) 0 (by omega) ≫ t.hom
  dsimp only [z]
  rw [shiftedComposition_v x y (by omega)
    (-(c : ℤ)) (-(b : ℤ)) 0 (by omega) (by omega), hx]
  simp only [y, representative, Cocycle.toSingleMk_coe, Cochain.toSingleMk_v,
    Category.assoc, Iso.inv_hom_id_assoc]


set_option backward.isDefEq.respectTransparency false in
/-- Computing the augmented class of a shifted endomorphism using its
component into degree zero. -/
theorem nativeClass_eq_extMk {n : ℕ} (x : Cocycle P.cochainComplex P.cochainComplex n)
    (s : P.complex.X n ⟶ P.complex.X 0) (f : P.complex.X n ⟶ X)
    (hx : (x : Cochain P.cochainComplex P.cochainComplex n).v (-(n : ℤ)) 0 (by omega) =
      (P.cochainComplexXIso (-n) n rfl).hom ≫ s ≫ (P.cochainComplexXIso 0 0 rfl).inv)
    (hs : s ≫ P.π.f 0 = f) (hf : P.complex.d (n + 1) n ≫ f = 0) :
    nativeClass P x = P.extMk f (n + 1) rfl hf := by
  change nativeCocycleClass P (x.postcomp P.π') = nativeCocycleClass P (representative P X n f hf)
  congr 1
  ext : 1
  apply (Cochain.toSingleEquiv (p := -(n : ℤ)) (q := 0) (by omega)).injective
  let Z := (CochainComplex.singleFunctor C 0).obj X
  let t := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X
  change ((x.postcomp P.π') : Cochain P.cochainComplex Z (n : ℤ)).v
      (-(n : ℤ)) 0 (by omega) ≫ t.hom =
    (representative P X n f hf : Cochain P.cochainComplex Z (n : ℤ)).v
      (-(n : ℤ)) 0 (by omega) ≫ t.hom
  simp only [Cocycle.postcomp_coe, Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
    hx, P.π'_f_zero, representative, Cocycle.toSingleMk_coe, Cochain.toSingleMk_v,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc s, hs]

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary identity chain map represents the native degree-zero unit. -/
theorem nativeClass_id :
    nativeClass P (Cocycle.ofHom (𝟙 P.cochainComplex)) = Ext.mk₀ (𝟙 X) := by
  let K := P.cochainComplex
  have hh : Cocycle.equivHomShift.symm (Cocycle.ofHom (𝟙 K)) =
      ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 K) := by
    apply HomologicalComplex.Hom.ext
    funext p
    rw [cocycleToShift_f]
    simp [ShiftedHom.mk₀, CategoryTheory.shiftFunctorZero',
      CochainComplex.shiftFunctorZero_inv_app_f, HomologicalComplex.XIsoOfEq, Cocycle.ofHom_coe,
      Cochain.ofHom, Cochain.ofHoms]
  let := HasDerivedCategory.standard C
  apply Ext.ext
  rw [nativeClass_hom]
  change shiftedTransport (resolutionIso P) (resolutionIso P)
      (ShiftedHom.map (Cocycle.equivHomShift.symm (Cocycle.ofHom (𝟙 K))) Q) = _
  rw [hh, ShiftedHom.map_mk₀, Q.map_id, Ext.mk₀_hom, (DerivedCategory.singleFunctor C 0).map_id]
  simp only [shiftedTransport, ShiftedHom.mk₀, Category.id_comp]
  rw [← NatTrans.naturality]
  change (resolutionIso P).inv ≫ (resolutionIso P).hom ≫ _ = _
  rw [Iso.inv_hom_id_assoc]
  rfl

end Resolution

section ExactAdjoint

open DerivedCategory

variable [Abelian C] [HasExt.{w} C] {X Y : C}

private def extConj (e : X ≅ Y) {n : ℕ} (x : Ext X X n) : Ext Y Y n :=
  (Ext.mk₀ e.inv).comp (x.comp (Ext.mk₀ e.hom) (add_zero n)) (zero_add n)

private theorem extConj_comp (e : X ≅ Y) {a b c : ℕ}
    (x : Ext X X a) (y : Ext X X b) (h : a + b = c) :
    extConj e (x.comp y h) = (extConj e x).comp (extConj e y) h := by
  let := HasDerivedCategory.standard C
  apply Ext.ext
  let e' := (DerivedCategory.singleFunctor C 0).mapIso e
  have hh := shiftedTransport_comp e' e' e' x.hom y.hom
    (show (b : ℤ) + (a : ℤ) = (c : ℤ) by omega)
  simpa only [extConj, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀,
    shiftedTransport, e', Functor.mapIso_hom, Functor.mapIso_inv] using hh.symm

variable {D : Type*} [Category D] [Abelian D] [HasExt D] {Z : D}
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Transport a self-Ext class in the direction of the left adjoint. -/
@[expose] def adjForward (adj : F ⊣ G) (e : F.obj X ≅ Z) (u : X ≅ G.obj Z)
    {n : ℕ} (x : Ext X X n) : Ext Z Z n :=
  (Ext.mk₀ e.inv).comp
    (adj.extEquiv.symm (x.comp (Ext.mk₀ u.hom) (add_zero n))) (zero_add n)

/-- Transport a self-Ext class back through the adjunction using the object
isomorphisms `e` and `u`. The mate condition for multiplicativity is
stated separately in `adjBack_comp`. -/
@[expose] def adjBack (adj : F ⊣ G) (e : F.obj X ≅ Z) (u : X ≅ G.obj Z)
    {n : ℕ} (z : Ext Z Z n) : Ext X X n :=
  (adj.extEquiv ((Ext.mk₀ e.hom).comp z (zero_add n))).comp (Ext.mk₀ u.inv) (add_zero n)

/-- The backward comparison is a left inverse to the forward comparison. -/
theorem adjBack_forward (adj : F ⊣ G) (e : F.obj X ≅ Z) (u : X ≅ G.obj Z)
    {n : ℕ} (x : Ext X X n) : adjBack adj e u (adjForward adj e u x) = x := by
  simp only [adjBack, adjForward, Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp,
    AddEquiv.apply_symm_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.comp_mk₀_id]

/-- The forward comparison is a left inverse to the backward comparison. -/
theorem adjForward_back (adj : F ⊣ G) (e : F.obj X ≅ Z) (u : X ≅ G.obj Z)
    {n : ℕ} (x : Ext Z Z n) : adjForward adj e u (adjBack adj e u x) = x := by
  simp only [adjForward, adjBack, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Iso.inv_hom_id, Ext.comp_mk₀_id, AddEquiv.symm_apply_apply, Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_id_comp]

/-- The exact-adjunction comparison on the native self-Ext groups, in the
direction of the left adjoint. -/
@[expose] def adjSelfExtEquiv (adj : F ⊣ G) (e : F.obj X ≅ Z) (u : X ≅ G.obj Z) (n : ℕ) :
    Ext X X n ≃ Ext Z Z n where
  toFun := adjForward adj e u
  invFun := adjBack adj e u
  left_inv := adjBack_forward adj e u
  right_inv := adjForward_back adj e u

@[simp]
theorem adjSelfExtEquiv_symm_apply (adj : F ⊣ G) (e : F.obj X ≅ Z) (u : X ≅ G.obj Z)
    (n : ℕ) (x : Ext Z Z n) :
    (adjSelfExtEquiv adj e u n).symm x = adjBack adj e u x := rfl

private theorem adjForward_eq_map (adj : F ⊣ G) (e : F.obj X ≅ Z) (u : X ≅ G.obj Z)
    (hu : adj.homEquiv X Z e.hom = u.hom) {n : ℕ} (x : Ext X X n) :
    adjForward adj e u x = extConj e (x.mapExactFunctor F) := by
  unfold adjForward extConj
  rw [adj.extEquiv_symm_naturality_left x (Ext.mk₀ u.hom) (add_zero n),
    adj.extEquiv_symm_mk₀, ← hu, Equiv.symm_apply_apply]

/-- Forward transport along the adjunction intertwines the class
mapped by the exact functor and the target diagonal class. -/
theorem adjSelfExtEquiv_intertwines (adj : F ⊣ G) (e : F.obj X ≅ Z) (u : X ≅ G.obj Z)
    (hu : adj.homEquiv X Z e.hom = u.hom) {n : ℕ} (x : Ext X X n) :
    (x.mapExactFunctor F).comp (Ext.mk₀ e.hom) (add_zero n) =
      (Ext.mk₀ e.hom).comp (adjSelfExtEquiv adj e u n x) (zero_add n) := by
  change _ = (Ext.mk₀ e.hom).comp (adjForward adj e u x) (zero_add n)
  rw [adjForward_eq_map adj e u hu]
  simp only [extConj, Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Ext.mk₀_id_comp]

/-- If the two isomorphisms are adjoint mates (`hu`), the exact adjunction
comparison preserves the native Yoneda product. -/
theorem adjBack_comp (adj : F ⊣ G) (e : F.obj X ≅ Z) (u : X ≅ G.obj Z)
    (hu : adj.homEquiv X Z e.hom = u.hom) {a b c : ℕ}
    (x : Ext Z Z a) (y : Ext Z Z b) (h : a + b = c) :
    adjBack adj e u (x.comp y h) = (adjBack adj e u x).comp (adjBack adj e u y) h := by
  have hinj {n : ℕ} : Function.Injective (adjForward adj e u (n := n)) :=
    (show Function.LeftInverse (adjBack adj e u) (adjForward adj e u) from adjBack_forward adj e u).injective
  have he {a b c : ℕ} (x : Ext X X a) (y : Ext X X b) (h : a + b = c) :
      adjForward adj e u (x.comp y h) = (adjForward adj e u x).comp (adjForward adj e u y) h := by
    simp only [adjForward_eq_map adj e u hu, Ext.mapExactFunctor_comp, extConj_comp]
  apply hinj
  rw [adjForward_back, he, adjForward_back, adjForward_back]

/-- The inverse comparison along the exact adjunction carries the unit to the unit. -/
theorem adjBack_unit (adj : F ⊣ G) (e : F.obj X ≅ Z) (u : X ≅ G.obj Z)
    (hu : adj.homEquiv X Z e.hom = u.hom) :
    adjBack adj e u (Ext.mk₀ (𝟙 Z)) = Ext.mk₀ (𝟙 X) := by
  simp only [adjBack, Ext.comp_mk₀_id, Adjunction.extEquiv_mk₀, hu,
    Ext.mk₀_comp_mk₀, Iso.hom_inv_id]

end ExactAdjoint

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedYoneda
