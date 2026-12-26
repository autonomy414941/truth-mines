module
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Group.TypeTags.Hom
public import TruthMines.Core.Geometry.EtaleMotives.EtaleGenericRingStalk
public import TruthMines.Core.Geometry.EtaleMotives.EtaleStalkExactness

/-! # EtaleCurveDivisorStalk

Normalized order of vanishing on fraction-field units and the cokernel at a geometric point. The generic fiber vanishes and the closed-point fiber is the lifted integer group.
-/

@[expose] public section
noncomputable section

section
open scoped nonZeroDivisors
open IsLocalRing
set_option maxHeartbeats 70000
namespace TruthMines.Core.Geometry.EtaleMotives.DvrUnitOrder
variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

def unitOrder : Additive Kˣ →+ ℤ :=
  (WithZero.unitsWithZeroEquiv.toMonoidHom.comp
    (Units.map (Ring.ordFrac R : K →*₀ WithZero (Multiplicative ℤ)).toMonoidHom)).toAdditiveLeft

theorem unitOrder_spec (u : Additive Kˣ) :
    (WithZero.exp (unitOrder R K u) : WithZero (Multiplicative ℤ)) = Ring.ordFrac R u.toMul.val := by
  change (↑(WithZero.unitsWithZeroEquiv
    (Units.map (Ring.ordFrac R : K →*₀ WithZero (Multiplicative ℤ)).toMonoidHom u.toMul)) :
      WithZero (Multiplicative ℤ)) = _
  rw [WithZero.coe_unitsWithZeroEquiv_eq_units_val]
  rfl

theorem unitOrder_uniformizer {π : R} (hπ : Irreducible π) :
    unitOrder R K (Additive.ofMul (Units.mk0 (algebraMap R K π)
      (map_ne_zero_iff _ (IsFractionRing.injective R K) |>.2 hπ.ne_zero))) = 1 := by
  apply (WithZero.exp_injective)
  rw [unitOrder_spec]
  exact Ring.ordFrac_irreducible (K:=K) hπ

theorem unitOrder_surjective : Function.Surjective (unitOrder R K) := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_prime R
  let u : Additive Kˣ := Additive.ofMul (Units.mk0 (algebraMap R K π)
    ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hπ.ne_zero))
  have hu : unitOrder R K u = 1 := unitOrder_uniformizer R K hπ.irreducible
  intro z
  exact ⟨z • u, by simp [hu]⟩

abbrev unitsMap : Additive Rˣ →+ Additive Kˣ :=
  (Units.map (algebraMap R K).toMonoidHom).toAdditive

theorem unitsMap_injective : Function.Injective (unitsMap R K) := by
  intro a b h
  apply congrArg Additive.ofMul
  apply Units.ext
  apply IsFractionRing.injective R K
  exact congrArg (fun c : Additive Kˣ => c.toMul.val) h

theorem unitOrder_kernel (u : Additive Kˣ) :
    unitOrder R K u = 0 ↔ ∃ a : Additive Rˣ, unitsMap R K a = u := by
  have h : unitOrder R K u = 0 ↔ Ring.ordFrac R u.toMul.val = 1 := by
    constructor
    · intro hx
      rw [← unitOrder_spec R K,hx]
      rfl
    · intro hx
      apply WithZero.exp_injective
      rw [unitOrder_spec,hx]
      rfl
  rw [h]
  constructor
  · intro hu
    have ht : u.toMul.val ∈ MonoidHom.mker (Ring.ordFrac R) := hu
    rw [Ring.mker_ordFrac_eq_isUnitSubmonoid (R:=R) (K:=K)] at ht
    obtain ⟨a,ha,he⟩ := ht
    obtain ⟨v,hv⟩ := (show IsUnit a from ha)
    refine ⟨Additive.ofMul v,congrArg Additive.ofMul (Units.ext ?_)⟩
    change algebraMap R K v.val = u.toMul.val
    rw [hv]
    exact he
  · rintro ⟨a,rfl⟩
    exact Ring.ordFrac_of_isUnit (K:=K) a.toMul.isUnit
end TruthMines.Core.Geometry.EtaleMotives.DvrUnitOrder
end

section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open GrothendieckTopology IsLocalRing TopologicalSpace Order
open scoped nonZeroDivisors ZeroObject
open TruthMines.Core.Geometry.EtaleMotives
open TruthMines.Core.Geometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.Geometry.EtaleMotives.EtaleStructureSheaf
open TruthMines.Core.Geometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.Geometry.EtaleMotives.GeometricStrictHenselization
open TruthMines.Core.Geometry.EtaleMotives.AffineRingPushforward TruthMines.Core.Geometry.EtaleMotives.CurveGenericStalk TruthMines.Core.Geometry.EtaleMotives.EtaleUnitStalk TruthMines.Core.Geometry.EtaleMotives.DvrUnitOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 150000
universe u
namespace TruthMines.Core.Geometry.EtaleMotives.CurveDivisorStalk
variable {X Y : Scheme.{u}} (f : Y ⟶ X)
abbrev gmPush := (etaleDirectImage (C:=Ab.{u}) f).obj (gmSheaf Y)

def gmToPush : gmSheaf X ⟶ gmPush f :=
  ⟨Functor.whiskerRight (ringPullUnit f) TruthMines.Core.Geometry.EtaleMotives.unitsAbFunctor⟩

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
theorem unitsStalkEval_natural {P Q : X.Etaleᵒᵖ ⥤ CommRingCat.{u}} (α : P ⟶ Q) :
    (Φ s).presheafFiber.map (Functor.whiskerRight α TruthMines.Core.Geometry.EtaleMotives.unitsAbFunctor) ≫ unitsStalkEval s Q =
      unitsStalkEval s P ≫ TruthMines.Core.Geometry.EtaleMotives.unitsAbFunctor.map ((Φ s).presheafFiber.map α) := by
  apply (Φ s).presheafFiber_hom_ext
  intro V v
  rw [← Category.assoc,Point.toPresheafFiber_naturality,Category.assoc,unitsStalkEval_germ,
    ← Category.assoc,unitsStalkEval_germ]
  change TruthMines.Core.Geometry.EtaleMotives.unitsAbFunctor.map (α.app (op V)) ≫ TruthMines.Core.Geometry.EtaleMotives.unitsAbFunctor.map ((Φ s).toPresheafFiber V v Q) =
    TruthMines.Core.Geometry.EtaleMotives.unitsAbFunctor.map ((Φ s).toPresheafFiber V v P) ≫ TruthMines.Core.Geometry.EtaleMotives.unitsAbFunctor.map ((Φ s).presheafFiber.map α)
  rw [← Functor.map_comp,← Functor.map_comp,Point.toPresheafFiber_naturality]

abbrev fiber := (Φ s).sheafFiber (A:=Ab.{u})
abbrev gmFiberIso : (fiber s).obj (gmSheaf X) ≅ AddCommGrpCat.of (Additive (germRing s)ˣ) :=
  unitsStalkIso s (structurePresheaf X)
abbrev pushGmFiberIso : (fiber s).obj (gmPush f) ≅ AddCommGrpCat.of (Additive (pushedRingStalk f s)ˣ) :=
  unitsStalkIso s (pullRing f)
abbrev unitsPullMap := TruthMines.Core.Geometry.EtaleMotives.unitsAbFunctor.map (germPullMap f s)

theorem gmFiberIso_natural :
    (fiber s).map (gmToPush f) ≫ (pushGmFiberIso f s).hom =
      (gmFiberIso s).hom ≫ unitsPullMap f s :=
  unitsStalkEval_natural s (ringPullUnit f)

section Curve
variable (X) [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
abbrev genericGm := gmPush (genericInclusion X)
abbrev gmToGeneric := gmToPush (genericInclusion X)
abbrev quotientDivisor := cokernel (gmToGeneric X)
abbrev quotientπ := cokernel.π (gmToGeneric X)
variable {X}
variable (hd : krullDim X = 1) (hreg : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))

def quotientFiberIso :
    (fiber s).obj (quotientDivisor X) ≅ cokernel (unitsPullMap (genericInclusion X) s) :=
  PreservesCokernel.iso (fiber s) (gmToGeneric X) ≪≫
    cokernel.mapIso _ _ (gmFiberIso s) (pushGmFiberIso (genericInclusion X) s)
      (gmFiberIso_natural (genericInclusion X) s)

theorem quotientFiberIso_π :
    (fiber s).map (quotientπ X) ≫ (quotientFiberIso s).hom =
      (pushGmFiberIso (genericInclusion X) s).hom ≫
        cokernel.π (unitsPullMap (genericInclusion X) s) := by
  simp [quotientFiberIso]

include hd hreg in
theorem unitsPull_injective :
    Function.Injective (unitsPullMap (genericInclusion X) s) := by
  letI : IsDomain (germRing s) := geometricGermDomain s hd hreg
  letI : Algebra (germRing s) (pushedRingStalk (genericInclusion X) s) :=
    (germPullMap (genericInclusion X) s).hom.toAlgebra
  letI : IsFractionRing (germRing s) (pushedRingStalk (genericInclusion X) s) :=
    genericPushedRingFraction s hd hreg
  intro a b hab
  apply congrArg Additive.ofMul
  apply Units.ext
  apply IsFractionRing.injective (germRing s) (pushedRingStalk (genericInclusion X) s)
  exact congrArg (fun u : Additive (pushedRingStalk (genericInclusion X) s)ˣ => u.toMul.val) hab

include hd hreg in
theorem mono_gmToGeneric : Mono (gmToGeneric X) := by
  rw [((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectMonomorphisms Ab.{u}).mono_iff]
  rintro ⟨Φ',⟨p⟩⟩
  let z := (Scheme.SpecToEquivOfField (SeparableClosure (X.residueField p)) X).symm
    ⟨p, CommRingCat.ofHom (algebraMap (X.residueField p) _)⟩
  change Mono ((fiber z).map (gmToGeneric X))
  haveI : Mono (unitsPullMap (genericInclusion X) z) :=
    (AddCommGrpCat.mono_iff_injective _).2 (unitsPull_injective z hd hreg)
  haveI : Mono ((gmFiberIso z).hom ≫ unitsPullMap (genericInclusion X) z) := inferInstance
  rw [← gmFiberIso_natural] at this
  exact mono_of_mono _ (pushGmFiberIso (genericInclusion X) z).hom

include hd hreg in
theorem genericFiberZero (hx : underlyingPoint s = genericPoint X) :
    IsZero ((fiber s).obj (quotientDivisor X)) := by
  letI : Field (germRing s) := (TruthMines.Core.Geometry.EtaleMotives.CurveGeometricGerm.geometricGermField s (by
    change IsField (X.presheaf.stalk (underlyingPoint s))
    rw [hx]
    exact TruthMines.Core.Geometry.EtaleMotives.RegularCurve.stalk_generic_field (X:=X))).toField
  letI : Algebra (germRing s) (pushedRingStalk (genericInclusion X) s) :=
    (germPullMap (genericInclusion X) s).hom.toAlgebra
  letI : IsFractionRing (germRing s) (pushedRingStalk (genericInclusion X) s) :=
    genericPushedRingFraction s hd hreg
  have hbij : Function.Bijective (germPullMap (genericInclusion X) s) :=
    (IsFractionRing.self_iff_bijective _).1 inferInstance
  haveI : IsIso (germPullMap (genericInclusion X) s) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hbij
  letI : Epi (unitsPullMap (genericInclusion X) s) := inferInstance
  exact (IsZero.of_iso (isZero_cokernel_of_epi (unitsPullMap (genericInclusion X) s)) (quotientFiberIso s))

theorem geometricDvrAtClosed (hx : underlyingPoint s ≠ genericPoint X) :
    @IsDiscreteValuationRing (germRing s) _ (geometricGermDomain s hd hreg) :=
  (TruthMines.Core.Geometry.EtaleMotives.CurveGeometricGerm.geometricGermDvr s (TruthMines.Core.Geometry.EtaleMotives.RegularCurve.stalk_dvr hd hreg hx)).choose_spec

section Valuation
variable (hx : underlyingPoint s ≠ genericPoint X)
include hd hreg hx in
def valuationDvrUnits :
    AddCommGrpCat.of (Additive (pushedRingStalk (genericInclusion X) s)ˣ) ⟶ AddCommGrpCat.of (ULift.{u} ℤ) := by
  letI : IsDomain (germRing s) := geometricGermDomain s hd hreg
  letI : IsDiscreteValuationRing (germRing s) := geometricDvrAtClosed s hd hreg hx
  letI : Algebra (germRing s) (pushedRingStalk (genericInclusion X) s) :=
    (germPullMap (genericInclusion X) s).hom.toAlgebra
  letI : IsFractionRing (germRing s) (pushedRingStalk (genericInclusion X) s) :=
    genericPushedRingFraction s hd hreg
  letI : Field (pushedRingStalk (genericInclusion X) s) :=
    IsFractionRing.toField (germRing s)
  exact AddCommGrpCat.ofHom ((AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ).symm.toAddMonoidHom.comp
    (unitOrder (germRing s) (pushedRingStalk (genericInclusion X) s)))

theorem valuationDvrUnits_surj : Function.Surjective (valuationDvrUnits s hd hreg hx) := by
  letI : IsDomain (germRing s) := geometricGermDomain s hd hreg
  letI : IsDiscreteValuationRing (germRing s) := geometricDvrAtClosed s hd hreg hx
  letI : Algebra (germRing s) (pushedRingStalk (genericInclusion X) s) :=
    (germPullMap (genericInclusion X) s).hom.toAlgebra
  letI : IsFractionRing (germRing s) (pushedRingStalk (genericInclusion X) s) :=
    genericPushedRingFraction s hd hreg
  letI : Field (pushedRingStalk (genericInclusion X) s) :=
    IsFractionRing.toField (germRing s)
  exact (AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ).symm.surjective.comp
    (unitOrder_surjective (germRing s) (pushedRingStalk (genericInclusion X) s))

theorem valuationDvrUnits_kernel (u : Additive (pushedRingStalk (genericInclusion X) s)ˣ) :
    valuationDvrUnits s hd hreg hx u = 0 ↔
      ∃ a : Additive (germRing s)ˣ, unitsPullMap (genericInclusion X) s a = u := by
  letI : IsDomain (germRing s) := geometricGermDomain s hd hreg
  letI : IsDiscreteValuationRing (germRing s) := geometricDvrAtClosed s hd hreg hx
  letI : Algebra (germRing s) (pushedRingStalk (genericInclusion X) s) :=
    (germPullMap (genericInclusion X) s).hom.toAlgebra
  letI : IsFractionRing (germRing s) (pushedRingStalk (genericInclusion X) s) :=
    genericPushedRingFraction s hd hreg
  letI : Field (pushedRingStalk (genericInclusion X) s) :=
    IsFractionRing.toField (germRing s)
  change ULift.up (unitOrder (germRing s) (pushedRingStalk (genericInclusion X) s) u) = ULift.up 0 ↔ _
  rw [ULift.up.injEq]
  exact unitOrder_kernel (germRing s) (pushedRingStalk (genericInclusion X) s) u

theorem valuationDvrUnits_uniformizer (r : germRing s) (hr : Irreducible r)
    (u : Additive (pushedRingStalk (genericInclusion X) s)ˣ)
    (hu : u.toMul.val = germPullMap (genericInclusion X) s r) :
    valuationDvrUnits s hd hreg hx u = 1 := by
  letI : IsDomain (germRing s) := geometricGermDomain s hd hreg
  letI : IsDiscreteValuationRing (germRing s) := geometricDvrAtClosed s hd hreg hx
  letI : Algebra (germRing s) (pushedRingStalk (genericInclusion X) s) :=
    (germPullMap (genericInclusion X) s).hom.toAlgebra
  letI : IsFractionRing (germRing s) (pushedRingStalk (genericInclusion X) s) :=
    genericPushedRingFraction s hd hreg
  letI : Field (pushedRingStalk (genericInclusion X) s) :=
    IsFractionRing.toField (germRing s)
  apply ULift.ext
  apply WithZero.exp_injective
  change WithZero.exp (unitOrder (germRing s) (pushedRingStalk (genericInclusion X) s) u) = _
  rw [unitOrder_spec,hu]
  exact Ring.ordFrac_irreducible hr

theorem valuationDvrUnits_zero : unitsPullMap (genericInclusion X) s ≫ valuationDvrUnits s hd hreg hx = 0 := by
  apply ConcreteCategory.hom_ext
  intro u
  change valuationDvrUnits s hd hreg hx (unitsPullMap (genericInclusion X) s u) = 0
  exact (valuationDvrUnits_kernel s hd hreg hx _).2 ⟨u,rfl⟩

def valuationQuotient :
    cokernel (unitsPullMap (genericInclusion X) s) ⟶ AddCommGrpCat.of (ULift.{u} ℤ) :=
  cokernel.desc _ (valuationDvrUnits s hd hreg hx) (valuationDvrUnits_zero s hd hreg hx)

theorem valuationQuotient_π :
    cokernel.π (unitsPullMap (genericInclusion X) s) ≫ valuationQuotient s hd hreg hx =
      valuationDvrUnits s hd hreg hx := cokernel.π_desc _ _ _

instance valuationQuotient_isIso : IsIso (valuationQuotient s hd hreg hx) := by
  let q := cokernel.π (unitsPullMap (genericInclusion X) s)
  have H := valuationQuotient_π s hd hreg hx
  haveI : Epi (valuationQuotient s hd hreg hx) := by
    apply (AddCommGrpCat.epi_iff_surjective _).2
    intro z
    obtain ⟨u,hu⟩ := valuationDvrUnits_surj s hd hreg hx z
    refine ⟨q u,?_⟩
    exact (ConcreteCategory.congr_hom H u).trans hu
  haveI : Mono (valuationQuotient s hd hreg hx) := by
    apply (AddCommGrpCat.mono_iff_injective _).2
    apply (injective_iff_map_eq_zero _).2
    intro z hz
    obtain ⟨u,hu⟩ := (AddCommGrpCat.epi_iff_surjective q).mp inferInstance z
    have hh := ConcreteCategory.congr_hom H u
    change valuationQuotient s hd hreg hx (q u) = valuationDvrUnits s hd hreg hx u at hh
    rw [hu,hz] at hh
    obtain ⟨a,ha⟩ := (valuationDvrUnits_kernel s hd hreg hx u).1 hh.symm
    rw [← hu,← ha]
    exact ConcreteCategory.congr_hom (cokernel.condition (unitsPullMap (genericInclusion X) s)) a
  exact isIso_of_mono_of_epi _

def divisorFiberOrder :
    (fiber s).obj (quotientDivisor X) ≅ AddCommGrpCat.of (ULift.{u} ℤ) :=
  quotientFiberIso s ≪≫ asIso (valuationQuotient s hd hreg hx)

theorem divisorFiberOrder_π :
    (fiber s).map (quotientπ X) ≫ (divisorFiberOrder s hd hreg hx).hom =
      (pushGmFiberIso (genericInclusion X) s).hom ≫ valuationDvrUnits s hd hreg hx := by
  change (fiber s).map (quotientπ X) ≫ (quotientFiberIso s).hom ≫ valuationQuotient s hd hreg hx =
    (pushGmFiberIso (genericInclusion X) s).hom ≫ valuationDvrUnits s hd hreg hx
  rw [← Category.assoc,quotientFiberIso_π,Category.assoc,valuationQuotient_π]

end Valuation
end Curve
end TruthMines.Core.Geometry.EtaleMotives.CurveDivisorStalk
end
