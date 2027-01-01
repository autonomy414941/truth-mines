module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.DiscreteTameSymbol
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Group.TypeTags.Hom
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleGenericRingStalk
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStalkExactness

/-! # EtaleCurveDivisorStalk

Normalized order of vanishing on fraction-field units and the cokernel at a geometric point. The generic fiber vanishes and the closed-point fiber is the lifted integer group.
-/

@[expose] public section
noncomputable section

section
open scoped nonZeroDivisors
open IsLocalRing
set_option maxHeartbeats 70000
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.DvrUnitOrder
variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

def unitOrder : Additive Kˣ →+ ℤ where
  toFun u := DiscreteTame.order R u.toMul
  map_zero' := DiscreteTame.order_one R
  map_add' u v := DiscreteTame.order_mul R u.toMul v.toMul

theorem unitOrder_spec (u : Additive Kˣ) :
    (WithZero.exp (unitOrder R K u) : WithZero (Multiplicative ℤ)) = Ring.ordFrac R u.toMul.val := by
  exact WithZero.exp_log ((map_ne_zero (Ring.ordFrac (K := K) R)).mpr u.toMul.ne_zero)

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

theorem unitOrder_kernel (u : Additive Kˣ) :
    unitOrder R K u = 0 ↔ ∃ a : Additive Rˣ, unitsMap R K a = u := by
  constructor
  · intro hu
    obtain ⟨a,ha⟩ := DiscreteTame.exists_unit R u.toMul hu
    exact ⟨Additive.ofMul a,congrArg Additive.ofMul ha⟩
  · rintro ⟨a,rfl⟩
    exact DiscreteTame.order_of_unit R a.toMul
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.DvrUnitOrder
end

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open GrothendieckTopology IsLocalRing TopologicalSpace Order
open scoped nonZeroDivisors ZeroObject
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureSheaf
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricStrictHenselization
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineRingPushforward TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGenericStalk TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleUnitStalk TruthMines.Core.AlgebraicGeometry.EtaleMotives.DvrUnitOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 150000
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveDivisorStalk
variable {X Y : Scheme.{u}} (f : Y ⟶ X)
abbrev gmPush := (etaleDirectImage (C:=Ab.{u}) f).obj (gmSheaf Y)

def gmToPush : gmSheaf X ⟶ gmPush f :=
  ⟨Functor.whiskerRight (ringPullUnit f) TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor⟩

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
theorem unitsStalkEval_natural {P Q : X.Etaleᵒᵖ ⥤ CommRingCat.{u}} (α : P ⟶ Q) :
    (Φ s).presheafFiber.map (Functor.whiskerRight α TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor) ≫ unitsStalkEval s Q =
      unitsStalkEval s P ≫ TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor.map ((Φ s).presheafFiber.map α) := by
  apply (Φ s).presheafFiber_hom_ext
  intro V v
  rw [← Category.assoc,Point.toPresheafFiber_naturality,Category.assoc,unitsStalkEval_germ,
    ← Category.assoc,unitsStalkEval_germ]
  change TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor.map (α.app (op V)) ≫ TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor.map ((Φ s).toPresheafFiber V v Q) =
    TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor.map ((Φ s).toPresheafFiber V v P) ≫ TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor.map ((Φ s).presheafFiber.map α)
  rw [← Functor.map_comp,← Functor.map_comp,Point.toPresheafFiber_naturality]

abbrev fiber := (Φ s).sheafFiber (A:=Ab.{u})
abbrev gmFiberIso : (fiber s).obj (gmSheaf X) ≅ AddCommGrpCat.of (Additive (germRing s)ˣ) :=
  unitsStalkIso s (structurePresheaf X)
abbrev pushGmFiberIso : (fiber s).obj (gmPush f) ≅ AddCommGrpCat.of (Additive (pushedRingStalk f s)ˣ) :=
  unitsStalkIso s (pullRing f)
abbrev unitsPullMap := TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor.map (germPullMap f s)

theorem gmFiberIso_natural :
    (fiber s).map (gmToPush f) ≫ (pushGmFiberIso f s).hom =
      (gmFiberIso s).hom ≫ unitsPullMap f s :=
  unitsStalkEval_natural s (ringPullUnit f)

section Curve
variable (X) [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
abbrev genericGm := gmPush (ChowPush.genericMap X)
abbrev gmToGeneric := gmToPush (ChowPush.genericMap X)
abbrev quotientDivisor := cokernel (gmToGeneric X)
abbrev quotientπ := cokernel.π (gmToGeneric X)
variable {X}
variable (hd : krullDim X = 1) (hreg : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))

def quotientFiberIso :
    (fiber s).obj (quotientDivisor X) ≅ cokernel (unitsPullMap (ChowPush.genericMap X) s) :=
  PreservesCokernel.iso (fiber s) (gmToGeneric X) ≪≫
    cokernel.mapIso _ _ (gmFiberIso s) (pushGmFiberIso (ChowPush.genericMap X) s)
      (gmFiberIso_natural (ChowPush.genericMap X) s)

theorem quotientFiberIso_π :
    (fiber s).map (quotientπ X) ≫ (quotientFiberIso s).hom =
      (pushGmFiberIso (ChowPush.genericMap X) s).hom ≫
        cokernel.π (unitsPullMap (ChowPush.genericMap X) s) := by
  simp [quotientFiberIso]

include hd hreg in
theorem unitsPull_injective :
    Function.Injective (unitsPullMap (ChowPush.genericMap X) s) := by
  letI : IsDomain (germRing s) := geometricGermDomain s hd hreg
  letI : Algebra (germRing s) (pushedRingStalk (ChowPush.genericMap X) s) :=
    (germPullMap (ChowPush.genericMap X) s).hom.toAlgebra
  letI : IsFractionRing (germRing s) (pushedRingStalk (ChowPush.genericMap X) s) :=
    genericPushedRingFraction s hd hreg
  intro a b hab
  apply congrArg Additive.ofMul
  apply Units.ext
  apply IsFractionRing.injective (germRing s) (pushedRingStalk (ChowPush.genericMap X) s)
  exact congrArg (fun u : Additive (pushedRingStalk (ChowPush.genericMap X) s)ˣ => u.toMul.val) hab

include hd hreg in
theorem mono_gmToGeneric : Mono (gmToGeneric X) := by
  rw [((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectMonomorphisms Ab.{u}).mono_iff]
  rintro ⟨Φ',⟨p⟩⟩
  let z := (Scheme.SpecToEquivOfField (SeparableClosure (X.residueField p)) X).symm
    ⟨p, CommRingCat.ofHom (algebraMap (X.residueField p) _)⟩
  change Mono ((fiber z).map (gmToGeneric X))
  haveI : Mono (unitsPullMap (ChowPush.genericMap X) z) :=
    (AddCommGrpCat.mono_iff_injective _).2 (unitsPull_injective z hd hreg)
  haveI : Mono ((gmFiberIso z).hom ≫ unitsPullMap (ChowPush.genericMap X) z) := inferInstance
  rw [← gmFiberIso_natural] at this
  exact mono_of_mono _ (pushGmFiberIso (ChowPush.genericMap X) z).hom

include hd hreg in
theorem genericFiberZero (hx : underlyingPoint s = genericPoint X) :
    IsZero ((fiber s).obj (quotientDivisor X)) := by
  letI : Field (germRing s) := (TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGeometricGerm.geometricGermField s (by
    change IsField (X.presheaf.stalk (underlyingPoint s))
    rw [hx]
    exact TruthMines.Core.AlgebraicGeometry.EtaleMotives.RegularCurve.stalk_generic_field (X:=X))).toField
  letI : Algebra (germRing s) (pushedRingStalk (ChowPush.genericMap X) s) :=
    (germPullMap (ChowPush.genericMap X) s).hom.toAlgebra
  letI : IsFractionRing (germRing s) (pushedRingStalk (ChowPush.genericMap X) s) :=
    genericPushedRingFraction s hd hreg
  have hbij : Function.Bijective (germPullMap (ChowPush.genericMap X) s) :=
    (IsFractionRing.self_iff_bijective _).1 inferInstance
  haveI : IsIso (germPullMap (ChowPush.genericMap X) s) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hbij
  letI : Epi (unitsPullMap (ChowPush.genericMap X) s) := inferInstance
  exact (IsZero.of_iso (isZero_cokernel_of_epi (unitsPullMap (ChowPush.genericMap X) s)) (quotientFiberIso s))

theorem geometricDvrAtClosed (hx : underlyingPoint s ≠ genericPoint X) :
    @IsDiscreteValuationRing (germRing s) _ (geometricGermDomain s hd hreg) :=
  (TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGeometricGerm.geometricGermDvr s (TruthMines.Core.AlgebraicGeometry.EtaleMotives.RegularCurve.stalk_dvr hd hreg hx)).choose_spec

section Valuation
variable (hx : underlyingPoint s ≠ genericPoint X)
include hd hreg hx in
def valuationDvrUnits :
    AddCommGrpCat.of (Additive (pushedRingStalk (ChowPush.genericMap X) s)ˣ) ⟶ AddCommGrpCat.of (ULift.{u} ℤ) := by
  letI : IsDomain (germRing s) := geometricGermDomain s hd hreg
  letI : IsDiscreteValuationRing (germRing s) := geometricDvrAtClosed s hd hreg hx
  letI : Algebra (germRing s) (pushedRingStalk (ChowPush.genericMap X) s) :=
    (germPullMap (ChowPush.genericMap X) s).hom.toAlgebra
  letI : IsFractionRing (germRing s) (pushedRingStalk (ChowPush.genericMap X) s) :=
    genericPushedRingFraction s hd hreg
  letI : Field (pushedRingStalk (ChowPush.genericMap X) s) :=
    IsFractionRing.toField (germRing s)
  exact AddCommGrpCat.ofHom ((AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ).symm.toAddMonoidHom.comp
    (unitOrder (germRing s) (pushedRingStalk (ChowPush.genericMap X) s)))

theorem valuationDvrUnits_surj : Function.Surjective (valuationDvrUnits s hd hreg hx) := by
  letI : IsDomain (germRing s) := geometricGermDomain s hd hreg
  letI : IsDiscreteValuationRing (germRing s) := geometricDvrAtClosed s hd hreg hx
  letI : Algebra (germRing s) (pushedRingStalk (ChowPush.genericMap X) s) :=
    (germPullMap (ChowPush.genericMap X) s).hom.toAlgebra
  letI : IsFractionRing (germRing s) (pushedRingStalk (ChowPush.genericMap X) s) :=
    genericPushedRingFraction s hd hreg
  letI : Field (pushedRingStalk (ChowPush.genericMap X) s) :=
    IsFractionRing.toField (germRing s)
  exact (AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ).symm.surjective.comp
    (unitOrder_surjective (germRing s) (pushedRingStalk (ChowPush.genericMap X) s))

theorem valuationDvrUnits_kernel (u : Additive (pushedRingStalk (ChowPush.genericMap X) s)ˣ) :
    valuationDvrUnits s hd hreg hx u = 0 ↔
      ∃ a : Additive (germRing s)ˣ, unitsPullMap (ChowPush.genericMap X) s a = u := by
  letI : IsDomain (germRing s) := geometricGermDomain s hd hreg
  letI : IsDiscreteValuationRing (germRing s) := geometricDvrAtClosed s hd hreg hx
  letI : Algebra (germRing s) (pushedRingStalk (ChowPush.genericMap X) s) :=
    (germPullMap (ChowPush.genericMap X) s).hom.toAlgebra
  letI : IsFractionRing (germRing s) (pushedRingStalk (ChowPush.genericMap X) s) :=
    genericPushedRingFraction s hd hreg
  letI : Field (pushedRingStalk (ChowPush.genericMap X) s) :=
    IsFractionRing.toField (germRing s)
  change ULift.up (unitOrder (germRing s) (pushedRingStalk (ChowPush.genericMap X) s) u) = ULift.up 0 ↔ _
  rw [ULift.up.injEq]
  exact unitOrder_kernel (germRing s) (pushedRingStalk (ChowPush.genericMap X) s) u

theorem valuationDvrUnits_uniformizer (r : germRing s) (hr : Irreducible r)
    (u : Additive (pushedRingStalk (ChowPush.genericMap X) s)ˣ)
    (hu : u.toMul.val = germPullMap (ChowPush.genericMap X) s r) :
    valuationDvrUnits s hd hreg hx u = 1 := by
  letI : IsDomain (germRing s) := geometricGermDomain s hd hreg
  letI : IsDiscreteValuationRing (germRing s) := geometricDvrAtClosed s hd hreg hx
  letI : Algebra (germRing s) (pushedRingStalk (ChowPush.genericMap X) s) :=
    (germPullMap (ChowPush.genericMap X) s).hom.toAlgebra
  letI : IsFractionRing (germRing s) (pushedRingStalk (ChowPush.genericMap X) s) :=
    genericPushedRingFraction s hd hreg
  letI : Field (pushedRingStalk (ChowPush.genericMap X) s) :=
    IsFractionRing.toField (germRing s)
  apply ULift.ext
  apply WithZero.exp_injective
  change WithZero.exp (unitOrder (germRing s) (pushedRingStalk (ChowPush.genericMap X) s) u) = _
  rw [unitOrder_spec,hu]
  exact Ring.ordFrac_irreducible hr

theorem valuationDvrUnits_zero : unitsPullMap (ChowPush.genericMap X) s ≫ valuationDvrUnits s hd hreg hx = 0 := by
  apply ConcreteCategory.hom_ext
  intro u
  change valuationDvrUnits s hd hreg hx (unitsPullMap (ChowPush.genericMap X) s u) = 0
  exact (valuationDvrUnits_kernel s hd hreg hx _).2 ⟨u,rfl⟩

def valuationQuotient :
    cokernel (unitsPullMap (ChowPush.genericMap X) s) ⟶ AddCommGrpCat.of (ULift.{u} ℤ) :=
  cokernel.desc _ (valuationDvrUnits s hd hreg hx) (valuationDvrUnits_zero s hd hreg hx)

theorem valuationQuotient_π :
    cokernel.π (unitsPullMap (ChowPush.genericMap X) s) ≫ valuationQuotient s hd hreg hx =
      valuationDvrUnits s hd hreg hx := cokernel.π_desc _ _ _

instance valuationQuotient_isIso : IsIso (valuationQuotient s hd hreg hx) := by
  let q := cokernel.π (unitsPullMap (ChowPush.genericMap X) s)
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
    exact ConcreteCategory.congr_hom (cokernel.condition (unitsPullMap (ChowPush.genericMap X) s)) a
  exact isIso_of_mono_of_epi _

def divisorFiberOrder :
    (fiber s).obj (quotientDivisor X) ≅ AddCommGrpCat.of (ULift.{u} ℤ) :=
  quotientFiberIso s ≪≫ asIso (valuationQuotient s hd hreg hx)

theorem divisorFiberOrder_π :
    (fiber s).map (quotientπ X) ≫ (divisorFiberOrder s hd hreg hx).hom =
      (pushGmFiberIso (ChowPush.genericMap X) s).hom ≫ valuationDvrUnits s hd hreg hx := by
  change (fiber s).map (quotientπ X) ≫ (quotientFiberIso s).hom ≫ valuationQuotient s hd hreg hx =
    (pushGmFiberIso (ChowPush.genericMap X) s).hom ≫ valuationDvrUnits s hd hreg hx
  rw [← Category.assoc,quotientFiberIso_π,Category.assoc,valuationQuotient_π]

end Valuation
end Curve
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveDivisorStalk
end
