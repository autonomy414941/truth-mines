/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveAlgebraicConstants
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.IntrinsicCartierBalance
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricFlagResidue
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! # Local Cartier balance on the actual stalks of algebraic schemes -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {R K : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

theorem affine_order_in_field (p : PrimeSpectrum R) (hp : p.asIdeal.height = 1) (x : Kˣ) :
    (Spec (CommRingCat.of R)).ord (ChowPush.affineRatFunction (CommRingCat.of R)
      ((FractionRing.algEquiv R K).symm (x : K))) p = heightOneFractionOrder p hp (x : K) := by
  let S := Localization.AtPrime p.asIdeal
  let T := divisorialLocalRing (K := K) p
  haveI : IsNoetherianRing T := IsLocalization.isNoetherianRing p.asIdeal.primeCompl T inferInstance
  letI := IsLocalization.AtPrime.isLocalRing T p.asIdeal
  haveI := divisorialLocalRing_krullDimLE (K := K) p hp
  haveI : Ring.KrullDimLE 1 S := Ring.krullDimLE_iff.mpr (by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal S,hp]; exact le_rfl)
  have hc : coheight (show Spec (CommRingCat.of R) from p) = 1 :=
    (idealHeight_eq_coheight (CommRingCat.of R) p).symm.trans hp
  let φ := (FractionRing.algEquiv R K).symm
  let e : T ≃ₐ[R] S := IsLocalization.algEquiv p.asIdeal.primeCompl T S
  have he : φ.toRingHom.comp (algebraMap T K) = (algebraMap S (FractionRing R)).comp e.toRingHom := by
    apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
    ext a
    change φ (algebraMap T K (algebraMap R T a)) = algebraMap S (FractionRing R) (e (algebraMap R T a))
    rw [← IsScalarTower.algebraMap_apply R T K,e.commutes,← IsScalarTower.algebraMap_apply R S (FractionRing R),φ.commutes]
  exact (ChowPush.affine_ord (A := CommRingCat.of R) p hc (φ (x : K)) ((map_ne_zero φ).mpr x.ne_zero)).trans
    (congrArg WithZero.log (order_fraction_map e.toRingEquiv φ.toRingHom (RingHom.congr_fun he) (x : K)))

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of k))
  [LocallyOfFiniteType s]

theorem stalkScalar_essentiallyFiniteType (z : X) : (ChowPush.stalkScalar s z).hom.EssFiniteType := by
  have eq : ChowPush.stalkScalar s z = StructureSheaf.toStalk (CommRingCat.of k) (s z) ≫ s.stalkMap z := by
    apply Spec.map_inj.mp
    rw [ChowPush.specMap_stalkScalar,Spec.map_comp,← Spec.fromSpecStalk_eq',Scheme.SpecMap_stalkMap_fromSpecStalk]
  rw [eq]
  let p := s z
  let S := (Spec (CommRingCat.of k)).presheaf.stalk p
  letI : Algebra k S := (StructureSheaf.toStalk (CommRingCat.of k) p).hom.toAlgebra
  haveI : IsLocalization.AtPrime S p.asIdeal := StructureSheaf.IsLocalization.to_stalk _ p
  have h : (algebraMap k S).EssFiniteType := RingHom.essFiniteType_algebraMap.mpr
    (.of_isLocalization S p.asIdeal.primeCompl)
  exact h.comp (LocallyOfFiniteType.stalkMap s z)


variable [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]

/-- At each actual codimension-two point of an integral algebraic scheme, horizontal
multiplicities are the original scheme's Weil divisor coefficients. The opposite
sum is taken on curves contained in the principal Cartier support. -/
theorem stalk_principal_balance (z : X) (hz : coheight z = 2)
    (a : X.presheaf.stalk z) (ha : a ≠ 0) (f : X.functionFieldˣ) :
    let R := X.presheaf.stalk z
    letI : Algebra k R := (ChowPush.stalkScalar s z).hom.toAlgebra
    letI : Algebra.EssFiniteType k R := stalkScalar_essentiallyFiniteType s z
    let hd : ringKrullDim R = 2 := by rw [ringKrullDim_stalk_eq_coheight,hz]; rfl
    let g := Units.mk0 (algebraMap R X.functionField a)
      ((map_ne_zero_iff _ (IsFractionRing.injective R X.functionField)).mpr ha)
    (∑ᶠ p : PrimeSpectrum R, if p.asIdeal.height = 1 ∧ a ∉ p.asIdeal then
      X.ord (f : X.functionField) (X.fromSpecStalk z p) *
      ((Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal a)).toNat : ℤ) else 0) =
      -(∑ᶠ p : PrimeSpectrum R, if a ∈ p.asIdeal then surfaceFlag k R hd p g f else 0) := by
  let R := X.presheaf.stalk z
  letI : Algebra k R := (ChowPush.stalkScalar s z).hom.toAlgebra
  letI : Algebra.EssFiniteType k R := stalkScalar_essentiallyFiniteType s z
  have hd : ringKrullDim R = 2 := by rw [ringKrullDim_stalk_eq_coheight,hz]; rfl
  apply Eq.trans _ (intrinsic_principal_balance k R X.functionField hd a f ha)
  apply finsum_congr
  intro p
  split_ifs with h
  · exact congrArg (· * _) ((heightOneFractionOrder_eq_schemeOrd z p h.1 (f : X.functionField) f.ne_zero).symm.trans
      (affine_order_in_field p h.1 f).symm)
  · rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
