import CasselsWeierstrassVerticalTranslationLiftScratch
import CasselsValuationNormalizationScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassVerticalTranslationValuationScratch

open WeierstrassCurve Affine IsDedekindDomain
open CasselsWeierstrassIntegralGenericFieldScratch CasselsWeierstrassVerticalDvrScratch
open CasselsWeierstrassGoodReductionRingScratch CasselsWeierstrassVerticalSecantScratch
open CasselsWeierstrassVerticalValuationScratch CasselsWeierstrassVerticalGenericSecantScratch
open CasselsWeierstrassVerticalTranslationLiftScratch CasselsValuationNormalizationScratch
open CasselsWeierstrassAnyTranslationScratch
open scoped WithZero

section Dvr

variable {D E : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
variable [Field E] [Algebra D E] [IsFractionRing D E]

private def maximalHeightOne (D : Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] :
    HeightOneSpectrum D :=
  ⟨IsLocalRing.maximalIdeal D,inferInstance,IsDiscreteValuationRing.not_a_field D⟩

/-- The value-one elements of the actual fraction field are the
images of the units of the DVR. No discreteness bound is needed. -/
private theorem dvr_value_eq_one_iff (x : E) :
    (maximalHeightOne D).valuation E x = 1 ↔
      ∃ u : Dˣ, algebraMap D E u.val = x := by
  let q := maximalHeightOne D
  let v := q.valuation E
  have hv (a : D) : v (algebraMap D E a) = 1 ↔ IsUnit a := by
    rw [q.valuation_eq_one_iff_notMem]
    change (¬ ¬ IsUnit a) ↔ IsUnit a
    exact not_not
  constructor
  · intro h
    change v x = 1 at h
    obtain ⟨n,d,he⟩ := q.exists_primeCompl_mul_eq_of_integer x (by rw [h])
    have hd : IsUnit d.val := (hv _).1 (q.valuation_eq_one_iff_notMem.mpr d.prop)
    have hn : IsUnit n := (hv _).1 (by rw [← he,map_mul,h,(hv _).2 hd,mul_one])
    refine ⟨hn.unit * hd.unit⁻¹,?_⟩
    have hi : algebraMap D E (↑(hd.unit⁻¹) : D) = (algebraMap D E d.val)⁻¹ := by
      have h' := Units.val_inv_eq_inv_val (Units.map (algebraMap D E).toMonoidHom hd.unit)
      change algebraMap D E (↑(hd.unit⁻¹) : D) = (algebraMap D E (↑hd.unit : D))⁻¹ at h'
      rwa [hd.unit_spec] at h'
    rw [Units.val_mul,map_mul,hn.unit_spec,hi,← he,mul_inv_cancel_right₀]
    exact fun h0 => hd.ne_zero ((IsFractionRing.injective D E) (h0.trans (map_zero _).symm))
  · rintro ⟨u,rfl⟩
    exact (hv u.val).2 u.isUnit

end Dvr

section Curve

variable {R K k : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable [Field K] [Field k] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve.Affine R) (φ : R →+* k)
variable (π : R) (hπ : π ≠ 0) (hk : RingHom.ker φ = Ideal.span {π})
local notation "A" => W.CoordinateRing
local notation "T" => verticalRing W φ
local notation "Wg" => W.map (algebraMap R K)
local notation "Lg" => Affine.FunctionField Wg

/-- The normalization on the actual Weierstrass curve over the
coefficient field, not a valuation on a proxy rational field. -/
def genericVerticalValuation : Valuation Lg ℤᵐ⁰ :=
  (verticalValuation W φ π hπ hk).comap (integralGenericFunctionEquiv (K := K) W).symm.toRingHom

theorem genericVerticalValuation_eq_one (z : Lg) :
    genericVerticalValuation W φ π hπ hk z = 1 ↔
      ∃ u : Tˣ, verticalGenericImage (K := K) W φ u.val = z := by
  letI := vertical_isDVR W φ π hπ hk
  let e := integralGenericFunctionEquiv (K := K) W
  change (maximalHeightOne T).valuation W.FunctionField (e.symm z) = 1 ↔ _
  rw [dvr_value_eq_one_iff]
  apply exists_congr
  intro u
  change algebraMap T W.FunctionField u.val = e.symm z ↔
    e (algebraMap T W.FunctionField u.val) = z
  exact e.eq_symm_apply

@[simp]
theorem genericVerticalValuation_uniformizer :
    genericVerticalValuation (K := K) W φ π hπ hk
      (algebraMap K Lg (algebraMap R K π)) = WithZero.exp (-1 : ℤ) := by
  let e := integralGenericFunctionEquiv (K := K) W
  have he : e (algebraMap A W.FunctionField (algebraMap R A π)) =
      algebraMap K Lg (algebraMap R K π) := by
    change integralToGenericFunction (K := K) W _ = _
    rw [integralToGenericFunction_of_coordinate]
    change algebraMap (Affine.CoordinateRing Wg) Lg
      (specializeCoordinate W (algebraMap R K) (algebraMap R A π)) = _
    rw [specializeCoordinate_scalar,← IsScalarTower.algebraMap_apply]
  have hE : e.symm (algebraMap K Lg (algebraMap R K π)) =
      algebraMap A W.FunctionField (algebraMap R A π) :=
    ((congrArg e.symm he).symm.trans (e.symm_apply_apply _))
  exact (congrArg (verticalValuation W φ π hπ hk) hE).trans
    (verticalValuation_uniformizer W φ π hπ hk)

variable [WeierstrassCurve.IsElliptic (W.map (algebraMap R K))]
variable [WeierstrassCurve.IsElliptic (W.map φ)]

/-- The true translation by an integral affine point preserves the
entire vertical valuation, in all residue characteristics. -/
theorem genericVerticalValuation_translation (hφ : Function.Surjective φ)
    (a b : R) (hg : WeierstrassCurve.Affine.Nonsingular Wg
      (algebraMap R K a) (algebraMap R K b))
    (hr : (W.map φ).Nonsingular (φ a) (φ b)) (z : Lgˣ) :
    genericVerticalValuation W φ π hπ hk
      (translationHom Wg (Affine.Point.some _ _ hg) z.val) =
        genericVerticalValuation W φ π hπ hk z.val := by
  let v := genericVerticalValuation (K := K) W φ π hπ hk
  let t := translationHom Wg (Affine.Point.some _ _ hg)
  let s := algebraMap K Lg (algebraMap R K π)
  have hnonzero : s ≠ 0 := by
    intro h0
    have hp0 := (algebraMap K Lg).injective (h0.trans (map_zero _).symm)
    exact hπ ((IsFractionRing.injective R K) (hp0.trans (map_zero _).symm))
  let q : Lgˣ := Units.mk0 s hnonzero
  have hq : v q.val = WithZero.exp (-1 : ℤ) := genericVerticalValuation_uniformizer W φ π hπ hk
  have hqt : v (t q.val) = WithZero.exp (-1 : ℤ) := by
    change v (t (algebraMap K Lg (algebraMap R K π))) = _
    rw [AlgHom.commutes]
    exact hq
  refine valuation_preserved_of_unit_stability v q hq t.toRingHom hqt ?_ z
  intro x hx
  obtain ⟨u,he⟩ := (genericVerticalValuation_eq_one W φ π hπ hk x.val).1 hx
  let f := verticalTranslate W φ a b hg hr hφ
  refine (genericVerticalValuation_eq_one W φ π hπ hk _).2 ⟨Units.map f.toMonoidHom u,?_⟩
  change verticalGenericImage (K := K) W φ (f u.val) = t x.val
  rw [← he]
  exact DFunLike.congr_fun (verticalTranslate_generic W φ a b hg hr hφ) u.val

#print axioms genericVerticalValuation_eq_one
#print axioms genericVerticalValuation_uniformizer
#print axioms genericVerticalValuation_translation

end Curve

end CasselsWeierstrassVerticalTranslationValuationScratch
