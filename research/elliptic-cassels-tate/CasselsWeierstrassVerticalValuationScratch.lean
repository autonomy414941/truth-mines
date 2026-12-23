import CasselsWeierstrassVerticalDvrScratch
import Mathlib.RingTheory.Localization.LocalizationLocalization

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassVerticalValuationScratch

open WeierstrassCurve Affine
open IsDedekindDomain
open CasselsWeierstrassGoodReductionRingScratch CasselsWeierstrassVerticalDvrScratch
open scoped WithZero

variable {R k : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field k]
variable (W : WeierstrassCurve.Affine R) (φ : R →+* k)
variable (π : R) (hπ : π ≠ 0) (hφ : RingHom.ker φ = Ideal.span {π})

private def closedVerticalPoint :
    letI := vertical_isDVR W φ π hπ hφ
    HeightOneSpectrum (verticalRing W φ) :=
  letI := vertical_isDVR W φ π hπ hφ
  ⟨IsLocalRing.maximalIdeal (verticalRing W φ),inferInstance,
    IsDiscreteValuationRing.not_a_field (verticalRing W φ)⟩

/-- The actual adic valuation of rational functions along the generic
point of the special Weierstrass fibre. -/
def verticalValuation : Valuation W.FunctionField ℤᵐ⁰ :=
  letI := vertical_isDVR W φ π hπ hφ
  (closedVerticalPoint W φ π hπ hφ).valuation W.FunctionField

/-- The valuation is normalized by the actual coefficient
uniformizer, not by an unrelated choice of generator. -/
theorem verticalValuation_uniformizer :
    verticalValuation W φ π hπ hφ (algebraMap W.CoordinateRing W.FunctionField
      (algebraMap R W.CoordinateRing π)) = WithZero.exp (-1 : ℤ) := by
  letI := vertical_isDVR W φ π hπ hφ
  let V := verticalRing W φ
  let q := closedVerticalPoint W φ π hπ hφ
  rw [IsScalarTower.algebraMap_apply W.CoordinateRing V W.FunctionField]
  change q.valuation W.FunctionField
    (algebraMap V W.FunctionField (verticalScalar W φ π)) = _
  rw [q.valuation_of_algebraMap]
  have hn : verticalScalar W φ π ≠ 0 := (vertical_uniformizer W φ π hπ hφ).ne_zero
  exact q.intValuation_singleton hn (vertical_maximalIdeal W φ π hφ)

/-- The criterion for valuation one tests nonzero reduction in the
genuine coordinate ring of the special fibre. -/
theorem verticalValuation_eq_one_iff_specialize (z : W.CoordinateRing) :
    verticalValuation W φ π hπ hφ (algebraMap W.CoordinateRing W.FunctionField z) = 1 ↔
      specializeCoordinate W φ z ≠ 0 := by
  letI := vertical_isDVR W φ π hπ hφ
  let V := verticalRing W φ
  let q := closedVerticalPoint W φ π hπ hφ
  rw [IsScalarTower.algebraMap_apply W.CoordinateRing V W.FunctionField]
  change q.valuation W.FunctionField (algebraMap V W.FunctionField
    (algebraMap W.CoordinateRing V z)) = 1 ↔ _
  rw [q.valuation_eq_one_iff_notMem]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff V (verticalPrime W φ) z).not

#print axioms verticalValuation_uniformizer
#print axioms verticalValuation_eq_one_iff_specialize

end CasselsWeierstrassVerticalValuationScratch
