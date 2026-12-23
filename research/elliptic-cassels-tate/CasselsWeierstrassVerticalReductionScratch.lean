import CasselsWeierstrassVerticalValuationScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassVerticalReductionScratch

open WeierstrassCurve Affine
open CasselsWeierstrassGoodReductionRingScratch CasselsWeierstrassVerticalDvrScratch

variable {R k : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field k]
variable (W : WeierstrassCurve.Affine R) (φ : R →+* k)

local notation "A" => W.CoordinateRing
local notation "B" => Affine.CoordinateRing (W.map φ)
local notation "F" => Affine.FunctionField (W.map φ)

private def reductionOnIntegral : A →+* F :=
  (algebraMap B F).comp (specializeCoordinate W φ)

private theorem reductionDenom_isUnit (s : (verticalPrime W φ).primeCompl) :
    IsUnit (reductionOnIntegral W φ s.val) := by
  apply isUnit_iff_ne_zero.2
  have hs : specializeCoordinate W φ s.val ≠ 0 := s.prop
  intro h
  change algebraMap B F (specializeCoordinate W φ s.val) = 0 at h
  apply hs
  apply (IsFractionRing.injective B F)
  rwa [map_zero]

/-- Reduction at the generic point of the actual special fibre.
Denominators outside the vertical prime can be inverted in the
true rational-function field of the residue curve. -/
def verticalReduction : verticalRing W φ →+* F :=
  IsLocalization.lift (M := (verticalPrime W φ).primeCompl) (reductionDenom_isUnit W φ)

@[simp]
theorem verticalReduction_on_integral (a : A) :
    verticalReduction W φ (algebraMap A (verticalRing W φ) a) =
      algebraMap B F (specializeCoordinate W φ a) :=
  IsLocalization.lift_eq (reductionDenom_isUnit W φ) a

/-- All residue rational functions lift, by lifting both numerator
and nonzero denominator to the actual integral coordinate ring. -/
theorem verticalReduction_surjective (hs : Function.Surjective φ) :
    Function.Surjective (verticalReduction W φ) := by
  intro x
  obtain ⟨⟨a,b⟩,hx⟩ := IsLocalization.surj (nonZeroDivisors B) x
  obtain ⟨a₀,ha₀⟩ := specializeCoordinate_surjective W φ hs a
  obtain ⟨b₀,hb₀⟩ := specializeCoordinate_surjective W φ hs b.val
  have hn : specializeCoordinate W φ b₀ ≠ 0 := hb₀ ▸ nonZeroDivisors.ne_zero b.prop
  let d : (verticalPrime W φ).primeCompl := ⟨b₀,hn⟩
  refine ⟨IsLocalization.mk' (verticalRing W φ) a₀ d,?_⟩
  apply (IsLocalization.lift_mk'_spec (reductionDenom_isUnit W φ) a₀ x d).2
  change algebraMap B F (specializeCoordinate W φ a₀) =
    algebraMap B F (specializeCoordinate W φ b₀) * x
  rw [ha₀,hb₀,mul_comm]
  exact hx.symm

theorem verticalReduction_ker (hs : Function.Surjective φ) :
    RingHom.ker (verticalReduction W φ) = IsLocalRing.maximalIdeal (verticalRing W φ) :=
  IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _
    (verticalReduction_surjective W φ hs))

#print axioms verticalReduction_surjective
#print axioms verticalReduction_ker

end CasselsWeierstrassVerticalReductionScratch
