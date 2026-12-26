module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.FlatWard
public import TruthMines.Results.WilsonThinSlope.Regulation


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

lemma flatSquare_scalar (x y : ℝ) :
    scalar (mul (flatLap x y) (flatLap x y)) = 4 - (16/3)*(x^2+y^2) := by
  rw [scalar]
  refine Eq.trans ?_ (Complex.ofReal_re _)
  apply congrArg Complex.re
  simp [orbital, mul, flatLap, jet]
  ring

/-- The continuum terms at the two ends of the crossover. -/
def lead (u : X) : ℝ :=
  -24 - 32/3 * (u 0 ^2 + u 1 ^2)

def extra (u : X) : ℝ :=
  4 - 16/3 * (u 0 ^2 + u 1 ^2)

def flatCov (u : X) : Block := flatP 1 (u 0) (u 1)

lemma flat_bulk (u : X) :
    2 * trace (flatA (u 0) (u 1)) - 4 * scalar (flatLap (u 0) (u 1)) = lead u := by
  rw [flatA_trace, flatLap_scalar, lead]
  ring

lemma flat_infrared {u : X} (hu : ‖u‖ = 1) :
    correction (flatG u) (flatCov u) = - lead u := by
  rw [correction, flatCov, flatP_trace, flatD hu, flatSquare_scalar, lead]
  ring

lemma flat_intermediate {u : X} (hu : ‖u‖ = 1) :
    correction (flatG u) eye = extra u := by
  rw [correction, eye_trace, flatEye hu, flatLap_scalar, extra]
  ring

def direction (k : X) : X := ‖k‖⁻¹ • k

lemma direction_unit {k : X} (hk : k ≠ 0) : ‖direction k‖ = 1 := by
  rw [direction, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]

lemma radial_direction (k : X) : ‖k‖ • direction k = k := by
  by_cases hk : k = 0
  · simp [hk]
  · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hk) k

lemma direction_smul (k : X) {a : ℝ} (ha : 0 < a) : direction (a • k) = direction k := by
  rw [direction, direction, norm_smul, Real.norm_of_nonneg ha.le, mul_inv_rev, smul_smul,
    mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

lemma frac_direction (k : X) :
    frac k = direction k 0 ^2 + direction k 1 ^2 := by
  simp [frac, direction, PiLp.smul_apply, div_eq_mul_inv, mul_pow]
  ring

lemma lead_eq (k : X) : ultraviolet k = lead (direction k) / ‖k‖^4 := by
  rw [ultraviolet, hom, lead, frac_direction]
  ring

lemma inter_eq (k : X) :
    intermediate k = (lead (direction k) + extra (direction k)) / ‖k‖^4 := by
  rw [intermediate, hom, lead, extra, frac_direction]
  ring

end

end TruthMines.Results.WilsonThinSlope
