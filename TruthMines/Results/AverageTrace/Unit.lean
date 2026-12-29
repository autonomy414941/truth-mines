module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Complex normalization and short rotations in the trace proof

The complex direction of a vector is Mathlib's `NormedSpace.normalize`,
not a separate normalization. These identities, extracted from the trace
reconstruction proofs, also give a unit square root whose chord distance
from one is controlled.
-/

@[expose] public section

noncomputable section
open Real
open scoped ComplexConjugate

namespace TruthMines.Results.AverageTrace

variable {z w : ℂ}

lemma mul_conj_unit (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [← Complex.inv_eq_conj hz]
  apply mul_inv_cancel₀
  intro h
  simp [h] at hz

lemma conj_mul_unit (hz : ‖z‖ = 1) : conj z * z = 1 := by
  rw [mul_comm, mul_conj_unit hz]

lemma unit_dist (hw : ‖w‖ = 1) (z : ℂ) : ‖1-z*conj w‖ = ‖w-z‖ := by
  rw [← mul_one ‖1-z*conj w‖,← hw,← norm_mul,sub_mul,one_mul,mul_assoc,conj_mul_unit hw,mul_one]

lemma turn_dist (hz : ‖z‖ = 1) (w : ℂ) : ‖z-w*z‖ = ‖1-w‖ := by
  rw [show z-w*z = (1-w)*z by ring,norm_mul,hz,mul_one]

/-- The Cartesian formula for the existing real normed-space normalization. -/
private lemma normalize_eq_div (z : ℂ) : NormedSpace.normalize z = z / ‖z‖ := by
  rw [NormedSpace.normalize, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

lemma complex_normalize_mul (z w : ℂ) :
    NormedSpace.normalize (z*w) = NormedSpace.normalize z * NormedSpace.normalize w := by
  simp only [normalize_eq_div, norm_mul, Complex.ofReal_mul, mul_div_mul_comm]

lemma complex_normalize_conj (z : ℂ) :
    NormedSpace.normalize (conj z) = conj (NormedSpace.normalize z) := by
  rw [normalize_eq_div, normalize_eq_div, Complex.norm_conj, map_div₀, Complex.conj_ofReal]

lemma norm_mul_normalize (z : ℂ) : (‖z‖ : ℂ) * NormedSpace.normalize z = z := by
  simpa only [Complex.real_smul] using NormedSpace.norm_smul_normalize z

/-- A unit complex number within chord distance one of one has a unit square
root within three quarters of its original chord distance. -/
lemma half_rotation (hz : ‖z‖ = 1) (hf : ‖1-z‖ ≤ 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w*w = z ∧ ‖1-w‖ ≤ (3/4)*‖1-z‖ := by
  have he := parallelogram_law_with_norm ℂ (1:ℂ) z
  rw [norm_one,hz] at he
  have hp : 0 < ‖1+z‖ := by nlinarith [norm_nonneg (1-z),norm_nonneg (1+z)]
  let w := NormedSpace.normalize (1+z)
  have hw : ‖w‖ = 1 := NormedSpace.norm_normalize (norm_pos_iff.mp hp)
  have hh : z*conj w = w := by
    unfold w
    have hdz := NormedSpace.normalize_eq_self_of_norm_eq_one hz
    rw [← complex_normalize_conj]
    calc
      _ = NormedSpace.normalize (z*conj (1+z)) := by rw [complex_normalize_mul,hdz]
      _ = _ := by
        rw [show z*conj (1+z) = 1+z by rw [map_add,map_one,mul_add,mul_one,mul_conj_unit hz,add_comm]]
  have hs : w*w = z := by rw [← hh,show z*conj w*(z*conj w) = z*(conj w*(z*conj w)) by ring,
    hh,conj_mul_unit hw,mul_one]
  have hr : 0 ≤ w.re := by
    unfold w
    rw [normalize_eq_div,Complex.div_ofReal_re,Complex.add_re,Complex.one_re]
    apply div_nonneg _ hp.le
    have := Complex.abs_re_le_norm z
    linarith [(abs_le.mp (this.trans_eq hz)).1]
  have hl : 4/3 ≤ ‖1+w‖ := by
    have hm := Complex.normSq_add 1 w
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
      one_mul,Complex.conj_re,norm_one,hw] at hm
    nlinarith [norm_nonneg (1+w)]
  refine ⟨w,hw,hs,?_⟩
  rw [← hs,show 1-w*w = (1-w)*(1+w) by ring,norm_mul]
  nlinarith [norm_nonneg (1-w)]

end TruthMines.Results.AverageTrace
