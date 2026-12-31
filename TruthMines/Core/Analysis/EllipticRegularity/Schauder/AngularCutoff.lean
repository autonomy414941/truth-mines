/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.HolderSpaces.LocalBounds
public import TruthMines.Core.Analysis.HolderSpaces.AffinePullback
import TruthMines.Core.Analysis.SmoothDivision.Hadamard
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Smooth coefficients for the polar division formula -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped NNReal ContDiff Topology

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.SmoothDivision

private theorem sinc_eq_integral_quotient :
    Real.sinc = hadamardQuotient Real.sin 0 := by
  funext x
  by_cases hx : x = 0
  · subst x
    rw [Real.sinc_zero, hadamardQuotient_self, Real.deriv_sin, Real.cos_zero]
  · rw [Real.sinc_of_ne_zero hx]
    have h := hadamardQuotient_spec Real.contDiff_sin 0 x
    rw [Real.sin_zero, zero_add, sub_zero] at h
    rw [div_eq_iff hx]
    linarith only [h, mul_comm x (hadamardQuotient Real.sin 0 x)]

/-- Smoothness of the native sinc function, including its value at zero. -/
theorem contDiff_sinc : ContDiff ℝ ∞ Real.sinc := by
  rw [sinc_eq_integral_quotient]
  exact contDiff_hadamardQuotient Real.contDiff_sin 0

private theorem sinc_ne_zero_of_abs_lt_pi {x : ℝ} (hx : |x| < Real.pi) :
    Real.sinc x ≠ 0 := by
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · rw [Real.sinc_of_ne_zero hn.ne, div_ne_zero_iff]
    exact ⟨(Real.sin_neg_of_neg_of_neg_pi_lt hn (by linarith [(abs_lt.mp hx).1])).ne, hn.ne⟩
  · simp
  · rw [Real.sinc_of_ne_zero hp.ne', div_ne_zero_iff]
    exact ⟨(Real.sin_pos_of_pos_of_lt_pi hp (abs_lt.mp hx).2).ne', hp.ne'⟩

private def poleBump : ContDiffBump (0 : ℝ) :=
  ⟨3*Real.pi/4, 7*Real.pi/8, by positivity, by linarith [Real.pi_pos]⟩

/-- A globally smooth cutoff version of the reciprocal sinc factor.
It equals 1/sinc on the larger-than-half-period local patch. -/
@[no_expose] def poleSincInv (x : ℝ) : ℝ := poleBump x / Real.sinc x

theorem poleSincInv_eq {x : ℝ} (hx : |x| ≤ 3*Real.pi/4) :
    poleSincInv x = (Real.sinc x)⁻¹ := by
  rw [poleSincInv, poleBump.one_of_mem_closedBall]
  · simp
  · simpa [poleBump, mem_closedBall, Real.dist_eq] using hx

theorem poleSincInv_contDiff : ContDiff ℝ ∞ poleSincInv := by
  apply contDiff_iff_contDiffAt.2
  intro x
  by_cases hx : |x| < Real.pi
  · exact poleBump.contDiff.contDiffAt.div contDiff_sinc.contDiffAt (sinc_ne_zero_of_abs_lt_pi hx)
  · have hx' : 7*Real.pi/8 < |x| := by linarith [le_of_not_gt hx, Real.pi_pos]
    have hne : ∀ᶠ t in 𝓝 x, 7*Real.pi/8 < |t| :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hx'
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hne] with t ht
    have hz : poleBump t = 0 := poleBump.zero_of_le_dist (by
      simpa [poleBump, Real.dist_eq] using ht.le)
    rw [poleSincInv, hz, zero_div]

theorem poleSincInv_hasCompactSupport : HasCompactSupport poleSincInv := by
  change HasCompactSupport (fun x => poleBump x / Real.sinc x)
  simp only [div_eq_mul_inv]
  exact poleBump.hasCompactSupport.mul_right

/-- The cutoff reciprocal sinc is an actual bounded Hölder coefficient. -/
@[no_expose] def poleSincInvHolder (m : ℕ) (α : ℝ≥0) (hα : α ≤ 1) : BoundedHolder ℝ ℝ m α :=
  BoundedHolder.ofFun _ (hasBoundedHolder_of_compactSupport hα poleSincInv_contDiff
    poleSincInv_hasCompactSupport)

@[simp] theorem poleSincInvHolder_apply (m : ℕ) (α : ℝ≥0) (hα : α ≤ 1) (x : ℝ) :
    poleSincInvHolder m α hα x = poleSincInv x :=
  congrFun (BoundedHolder.coe_ofFun _ _) x

/-- Cosine is another bounded ordinary Hölder coefficient, of every order. -/
@[no_expose] def cosHolder (m : ℕ) (α : ℝ≥0) (hα : α ≤ 1) : BoundedHolder ℝ ℝ m α :=
  BoundedHolder.ofFun Real.cos
    (hasBoundedHolder_of_derivative_bound hα Real.contDiff_cos 1 (fun n _ x => by
      simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, NNReal.coe_one]
        using Real.abs_iteratedDeriv_cos_le_one n x))

@[simp] theorem cosHolder_apply (m : ℕ) (α : ℝ≥0) (hα : α ≤ 1) (x : ℝ) :
    cosHolder m α hα x = Real.cos x := congrFun (BoundedHolder.coe_ofFun _ _) x

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
