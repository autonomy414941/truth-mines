module
public import TruthMines.Results.WilsonAdjointEdge.Smoothing
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Rescaling the Dirichlet variational principle with no loss. -/

open MeasureTheory Metric
open scoped ContDiff ENNReal

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

def sqMass (f : X → ℝ) := ∫ x, f x ^ 2
def gradEnergy (f : X → ℝ) := ∫ x, ‖fderiv ℝ f x‖ ^ 2

theorem unit_rayleigh {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hb : tsupport f ⊆ ball 0 1) :
    ballEigenvalue * sqMass f ≤ gradEnergy f := by
  have hm : 0 ≤ sqMass f := integral_nonneg fun _ => sq_nonneg _
  rcases hm.eq_or_lt with h|h
  · rw [← h, mul_zero]
    exact integral_nonneg fun _ => sq_nonneg _
  let a := (Real.sqrt (sqMass f))⁻¹
  let g := fun x => a * f x
  have hsq : a^2 * sqMass f = 1 := by
    unfold a
    rw [inv_pow, Real.sq_sqrt hm, inv_mul_cancel₀ h.ne']
  have hn : sqMass g = 1 := by
    unfold sqMass g
    simp_rw [mul_pow, integral_const_mul]
    exact hsq
  have hbound : ballEigenvalue ≤ gradEnergy g := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨u, -, -, -, -, rfl⟩
      exact integral_nonneg fun _ => sq_nonneg _
    · have h0 : (fun b : ℝ => a * b) 0 = 0 := mul_zero _
      exact ⟨g, contDiff_const.mul hf, hs.comp_left h0,
        (tsupport_comp_subset h0 f).trans hb, hn, rfl⟩
  have hg : gradEnergy g = a^2 * gradEnergy f := by
    unfold gradEnergy g
    simp_rw [fderiv_const_mul ((hf.differentiable (by simp)) _), norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, integral_const_mul]
  apply (mul_le_mul_of_nonneg_right hbound hm).trans
  rw [hg, mul_right_comm, hsq, one_mul]

theorem rayleigh {f : X → ℝ} (hf : ContDiff ℝ ∞ f) {r R : ℝ}
    (hr : 0 < R) (hr' : r < R) (hout : ∀ x, r ≤ ‖x‖ → f x = 0) :
    ballEigenvalue * sqMass f ≤ R^2 * gradEnergy f := by
  let g : X → ℝ := fun x => f (R • x)
  let J := (R ^ Module.finrank ℝ X)⁻¹
  have hJ : 0 < J := by unfold J; positivity
  have hs : tsupport g ⊆ closedBall (0:X) (r/R) := by
    refine closure_minimal ?_ isClosed_closedBall
    intro x hx
    rw [mem_closedBall, dist_zero_right, le_div_iff₀ hr]
    by_contra! ht
    apply hx
    apply hout
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
    exact ht.le
  have hgc : HasCompactSupport g :=
    (isCompact_closedBall (0:X) (r/R)).of_isClosed_subset (isClosed_tsupport g) hs
  have h := unit_rayleigh (f := g) (by unfold g; fun_prop) hgc
    (hs.trans (closedBall_subset_ball (by rwa [div_lt_one hr])))
  have hm : sqMass g = J * sqMass f :=
    Measure.integral_comp_smul_of_nonneg volume (fun x => f x ^ 2) R (hR := hr.le)
  have he : gradEnergy g = R^2 * (J * gradEnergy f) := by
    have hder (x : X) : fderiv ℝ g x = R • fderiv ℝ f (R • x) := by
      have hu := ((hf.differentiable (by simp)) (R • x)).hasFDerivAt
      have ht : HasFDerivAt (fun z : X => R • z) (R • ContinuousLinearMap.id ℝ X) x :=
        (hasFDerivAt_id x).const_smul R
      have hc := (hu.comp x ht).fderiv
      rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at hc
      exact hc
    unfold gradEnergy
    simp_rw [hder, norm_smul, Real.norm_of_nonneg hr.le, mul_pow, integral_const_mul]
    exact congrArg (R^2 * ·) (Measure.integral_comp_smul_of_nonneg volume
      (fun x => ‖fderiv ℝ f x‖^2) R (hR := hr.le))
  rw [hm, he] at h
  apply (mul_le_mul_iff_right₀ hJ).mp
  linarith

end
end
end TruthMines.Results.WilsonAdjointEdge
