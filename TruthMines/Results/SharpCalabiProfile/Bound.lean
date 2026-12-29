/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpCalabiProfile.Comparison
public import TruthMines.Results.SharpCalabiProfile.Integral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

@[expose] public section

open Set Filter Topology Real MeasureTheory
open scoped ContDiff
namespace TruthMines.Results.SharpCalabiProfile
noncomputable section

namespace Window

variable (w : Window) {K : ℝ → ℝ} (e : Expansion w.r K)

private theorem dz {x : ℝ} (hx : x ∈ w.band) : HasDerivAt e.z (deriv e.z x) x :=
  ((e.regular.contDiffAt ((ray_open _).mem_nhds (w.sub hx))).differentiableAt
    one_ne_zero).hasDerivAt

/-- The optimum wants to meet the exterior tangent bound at a nonzero angle. -/
private theorem mismatch : ∃ x ∈ w.band, w.P x * e.z x ≠ w.v x := by
  by_contra! he
  have hzu (x : ℝ) (hx : x ∈ w.band) : e.z x = w.u x :=
    (eq_div_iff (w.P_pos hx).ne').2 ((mul_comm _ _).trans (he x hx))
  have hu : w.a * w.u w.a = 1 := by
    unfold u
    rw [← mul_div_assoc, div_eq_one_iff_eq (w.P_pos w.atA).ne']
    simpa using (sub_eq_zero.mp (show w.P w.a - w.a * w.v w.a = 0 by
      rw [w.P_left, sub_self, mul_zero])).symm
  have hmax : IsLocalMax (fun x => x * e.z x) w.a := by
    filter_upwards [(ray_open _).mem_nhds (w.sub w.atA)] with x hx
    change x * e.z x ≤ w.a * e.z w.a
    rw [hzu w.a w.atA, hu]
    exact e.left x hx
  have h0 := hmax.hasDerivAt_eq_zero ((hasDerivAt_id' w.a).mul (w.dz e w.atA))
  have heq : deriv e.z w.a = -(w.u w.a ^ 2) - w.m w.a ^ 2 :=
    UniqueDiffWithinAt.eq_deriv w.band (uniqueDiffOn_Icc w.hab w.a w.atA)
      (w.dz e w.atA).hasDerivWithinAt
      ((w.du w.atA).hasDerivWithinAt.congr hzu (hzu w.a w.atA))
  rw [heq, hzu w.a w.atA] at h0
  nlinarith [mul_pos w.ha (sq_pos_of_pos (w.m_pos w.atA)),
    congrArg (fun t => t * w.u w.a) hu]

private def flux (x : ℝ) := (w.P x * e.z x - w.v x) / (2 * w.p)

private def change (x : ℝ) :=
  (2 * w.v x * e.z x + w.P x * deriv e.z x + w.h) / (2 * w.p)

private theorem dflux {x : ℝ} (hx : x ∈ w.band) :
    HasDerivAt (w.flux e) (w.change e x) x := by
  unfold flux change
  rw [← sub_neg_eq_add]
  exact (((w.dP x).mul (w.dz e hx)).sub (w.dv x)).div_const _

private theorem change_cont : ContinuousOn (w.change e) w.band := by
  have hp : ContinuousOn w.P w.band :=
    fun x _ => (w.dP x).continuousAt.continuousWithinAt
  have hv : ContinuousOn w.v w.band :=
    fun x _ => (w.dv x).continuousAt.continuousWithinAt
  have hz := e.regular.continuousOn.mono w.sub
  have hd := (e.regular.continuousOn_deriv_of_isOpen (ray_open _) le_rfl).mono w.sub
  unfold change
  fun_prop

private theorem endpoint : 0 ≤ w.flux e w.b - w.flux e w.a := by
  have hp := mul_pos two_pos w.p_pos
  have hl : w.P w.a * e.z w.a - w.v w.a ≤ 0 := by
    have hl := mul_le_mul_of_nonneg_left (e.left _ (w.sub w.atA)) (w.P_pos w.atA).le
    apply nonpos_of_mul_nonpos_right _ w.ha
    nlinarith [w.P_left w.a]
  have hr : 0 ≤ w.P w.b * e.z w.b - w.v w.b := by
    have hr := mul_le_mul_of_nonneg_left (e.right _ (w.sub w.atB)) (w.P_pos w.atB).le
    apply nonneg_of_mul_nonneg_right _ w.bpos
    nlinarith [w.P_right w.b]
  exact sub_nonneg.2 ((div_nonpos_of_nonpos_of_nonneg hl hp.le).trans
    (div_nonneg hr hp.le))

private def cost (K : ℝ → ℝ) (x : ℝ) := (√(K x) - w.m x) ^ 2 / (2 * w.m x)

private theorem balance {x : ℝ} (hx : x ∈ w.band) (hk : 0 ≤ K x) :
    2 * w.p * w.P x * (w.m x - (√(K x) + w.cost K x + w.change e x)) =
      (w.P x * e.z x - w.v x) ^ 2 - w.P x ^ 2 * (deriv e.z x + e.z x ^ 2 + K x) := by
  have hp := w.p_pos.ne'
  have hP := (w.P_pos hx).ne'
  unfold cost m change
  field_simp
  linear_combination -w.disc x - w.P x ^ 2 * Real.sq_sqrt hk

/-- Completing two squares and keeping the profile remainder gives the
strict stable version of the finite-window estimate. -/
theorem upper (hK : Admissible w.r K) :
    0 ≤ defect w.r w.a w.b K ∧
      mass w.a w.b K + defect w.r w.a w.b K < bound w.r w.a w.b := by
  obtain ⟨E⟩ := expansion_exists w.hr hK
  refine ⟨intervalIntegral.integral_nonneg w.hab.le (fun x hx =>
    div_nonneg (sq_nonneg _) (mul_pos two_pos (w.m_pos hx)).le), ?_⟩
  have hf : ContinuousOn (fun x => √(K x)) w.band := (hK.1.mono w.sub).sqrt
  have hc : ContinuousOn (w.cost K) w.band :=
    ((hf.sub w.m_cts).pow 2).div (continuousOn_const.mul w.m_cts)
      (fun _ hx => (mul_pos two_pos (w.m_pos hx)).ne')
  have hchange := w.change_cont E
  have hcomp (x : ℝ) (hx : x ∈ w.band) :
      (w.P x * E.z x - w.v x) ^ 2 ≤
        2 * w.p * w.P x * (w.m x - (√(K x) + w.cost K x + w.change E x)) := by
    rw [w.balance E hx (hK.2.1 _ (w.sub hx))]
    exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (sq_nonneg _) (E.focus _ (w.sub hx))))
  have hpos (x : ℝ) (hx : x ∈ w.band) := mul_pos (mul_pos two_pos w.p_pos) (w.P_pos hx)
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    w.hab ((hf.add hc).add hchange) w.m_cts
    (fun x hx => by
      have hx' : x ∈ w.band := ⟨hx.1.le, hx.2⟩
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
        ((sq_nonneg _).trans (hcomp x hx')) (hpos x hx')))
    (by
      obtain ⟨x, hx, hne⟩ := w.mismatch E
      exact ⟨x, hx, sub_pos.mp (pos_of_mul_pos_right
        (lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (hcomp x hx))
        (hpos x hx).le)⟩)
  have it := hf.intervalIntegrable_of_Icc (μ := volume) w.hab.le
  have ic := hc.intervalIntegrable_of_Icc (μ := volume) w.hab.le
  have ij := hchange.intervalIntegrable_of_Icc (μ := volume) w.hab.le
  simp only [Pi.add_apply] at hi
  rw [intervalIntegral.integral_add (it.add ic) ij,
    intervalIntegral.integral_add it ic, w.mass_formula,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := w.flux E)
      (fun _ hx => w.dflux E (by rw [uIcc_of_le w.hab.le] at hx; exact hx)) ij] at hi
  exact lt_of_le_of_lt (le_add_of_nonneg_right (w.endpoint E)) hi

end Window

end
end TruthMines.Results.SharpCalabiProfile
