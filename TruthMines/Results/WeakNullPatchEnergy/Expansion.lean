module

public import TruthMines.Results.WeakNullPatchEnergy.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The physical trace on a normalized patch and control of square averages -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Optical

variable {g : Optical} {p : Event} {C H : ℝ}

/-- The smallness is purely coordinate normalization on a local chart.
The physical trace, rather than a fixed Euclidean trace, is transported. -/
lemma gamma_bounds (hg : g.BoundedAt C H p) :
    1/2 ≤ g.γ p ex ex ∧ g.γ p ex ex ≤ 2 ∧
    1/2 ≤ g.γ p ex ex * g.γ p ey ey - (g.γ p ex ey)^2 ∧
    g.γ p ex ex * g.γ p ey ey - (g.γ p ex ey)^2 ≤ 2 := by
  have h := abs_le.mp hg.xx
  have h' := abs_le.mp hg.yy
  have h1 : (999:ℝ)/1000 ≤ g.γ p ex ex := by linarith
  have h2 : (999:ℝ)/1000 ≤ g.γ p ey ey := by linarith
  have h3 : g.γ p ex ex ≤ (1001:ℝ)/1000 := by linarith
  have h4 : g.γ p ey ey ≤ (1001:ℝ)/1000 := by linarith
  have h5 := pow_le_pow_left₀ (abs_nonneg _) hg.xy 2
  rw [sq_abs] at h5
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · linarith only [h5, mul_le_mul h1 h2 (by norm_num) (by linarith)]
  linarith only [sq_nonneg (g.γ p ex ey), mul_le_mul h3 h4 (by linarith) (by norm_num)]

lemma Optical.RegularAt.gamma_smooth (h : g.RegularAt p) (i j : Plane) :
    ContDiffAt ℝ ∞ (fun z => g.γ z i j) p :=
  (h.gamma.clm_apply contDiffAt_const).clm_apply contDiffAt_const

lemma Optical.RegularAt.expansion_smooth (h : g.RegularAt p) (hg : g.BoundedAt C H p) :
    ContDiffAt ℝ ∞ g.expansion p := by
  have hx := h.gamma_smooth ex ex
  have hy := h.gamma_smooth ey ey
  have hm := h.gamma_smooth ex ey
  exact (((hy.mul (h.q_smooth ex ex)).sub ((contDiffAt_const.mul hm).mul
    (h.q_smooth ex ey))).add (hx.mul (h.q_smooth ey ey))).div
    ((hx.mul hy).sub (hm.pow 2)) (ne_of_gt (lt_of_lt_of_le
      (by norm_num : (0:ℝ) < 1/2) (gamma_bounds hg).2.2.1))

lemma trace_estimate (hg : g.BoundedAt C H p) :
    |g.Q p ex ex + g.Q p ey ey| ≤ g.size p / 100 + 2 * |g.expansion p| := by
  let a := g.γ p ex ex
  let b := g.γ p ex ey
  let c := g.γ p ey ey
  let x := g.Q p ex ex
  let y := g.Q p ex ey
  let z := g.Q p ey ey
  have hD : 1/2 ≤ a*c - b^2 ∧ a*c - b^2 ≤ 2 := (gamma_bounds hg).2.2
  have hp' : 0 < a*c - b^2 := by linarith
  have he : (a*c - b^2)*g.expansion p = c*x-2*b*y+a*z :=
    mul_div_cancel₀ _ hp'.ne'
  have h1 : |(a*c - b^2)*g.expansion p| ≤ 2 * |g.expansion p| := by
    rw [abs_mul, abs_of_pos hp']
    exact mul_le_mul_of_nonneg_right hD.2 (abs_nonneg _)
  have h2 : |(c-1)*x| ≤ (1/1000)*|x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hg.yy (abs_nonneg _)
  have h3 : |(a-1)*z| ≤ (1/1000)*|z| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hg.xx (abs_nonneg _)
  have h4 : |2*b*y| ≤ 2*(1/1000)*|y| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg.xy (by norm_num))
      (abs_nonneg _)
  change |x + z| ≤ (|x| + |y| + |z|) / 100 + _
  rw [show x + z = (a*c - b^2)*g.expansion p - (c-1)*x + 2*b*y - (a-1)*z by
    rw [he]; ring]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h4)) h3).trans ?_)
  linarith [abs_nonneg x, abs_nonneg y, abs_nonneg z]

/-- A nonsharp finite-measure Cauchy–Schwarz estimate, also valid for a null set. -/
lemma square_mean {E : Type*} [MeasureSpace E] {X : Set E} {f : E → ℝ}
    (hm : volume X < ⊤) (hi : IntegrableOn f X)
    (hi2 : IntegrableOn (fun x => f x ^ 2) X) :
    (∫ x in X, f x)^2 ≤ (volume.real X + 1)^2 * ∫ x in X, f x ^ 2 := by
  let I := ∫ x in X, f x
  let B := volume.real X + 1
  have h1 : IntegrableOn (fun _ : E => I ^ 2) X := integrableOn_const hm.ne
  have h2 : IntegrableOn (fun x : E => I ^ 2 - 2*I*B*f x) X :=
    h1.sub (hi.const_mul _)
  have h3 := hi2.const_mul (B^2)
  have h : 0 ≤ ∫ x in X, (I ^ 2 - 2*I*B*f x) + B^2 * f x ^ 2 :=
    integral_nonneg (fun x => by change (0 : ℝ) ≤ _; nlinarith only [sq_nonneg (I - B * f x)])
  rw [integral_add h2 h3, integral_sub h1 (hi.const_mul _), integral_const_mul,
    integral_const_mul, setIntegral_const, smul_eq_mul] at h
  have h0 : 0 ≤ volume.real X := ENNReal.toReal_nonneg
  change I ^ 2 ≤ B ^ 2 * _
  change 0 ≤ volume.real X * I ^ 2 - 2 * I * B * I + B ^ 2 * _ at h
  unfold B at h ⊢
  nlinarith only [h, mul_nonneg h0 (sq_nonneg I),sq_nonneg I]
end TruthMines.Results.WeakNullPatchEnergy

