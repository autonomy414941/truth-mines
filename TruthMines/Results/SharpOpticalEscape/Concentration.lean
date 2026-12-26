/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpOpticalEscape.Pulse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open Set Filter Topology Real
open scoped ContDiff
namespace TruthMines.Results.SharpOpticalEscape
noncomputable section

private theorem uniform_error (a b : ℝ) {t d : ℝ}
    (hs : ∀ s ∈ Icc (0:ℝ) 1, sin (t-d*s) ≠ 0) :
    ∃ H : ℝ, 0 < H ∧ ∀ e : ℝ, 0 < e → ∀ s ∈ Icc (0:ℝ) 1,
      |perturb t d a b e s| ≤ H := by
  have hc : ContinuousOn (fun s => -2*a*wave t d s + 2*d*b) (Icc (0:ℝ) 1) := by
    unfold wave
    fun_prop (disch := exact hs _)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|M| + (a^2+b^2) + 1, by positivity, ?_⟩
  intro e he s h
  have hp : pulse e s ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr h.1) he.le)
  have hv := (hM s h).trans (le_abs_self _)
  rw [Real.norm_eq_abs] at hv
  unfold perturb
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (show 0 ≤ (a^2+b^2)*pulse e s from
    mul_nonneg (by positivity) (exp_pos _).le)]
  linarith [mul_le_of_le_one_right (show 0 ≤ a^2+b^2 by positivity) hp]

private theorem envelope {p a b x F H e : ℝ}
    (he : 0 < e) (hp : 0 < p) (hF : 0 < F) (hH : 0 < H)
    (h : a^2 + b^2 = F^2) (hx : |x| ≤ H) :
    ((a/e + x) * p)^2 + (-b/e*p)^2 < ((F/e + H) * p + 2*e - e)^2 := by
  have hau : |a| ≤ F := le_of_sq_le_sq
    (by rw [sq_abs]; linarith [sq_nonneg b]) hF.le
  have hax : a*x ≤ F*H :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hau hx (abs_nonneg _) hF.le)
  have hx2 := sq_le_sq.mpr (show |x| ≤ |H| by rwa [abs_of_pos hH])
  have hsq : (a/e+x)^2 + (-b/e)^2 ≤ (F/e+H)^2 := by
    field_simp
    nlinarith only [h, mul_le_mul_of_nonneg_right hax he.le,
      mul_le_mul_of_nonneg_right hx2 (sq_nonneg e)]
  rw [mul_pow, mul_pow, ← add_mul]
  refine (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_lt ?_
  rw [← mul_pow]
  have hp' : 0 < (F/e + H) * p := by positivity
  nlinarith

private theorem cost_bound {F H e : ℝ} (he : 0 < e) (hF : 0 < F) (hH : 0 < H) :
    (∫ s in (0:ℝ)..1, cost F H e s) ≤ F + (H + 2)*e := by
  let A := fun s : ℝ => -(F + H*e) * pulse e s + 2*e*s
  have hd (s : ℝ) : HasDerivAt A (cost F H e s) s := by
    convert ((pulse_deriv e s).const_mul (-(F+H*e))).add
      ((hasDerivAt_id' s).const_mul (2*e)) using 1
    unfold cost
    field_simp
  have hc : Continuous (cost F H e) := by unfold cost pulse; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
    (hc.intervalIntegrable _ _)]
  simp only [A, pulse, neg_zero, zero_div, exp_zero]
  nlinarith [mul_pos (show 0 < F+H*e by positivity) (exp_pos (-1/e))]

/-- For any positive margin above the Euclidean size of an initial impulse
we construct a full unit segment strictly inside that curvature budget. -/
theorem concentrate {t d a b F B : ℝ}
    (hs : ∀ s ∈ Icc (0:ℝ) 1, sin (t-d*s) ≠ 0)
    (ha : wave t d 0 = a) (hF : 0 < F) (hf : a^2 + b^2 = F^2)
    (hB : F < B) :
    ∃ g : Strip, g.Ray ∧ g.RicPos ∧ g.total < B ∧ g.acceleration = |d + b| := by
  obtain ⟨H,hH,hu⟩ := uniform_error a b hs
  let e := (B-F)/(2*(H+2))
  have he : 0 < e := div_pos (sub_pos.mpr hB) (by positivity)
  have hc : (∫ s in (0:ℝ)..1, cost F H e s) < B := by
    refine (cost_bound he hF hH).trans_lt ?_
    have h : (H+2)*e = (B-F)/2 := by unfold e; field_simp
    linarith
  have hr : ∀ s ∈ Icc (0:ℝ) 1, ∀ᶠ x in 𝓝 s,
      Profiles (lapse t d a e) (side d b e) (bend t d a b e) (cost F H e) x := by
    intro s h
    have hsin := (show ContinuousAt (fun x => sin (t-d*x)) s by fun_prop).eventually_ne (hs s h)
    exact hsin.mono fun x hx => smooth_profiles hx
  have h0 : deriv (lapse t d a e) 0 = 0 := by
    rw [slope_lapse he (hs 0 (left_mem_Icc.mpr zero_le_one)), ha]
    simp [pulse]
  have hk : ∀ s ∈ Icc (0:ℝ) 1, e < cost F H e s ∧
      bend t d a b e s ^ 2 + deriv (side d b e) s ^ 2 < (cost F H e s - e)^2 := by
    intro s h
    have hp : 0 < pulse e s := exp_pos _
    refine ⟨?_, ?_⟩
    · unfold cost
      linarith [show 0 < (F/e + H) * pulse e s by positivity]
    · rw [side_deriv]
      exact envelope he hp hF hH hf (hu e he s h)
  obtain ⟨g,hg,hg',hgt,hgc⟩ := realize he hr h0 (fun s h => lapse_hessian he (hs s h)) hk
  exact ⟨g,hg,hg',hgt.trans_lt hc,by simpa [side,pulse] using hgc⟩

end
end TruthMines.Results.SharpOpticalEscape
