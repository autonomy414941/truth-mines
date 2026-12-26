/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpOpticalEscape.Weights
public import TruthMines.Results.SharpOpticalEscape.Fermi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

@[expose] public section

open Set Filter Topology Real
open scoped ContDiff
namespace TruthMines.Results.SharpOpticalEscape
noncomputable section

/-- Flux of a tangent and transverse acceleration against the two weights. -/
private def flux (t : ℝ) (b c : ℝ → ℝ) (s : ℝ) : ℝ :=
  sin (t * (1 - s)) ^ 2 * b s - D (t * (1 - s)) * c s

private def change (t : ℝ) (b c : ℝ → ℝ) (s : ℝ) : ℝ :=
  let z := t * (1 - s)
  (-2 * t * sin z * cos z) * b s + sin z ^ 2 * deriv b s +
    2 * t * sin z ^ 2 * c s - D z * deriv c s

private theorem deriv_flux {t s : ℝ} {b c : ℝ → ℝ} (hb : DifferentiableAt ℝ b s)
    (hc : DifferentiableAt ℝ c s) : HasDerivAt (flux t b c) (change t b c s) s := by
  let z := fun u : ℝ => t * (1 - u)
  have dz : HasDerivAt z (-t) s := by
    simpa [z] using ((hasDerivAt_id' s).const_sub 1).const_mul t
  have hq : HasDerivAt D (2 * sin (z s) ^ 2) (z s) := by
    unfold D
    convert (hasDerivAt_id' (z s)).sub
      ((hasDerivAt_sin (z s)).mul (hasDerivAt_cos (z s))) using 1
    linarith [sin_sq_add_cos_sq (z s)]
  have h := (((dz.sin.pow 2).mul hb.hasDerivAt).sub
    ((hq.comp s dz).mul hc.hasDerivAt))
  convert h using 1
  · rfl
  simp only [change, Pi.pow_apply, Function.comp_apply, z]
  ring

private theorem square_bound (x y t b c p : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
    -2 * t * x * y * b + x ^ 2 * p + 2 * t * x ^ 2 * c ≤
    t ^ 2 + x ^ 2 * (p + b ^ 2 + c ^ 2) := by
  nlinarith only [congrArg (fun w => t ^ 2 * w) hxy,
    sq_nonneg (x * b + t * y), sq_nonneg (x * (c - t))]

private theorem integrated {b c K : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (db : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ b s)
    (dc : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ c s)
    (h0 : b 0 = 0) (hk : ContinuousOn K (Icc 0 1))
    (hd : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ K s ∧
      (deriv b s + b s ^ 2 + c s ^ 2) ^ 2 + deriv c s ^ 2 ≤ K s ^ 2) :
    D t * c 0 < t ^ 2 + R t * ∫ s in (0:ℝ)..1, K s := by
  have dh (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivAt (flux t b c) (change t b c x) x :=
    deriv_flux ((db x hx).differentiableAt (by simp))
      ((dc x hx).differentiableAt (by simp))
  have cont : ContinuousOn (flux t b c) (Icc 0 1) :=
    fun x hx => (dh x hx).continuousAt.continuousWithinAt
  have hle (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) : change t b c s ≤ t ^ 2 + R t * K s := by
    obtain ⟨h1, h2⟩ := hd s (Ioc_subset_Icc_self hs)
    have h3 := disk_support (mul_nonneg ht.le (sub_nonneg.mpr hs.2))
      (mul_le_of_le_one_right ht.le (sub_le_self 1 hs.1.le)) h1 h2
    have h4 := square_bound _ _ t (b s) (c s) (deriv b s)
      (sin_sq_add_cos_sq (t * (1-s)))
    unfold change
    linarith only [h3,h4]
  have hchange : ContinuousOn (change t b c) (Icc 0 1) := by
    intro s hs
    have hb := (db s hs).continuousAt
    have hc := (dc s hs).continuousAt
    have hb' : ContinuousAt (deriv b) s :=
      (((db s hs).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).continuousAt
    have hc' : ContinuousAt (deriv c) s :=
      (((dc s hs).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold change D
    fun_prop
  have hcst : ContinuousOn (fun s => t ^ 2 + R t * K s) (Icc 0 1) :=
    continuousOn_const.add (continuousOn_const.mul hk)
  have h1 : change t b c 1 < t ^ 2 + R t * K 1 := by
    have hu := (hd 1 (right_mem_Icc.mpr zero_le_one)).1
    have hR : 0 ≤ R t := sqrt_nonneg _
    simpa [change, D] using add_pos_of_pos_of_nonneg (pow_pos ht 2) (mul_nonneg hR hu)
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one hchange hcst hle ⟨1,right_mem_Icc.mpr zero_le_one,h1⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one cont
    (fun x hx => dh x (Ioo_subset_Icc_self hx))
    (hchange.intervalIntegrable_of_Icc zero_le_one)] at h
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((hk.intervalIntegrable_of_Icc zero_le_one).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at h
  simpa [flux, D, h0] using h

theorem upper (g : Strip) (h : g.Ray) (hr : g.RicNonneg)
    {t : ℝ} (ht : t ∈ Ico (π / 2) π) (htot : g.total ≤ budget t) :
    g.acceleration < optimum t := by
  have db (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ ∞ g.along s :=
    (Strip.ray_smooth h s hs).1
  have dc (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ ∞ g.across s :=
    (Strip.ray_smooth h s hs).2.1
  apply lt_of_mul_lt_mul_left _ (pos_D ht).le
  rw [← sharp_eq ht]
  refine lt_of_lt_of_le (b := t ^ 2 + R t * g.total) ?_
    (add_le_add_right (mul_le_mul_of_nonneg_left htot (pos_R ht).le) _)
  unfold Strip.acceleration
  rcases le_total 0 (g.across 0) with hc|hc
  · rw [abs_of_nonneg hc]
    exact integrated (pos_theta ht) db dc h.1 (Strip.continuous_K h)
      (Strip.curvature_disk h hr)
  rw [abs_of_nonpos hc]
  apply integrated (c := fun s => -g.across s) (pos_theta ht) db
    (fun s hs => (dc s hs).neg) h.1 (Strip.continuous_K h)
  intro s hs
  simpa only [deriv.fun_neg, neg_sq] using Strip.curvature_disk h hr s hs

end
end TruthMines.Results.SharpOpticalEscape
