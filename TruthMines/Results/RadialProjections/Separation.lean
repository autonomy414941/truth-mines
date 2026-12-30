module

public import TruthMines.Results.RadialProjections.Transverse

/-!
# A uniform separation from all dilations of the other law
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {n m k p : ℕ} {x y θ : Space (n+2)} {h s L : ℝ} {i j : Index n m}

def collar (d : ℕ) (h : ℝ) := h / (8 * (1 + √d))

lemma collar_pos (d : ℕ) (hh : 0 < h) : 0 < collar d h := by unfold collar; positivity

lemma collar_le (d : ℕ) (hh : 0 < h) : collar d h ≤ h :=
  div_le_self hh.le (by linarith [Real.sqrt_nonneg d])

lemma slope_gap (hs : Spacing k m h) (he : i.2 = j.2) (hy : ‖y‖ ≤ extent k)
    (hl : h ≤ coord y - 1) (hu : |coord y - 1| ≤ h * extent k) :
    h ≤ |⟪patch j h y,normal i⟫| := by
  by_cases hh : i.1 = j.1
  · rw [show i = j from Prod.ext hh he,patch_height]
    exact hl.trans (le_abs_self _)
  have hm := zero_lt_one.trans_le hs.order
  have ha := (hs.sections j hy).1
  have hb : ⟪patch j h y,normal i⟫ = coord y - 1 +
      (slope i - slope j) * level (patch j h y) := by
    have hc := congrArg (fun z => ⟪patch j h y,z⟫) (normal_difference he)
    simp only [inner_sub_right,patch_height,real_inner_smul_right,
      show ⟪patch j h y,pole n⟫ = level (patch j h y) from real_inner_comm ..] at hc
    linarith
  have hv : 1 ≤ |(m:ℝ)^2 * (slope i - slope j)| := by
    unfold slope
    rw [mul_sub,mul_div_cancel₀ _ (by positivity),mul_div_cancel₀ _ (by positivity)]
    exact integer_gap (Ne.symm hh)
  have hw := (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (m:ℝ)^2)).trans_eq
    (show (m:ℝ)^2 * (h * extent k) = 1/64 by linarith [hs.budget])
  have hg := mul_le_mul hv ha (by norm_num) (abs_nonneg _)
  rw [← abs_of_nonneg (by linarith : 0 ≤ level (patch j h y)),← abs_mul] at hg
  rw [hb]
  apply le_of_not_gt
  intro hh'
  have hsmall := (mul_lt_mul_of_pos_left hh' (by positivity : 0 < (m:ℝ)^2)).trans_le
    (show (m:ℝ)^2 * h ≤ 1/64 by rw [mul_comm]; exact hs.step_bound)
  rw [← abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)^2),← abs_mul,abs_lt] at hsmall
  rw [← abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)^2),← abs_mul,abs_le] at hw
  have hh'' : |(m:ℝ)^2 * (slope i - slope j) * level (patch j h y)| < 1/2 := by
    rw [abs_lt]
    constructor <;> linarith
  linarith

lemma separated (hs : Spacing k m h) (i j : Index n m) (hx : ‖x‖ ≤ extent k)
    (hc : coord x = 1) (hy : ‖y‖ ≤ extent k) (hl : h ≤ coord y - 1)
    (hu : |coord y - 1| ≤ h * extent k) {t : ℝ} (ht : 0 ≤ t) :
    collar (n+2) h ≤ dist (patch i h x) (t • patch j h y) := by
  by_cases hd : dist (patch i h x) (t • patch j h y) ≤ h
  · have hh := hs.pos
    have he := label_eq hs hx hy ht hd
    have hm := slope_gap hs he hy hl hu
    have ht' := (comparable hs hx hy ht hd).1
    have hg := (abs_real_inner_le_norm (patch i h x - t • patch j h y) (normal i)).trans
      (mul_le_mul_of_nonneg_left (is_normal i).bound (norm_nonneg _))
    rw [inner_sub_left,patch_height,hc,sub_self,zero_sub,abs_neg,real_inner_smul_left,abs_mul,
      abs_of_nonneg ht,← dist_eq_norm] at hg
    unfold collar
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul ht' hm hh.le ht,dist_nonneg (x := patch i h x) (y := t • patch j h y)]
  exact (collar_le _ hs.pos).trans (not_le.mp hd).le

end TruthMines.RadialProjections
