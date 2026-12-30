module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.HybridDensity.Sample
public import TruthMines.Results.HybridDensity.Detector

/-!
# Simultaneous smoothing of the ordinary sum and of the detector

Both estimates use the same first moment, including the estimate for the
values of the mollified function at the zeros.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (cutoff band cutoff_nonneg poly)
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line line_re line_im line_parts)

open Complex Finset

variable {d k : ℕ} {F : Family d} {S : Finset Mark} {T σ α R B A X Y : ℝ}

def bandSum (S : Finset Mark) (b : Mark → ℝ) (v : ℝ) (a : ℕ → ℂ) (k : ℕ) (X Y : ℝ) : ℝ :=
  ∑ p ∈ S, ‖poly (twist p.1 a) ⌈Y⌉₊ (band k X Y) (line (b p) (ordinate p + v))‖

theorem Sample.ordinary (h : Sample F S T σ) (hf : F.Admissible) (hg : hasGrowth F A)
    (hA : 1 ≤ A) {a : ℝ} (hr : reflects F R a) (hR : 1 ≤ R) (hm : momentBound F S α B)
    (ha : 1 / 2 < a) (hα : a ≤ α) (hα' : α ≤ 7 / 8) (hk : 3 * d + 5 ≤ k)
    (v : ℝ) (hY : 1 ≤ Y) :
    moment F S α v ≤ bandSum S (fun _ => α) v F.a k 1 Y +
      smoothingConstant k a * Y ^ (1 - 2 * α) *
        (R * (T * (1 + |v|)) ^ reflectPower d α * (B * (1 + |v|) ^ (2 * d))) := by
  have hs := sum_smooth_error S (fun p => F.L p.1) (fun p => twist p.1 F.a)
    (fun p => line α (ordinate p + v))
    (m := 2 * d) (r := 3 * d) (k := k) (σ := α) (u := 1 - α)
    (by omega) (by omega) hY (Nat.le_ceil Y) (by linarith) (by linarith)
    ha hα (fun p _ => by simp; linarith)
    (fun p hp => hf.differentiable_L (h.member _ hp))
    (fun p hp => hg.polynomial hA (h.member _ hp)) (fun p _ => by simp [twist])
    (fun p hp => hf.series _ (h.member _ hp))
    (B := R * (T * (1 + |v|)) ^ reflectPower d α * (B * (1 + |v|) ^ (2 * d)))
    (fun t => by simp only [line_im]; exact h.reflected_moment hr hR ha hα hα' hm v t)
  rw [show 1 - α - α = 1 - 2 * α by ring] at hs
  refine le_trans ?_ (add_le_add le_rfl hs)
  unfold bandSum moment
  rw [← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [band_one (by omega : 1 ≤ k)]
  have ht (z w : ℂ) : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le z (z - w)
  exact ht _ _

private theorem Sample.left_product (h : Sample F S T σ) (hf : F.Admissible)
    {a : ℝ} (hr : reflects F R a) (hR : 1 ≤ R) (hm : momentBound F S α B)
    (ha : 1 / 2 < a) (hα : a ≤ α) (hα' : α ≤ 7 / 8) (hX : 1 ≤ X) (t : ℝ) :
    (∑ p ∈ S, ‖F.L p.1 (line (1 - α) (ordinate p + t)) *
      moll F.b p.1 X (line (1 - α) (ordinate p + t))‖) ≤
      (R * T ^ reflectPower d α * B * (weightTwo F.b * X ^ 2)) * (1 + |t|) ^ (3 * d) := by
  have hh := h.reflected_moment hr hR ha hα hα' hm 0 t
  simp only [abs_zero, add_zero, one_pow, mul_one] at hh
  have hw := weightTwo_nonneg F.b
  rw [mul_right_comm _ (weightTwo F.b * X ^ 2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_moll_le hf.invMean _ (by linarith)
    (by rw [line_re]; linarith)) (norm_nonneg _)

theorem Sample.detect (h : Sample F S T σ) (hf : F.Admissible) (hg : hasGrowth F A)
    (hA : 1 ≤ A) {a : ℝ} (hr : reflects F R a) (hR : 1 ≤ R) (hm : momentBound F S α B)
    (ha : 1 / 2 < a) (hα : a ≤ α) (hα' : α ≤ 7 / 8) (hσ : a ≤ σ)
    (hk : 3 * d + 5 ≤ k) (hX : 1 ≤ X) (hXY : X ≤ Y) (hY : 2 * (k : ℝ) ≤ Y) :
    (S.card : ℝ) / 2 ≤ bandSum S abscissa 0 (remainderCoeff F.a F.b X) k X Y +
      smoothingConstant k a * Y ^ (1 - α - σ) *
        (R * T ^ reflectPower d α * B * (weightTwo F.b * X ^ 2)) := by
  have hX0 : 0 ≤ X := by linarith
  let G (p : Mark) (s : ℂ) := F.L p.1 s * moll F.b p.1 X s
  let a (p : Mark) := twist p.1 ⇑(F.a * trunc F.b X)
  have hY1 := hX.trans hXY
  have hs := sum_smooth_error S G a (fun p => p.2.1)
    (m := 2 * d) (r := 3 * d) (k := k) (σ := σ) (u := 1 - α)
    (by omega) (by omega) hY1 (Nat.le_ceil Y) (by linarith) (by linarith) ha hσ h.strip
    (fun p hp => (hf.differentiable_L (h.member _ hp)).mul (differentiable_moll _ _ _))
    (fun p hp => (hg.polynomial hA (h.member _ hp)).moll hf.invMean hX0 _)
    (fun p _ => by simp [a, twist])
    (fun p hp => hf.series_product (h.member _ hp) hX0)
    (B := R * T ^ reflectPower d α * B * (weightTwo F.b * X ^ 2))
    (h.left_product hf hr hR hm ha hα hα' hX)
  refine le_trans ?_ (add_le_add le_rfl hs)
  unfold bandSum
  rw [← sum_add_distrib, div_eq_mul_one_div, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  have hz : G p p.2.1 = 0 := by
    unfold G
    rw [zero_mark (h.index p hp), zero_mul]
  have hn : 1 ≤ ⌈Y⌉₊ := by exact_mod_cast hY1.trans (Nat.le_ceil Y)
  have hline : line (abscissa p) (ordinate p + 0) = p.2.1 := by
    rw [add_zero]
    exact line_parts _
  rw [hz, sub_zero, hline, show a p = twist p.1 ⇑(F.a * trunc F.b X) from rfl,
    detector_identity hf.inverse p.1 (by omega : 1 ≤ k) hX hn]
  have hh (z : ℂ) : 1 / 2 ≤ ‖z‖ + ‖(cutoff k Y 1 : ℂ) + z‖ := by
    have hn' := norm_sub_le ((cutoff k Y 1 : ℂ) + z) z
    rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (cutoff_nonneg _ _ _), add_comm ‖_‖] at hn'
    exact (cutoff_first hY1 hY).trans hn'
  exact hh _

end TruthMines.Results.HybridDensity
