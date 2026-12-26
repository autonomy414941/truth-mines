module

public import TruthMines.Results.CuspidalDensity.Series
public import TruthMines.Results.CuspidalDensity.Kernel

/-! # A common band detects every zero -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open Finset Complex
open scoped ComplexConjugate

open TruthMines.Results.HybridDensity
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open MeasureTheory

variable {ι : Type} {B : Family ι} {p e T X Y H δ σ : ℝ} {M k : ℕ}

theorem cutoff_main (hX : 1 ≤ X) (hk : 4 * (k : ℝ) ≤ X) :
    3 / 4 ≤ cutoff k X 1 := by
  have h : 0 < X := by linarith
  have hl := one_div_le_one_div_of_le one_pos hX
  have hm : (k : ℝ) * (1 / X) ≤ 1 / 4 := by
    rw [← mul_div_assoc, div_le_div_iff₀ h (by norm_num)]
    linarith
  rw [cutoff, Nat.cast_one, max_eq_left (by linarith), sub_eq_add_neg]
  exact le_trans (by linarith) (one_add_mul_le_pow (by linarith : -2 ≤ -(1 / X)) k)

def Family.detect (B : Family ι) (X Y : ℝ) (k : ℕ) (i : ι) (s : ℂ) : ℂ :=
  mpoly B.q (coeff (B.u i) B.v (mask (cut B.q X))) Y (band k X Y) s

def detectorConstant (δ : ℝ) (k : ℕ) : ℝ := 8 * intBound * decay δ k

theorem detectorConstant_nonneg (hδ : 0 < δ) (k : ℕ) : 0 ≤ detectorConstant δ k :=
  mul_nonneg (mul_nonneg (by norm_num) intBound_nonneg) (decay_pos hδ k).le

theorem detect_zero (h : B.Valid T p e δ H M) (hT : 1 ≤ T)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (hX : 1 ≤ X) (hXY : X ≤ Y) (hk : M + 2 ≤ k) (hXk : 4 * (k:ℝ) ≤ X)
    {s : ℂ} {i : ι} (hs : 1 / 2 ≤ σ) (hσ : σ ≤ s.re) (hs' : s.re ≤ 1)
    (hi : |s.im| ≤ H) (hz : B.f i s = 0)
    (herr : detectorConstant δ k * Y ^ (δ - σ) * X * T ^ (e / 2 + 2 * δ) ≤ 1 / 4) :
    1 / 2 ≤ ‖B.detect X Y k i s‖ := by
  have hT0 : 0 < T := by linarith
  have hY := hX.trans hXY
  let F := fun w => short B.q (B.u i) B.v X w * B.f i w
  have hd : Differentiable ℂ F := (short_differentiable _ _ _ _).mul (h.entire i)
  have hf0 : F s = 0 := by simp [F,hz]
  have hg (z : ℂ) (hl : δ - s.re ≤ z.re) (hr : z.re ≤ 2) :
      ‖F (s + z)‖ ≤ (2 * X * T ^ δ * T ^ (e / 2 + δ)) * (1 + |z.im|) ^ M := by
    have h1 := short_norm (h.rows i) h.column hX (s := s + z) (by rw [add_re]; linarith)
    have h2 := h.strip i (s+z) s.im (by rw [add_re]; linarith) (by rw [add_re]; linarith) hi
    rw [add_im, add_sub_cancel_left] at h2
    unfold F
    rw [norm_mul, mul_assoc (2*X*T^δ)]
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have hp := (mpoly_right (q := B.q) (F := F) (short_series (h.target i) X)
    (by omega : 2 ≤ k) (by linarith : 0 < Y) le_rfl (by linarith : 0 ≤ s.re)).2
  have hb := smooth_zero_bound hδ hδ' hk (hs.trans hσ) hs' hd hf0 (by positivity) hg hY
  have hr : ‖verticalIntegral (smoothIntegrand F k s Y) 2‖ ≤ 1 / 4 := by
    refine hb.trans (le_trans ?_ herr)
    have hd' := decay_pos hδ k
    have hi' := intBound_nonneg
    calc
      _ ≤ intBound * (4 * (Y ^ (δ - σ) * (2 * X * T ^ δ * T ^ (e / 2 + δ)) * decay δ k)) := by
        gcongr
      _ = _ := by
        rw [mul_assoc (2 * X), ← Real.rpow_add hT0, show δ + (e / 2 + δ) = e / 2 + 2 * δ by ring,
          detectorConstant]
        ring
  rw [hp] at hr
  rw [Family.detect, mpoly_band, mpoly_inverse_short hX hXY (by omega)]
  have hr' := cutoff_main hX hXk
  have ht (a : ℂ) (ha : ‖a‖ ≤ 1/4) : 1 / 2 ≤ ‖a - (cutoff k X 1 : ℂ)‖ := by
    have hn := norm_sub_le a (a - (cutoff k X 1 : ℂ))
    rw [sub_sub_cancel, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (cutoff_nonneg _ _ _)] at hn
    linarith
  exact ht _ hr

end TruthMines.Results.CuspidalDensity
