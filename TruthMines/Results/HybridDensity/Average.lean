module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # A simultaneous dilation of the two endpoints of the band -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (cutoff band band_nonneg band_le_one poly)

open HybridDensity Complex MeasureTheory

def dilate (X b v : ℝ) : ℝ := X * Real.exp (b * v)

def averaged (k : ℕ) (X Y b : ℝ) (n : ℕ) : ℝ :=
  ∫ v in (0:ℝ)..1, band k (dilate X b v) (dilate Y b v) n

variable {X Y b v : ℝ}

theorem dilate_pos (hX : 0 < X) (b v : ℝ) : 0 < dilate X b v :=
  mul_pos hX (Real.exp_pos _)

theorem dilate_mono (hXY : X ≤ Y) (b v : ℝ) : dilate X b v ≤ dilate Y b v :=
  mul_le_mul_of_nonneg_right hXY (Real.exp_pos _).le

theorem dilate_range (hX : 0 < X) (hb : 0 < b) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    X ≤ dilate X b v ∧ dilate X b v ≤ X * Real.exp b := by
  refine ⟨le_mul_of_one_le_right hX.le (Real.one_le_exp (mul_nonneg hb.le hv.1)),?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_of_le_one_right hb.le hv.2)) hX.le

private theorem continuous_cutoff (k : ℕ) (hX : 0 < X) (b : ℝ) (n : ℕ) :
    Continuous (fun v : ℝ => cutoff k (dilate X b v) n) := by
  unfold cutoff
  have hc : Continuous (dilate X b) := by unfold dilate; fun_prop
  exact ((continuous_const.sub (continuous_const.div hc
    (fun v => (dilate_pos hX b v).ne'))).max continuous_const).pow k

theorem continuous_band (k : ℕ) (hX : 0 < X) (hY : 0 < Y) (b : ℝ) (n : ℕ) :
    Continuous (fun v : ℝ => band k (dilate X b v) (dilate Y b v) n) :=
  (continuous_cutoff k hY b n).sub (continuous_cutoff k hX b n)

theorem averaged_nonneg (k : ℕ) (hX : 0 < X) (hXY : X ≤ Y) (b : ℝ) (n : ℕ) :
    0 ≤ averaged k X Y b n :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one fun v =>
    band_nonneg k (dilate_pos hX b v) (dilate_mono hXY b v) n

theorem averaged_le_one (k : ℕ) (hX : 0 < X) (hY : 0 < Y) (b : ℝ) (n : ℕ) :
    averaged k X Y b n ≤ 1 := by
  have he := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1)
    zero_le_one ((continuous_band k hX hY b n).intervalIntegrable 0 1)
    (intervalIntegrable_const (c := (1:ℝ))) (fun v _ =>
      band_le_one k _ (dilate_pos hY b v).le n)
  simpa [averaged] using he

theorem continuous_band_sum (k N : ℕ) (hX : 0 < X) (hY : 0 < Y) (b : ℝ) (a : ℕ → ℂ) :
    Continuous (fun v : ℝ => ∑ n ∈ Finset.Icc 1 N,
      a n * (band k (dilate X b v) (dilate Y b v) n : ℂ)) :=
  continuous_finsetSum _ fun n _ => continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_band k hX hY b n))

theorem sum_averaged (k N : ℕ) (hX : 0 < X) (hY : 0 < Y) (b : ℝ) (a : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, a n * (averaged k X Y b n : ℂ)) =
      ∫ v in (0:ℝ)..1, ∑ n ∈ Finset.Icc 1 N,
        a n * (band k (dilate X b v) (dilate Y b v) n : ℂ) := by
  rw [intervalIntegral.integral_finsetSum (f := fun n v =>
    a n * (band k (dilate X b v) (dilate Y b v) n : ℂ)) (fun n _ =>
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_band k hX hY b n))).intervalIntegrable _ _)]
  simp only [averaged,intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]

theorem poly_averaged (k N : ℕ) (hX : 0 < X) (hY : 0 < Y) (b : ℝ) (a : ℕ → ℂ) (s : ℂ) :
    poly a N (averaged k X Y b) s =
      ∫ v in (0:ℝ)..1, poly a N (band k (dilate X b v) (dilate Y b v)) s :=
  sum_averaged k N hX hY b (fun n => a n * (n : ℂ) ^ (-s))

theorem norm_average_le {f : ℝ → ℂ} {C : ℝ} (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖f t‖ ≤ C) :
    ‖∫ t in (0:ℝ)..1, f t‖ ≤ C := by
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := f) (C := C) (fun x hx => h x (by
      rw [Set.uIoc_of_le zero_le_one] at hx
      exact ⟨hx.1.le,hx.2⟩))
  simpa using he

end TruthMines.Results.HybridDensity.LogFree
