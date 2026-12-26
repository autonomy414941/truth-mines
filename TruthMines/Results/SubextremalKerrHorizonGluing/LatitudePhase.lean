module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeEuler
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp

/-!
# The strict sign of the rotational phase away from the axes
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Latitude
open Filter Set Topology
open scoped ContDiff RealInnerProductSpace


def frequency (b m δ : ℝ) : ℂ := ⟨δ, b*m⟩

def rate (b m δ : ℝ) : ℂ := ⟨m*b^2/(1+b^2), -b*δ/(1+b^2)⟩

def coupling (b m δ z : ℝ) : ℂ :=
  6 * frequency b m δ * Complex.exp (2 * rate b m δ * z)

private theorem gap (t : ℝ) (ht : 0 < t) (hu : t < 1) :
    (1-t^2)^2 / (1+t^2) < 1 - (2*t*(1-t^2)/(1+t^2))^2 / 2 := by
  have h₁ : 0 < 1 - t^2 := by nlinarith
  have h₂ : 0 < 1 + 3*t^2 + 3*t^2*(1-t^2) := by positivity
  have h₃ := mul_pos (sq_pos_of_pos ht) h₂
  field_simp
  nlinarith

private theorem phase_bound {t m θ : ℝ} (ht : 0 < t) (hu : t < 1)
    (hm : 2 ≤ m) (hθ : |θ| ≤ 2*t*(1-t^2)/(1+t^2)) :
    (1-t^2) * |Real.sin θ| < t*m*Real.cos θ := by
  have hd : 0 < 1-t^2 := by nlinarith
  have hg : (1-t^2)^2/(1+t^2) < Real.cos θ := calc
    _ < _ := gap t ht hu
    _ ≤ 1 - θ^2 / 2 := by nlinarith [sq_le_sq' (abs_le.mp hθ).1 (abs_le.mp hθ).2]
    _ ≤ _ := Real.one_sub_sq_div_two_le_cos
  have hc : 0 < Real.cos θ := lt_trans (by positivity) hg
  calc
    _ ≤ (1-t^2) * (2*t*(1-t^2)/(1+t^2)) :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs.trans hθ) hd.le
    _ = t*2*((1-t^2)^2/(1+t^2)) := by ring
    _ < t*2*Real.cos θ := mul_lt_mul_of_pos_left hg (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm ht.le) hc.le

theorem coupling_sign {b m δ z : ℝ} (hb : |b| < 1) (hδ : δ ∈ Icc 0 (1-b^2)) (hb0 : b ≠ 0)
    (hm : 2 ≤ m) (hz : |z| ≤ 1) : 0 < b * (coupling b m δ z).im := by
  let u : ℂ := 2 * rate b m δ * z
  have hθ : |u.im| ≤ 2*|b| *(1-|b|^2)/(1+|b|^2) := by
    simp only [u, rate, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, add_zero, zero_add,
      abs_mul, abs_div, abs_neg, abs_of_nonneg hδ.1, abs_of_pos (by positivity : 0 < 1 + b^2),
      abs_of_pos (by norm_num : (0 : ℝ) < 2), sq_abs]
    calc
      _ ≤ 2 * (|b| * δ / (1+b^2)) * 1 :=
        mul_le_mul_of_nonneg_left hz (by have := hδ.1; positivity)
      _ ≤ 2 * (|b| * (1-b^2) / (1+b^2)) * 1 := by gcongr; exact hδ.2
      _ = _ := by ring
  have he := mul_lt_mul_of_pos_left (phase_bound (abs_pos.mpr hb0) hb hm hθ)
    (abs_pos.mpr hb0)
  rw [sq_abs, show |b| * (|b| * m * Real.cos u.im) = b^2*m*Real.cos u.im by
    rw [← mul_assoc, ← mul_assoc, ← sq, sq_abs]] at he
  have he' : |b| * (δ * |Real.sin u.im|) < b^2*m*Real.cos u.im :=
    lt_of_le_of_lt (by gcongr; exact hδ.2) he
  have hn := neg_le_abs (b * (δ * Real.sin u.im))
  rw [abs_mul, abs_mul, abs_of_nonneg hδ.1] at hn
  have hp : 0 < b * (δ*Real.sin u.im + b*m*Real.cos u.im) := by nlinarith
  change 0 < b * (6 * frequency b m δ * Complex.exp u).im
  simp only [Complex.mul_im, Complex.mul_re, frequency, Complex.exp_im, Complex.exp_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, sub_zero]
  convert mul_pos (Real.exp_pos u.re) (mul_pos (by norm_num : (0:ℝ) < 6) hp) using 1
  ring

end TruthMines.SubextremalKerrHorizonGluing.Latitude
