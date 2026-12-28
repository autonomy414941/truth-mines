module

public import TruthMines.Results.ZetaMultiplicity.Fejer
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Detecting zeros at reciprocal resolution

At real part three halves, a zero on the critical line has horizontal
distance one. The reciprocal displacement then lies on the circle
with diameter from zero to one. A logarithmic difference compensates
for the possible negative part of the triangular sum.
-/

@[expose] public noncomputable section

open Complex

namespace TruthMines.ZetaMultiplicity

/-- Difference of horizontal increments. This annihilates real affine functions. -/
def rise (u : ℂ → ℝ) (s : ℂ) : ℝ :=
  u (s + 2) - u s + 2 * (u (-2) - u (-1))

/-- The contribution per zero to the local counting formula. -/
def kernel (N : ℕ) (s ρ : ℂ) (c : ℝ := 100) : ℝ :=
  c * N * rise (fun z => Real.log ‖z - ρ‖) s +
    (fejer N (s - ρ)⁻¹ - fejer N (s + 2 - ρ)⁻¹)

private theorem rise_base {ρ : ℂ} (h : 0 ≤ ρ.re) :
    Real.log ‖-1 - ρ‖ ≤ Real.log ‖-2 - ρ‖ := by
  have hp := sq_norm_sub_sq_re (-1 - ρ)
  have hq := sq_norm_sub_sq_re (-2 - ρ)
  norm_num at hp hq
  apply Real.log_le_log
  · have := re_le_norm (1 + ρ)
    rw [← neg_add', norm_neg]
    exact lt_of_lt_of_le (by simpa using (by linarith : 0 < 1 + ρ.re)) this
  · nlinarith [norm_nonneg (-2 - ρ)]

private theorem log_increment {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) (he : b^2 = a^2 + 8) :
    a⁻¹ ^ 2 ≤ 3 * (Real.log b - Real.log a) := by
  have hp : 0 < a := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < a^2 / b^2 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  norm_num at h
  have hm : 4 / b^2 ≤ Real.log b - Real.log a := by
    have hu : a^2 / b^2 + 8 / b^2 = 1 := by rw [← add_div, ← he, div_self (by positivity)]
    linarith [show (8 : ℝ) / b^2 = 2 * (4 / b^2) by ring]
  rw [inv_pow, ← one_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 3))
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

private theorem linear {z : ℂ} (a : ℝ) (h : z.re = a) : z⁻¹.re = a * ‖z⁻¹‖ ^ 2 := by
  rw [inv_re, h, normSq_eq_norm_sq, norm_inv, inv_pow, div_eq_mul_inv]

private theorem left_bound {N : ℕ} (hn : 1 ≤ N) {z : ℂ} (hz : z.re = 1) :
    -(4 * N * ‖z⁻¹‖ ^ 2) ≤ fejer N z⁻¹ := by
  have hn' : 0 ≤ (N : ℝ) := by positivity
  rcases le_total ‖z⁻¹‖ (1 / 2) with h | h
  · have hb := (abs_le.mp (fejer_tail h N)).1
    rw [linear 1 hz] at hb
    nlinarith [mul_nonneg hn' (sq_nonneg ‖z⁻¹‖)]
  · have he : ‖z⁻¹‖ ≤ 1 := by
      rw [norm_inv, inv_le_one₀ (by linarith [re_le_norm z])]
      linarith [re_le_norm z]
    apply le_trans _ (fejer_lower he hn)
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ 4 * ‖z⁻¹‖ ^ 2 by nlinarith) hn']

private theorem right_bound {N : ℕ} {z : ℂ} (hz : z.re = 3) :
    fejer N z⁻¹ ≤ 5 * N * ‖z⁻¹‖ ^ 2 := by
  have h : ‖z⁻¹‖ ≤ 1 / 2 := by
    rw [norm_inv, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [re_le_norm z])
  have hb := (abs_le.mp (fejer_tail h N)).2
  rw [linear 3 hz] at hb
  linarith

variable {N : ℕ} {s ρ : ℂ}

private lemma compensate (hs : s.re = 3 / 2) (hρ : ρ.re = 1 / 2) :
    fejer N (s - ρ)⁻¹ + 4 * N * ‖(s - ρ)⁻¹‖ ^ 2 ≤ kernel N s ρ := by
  have hl : (s - ρ).re = 1 := by rw [sub_re, hs, hρ]; norm_num
  have hr : (s + 2 - ρ).re = 3 := by norm_num [hs, hρ]
  have ha : 1 ≤ ‖s - ρ‖ := hl ▸ re_le_norm _
  have hb : 0 < ‖s + 2 - ρ‖ := by linarith [re_le_norm (s + 2 - ρ)]
  have he : ‖s + 2 - ρ‖ ^ 2 = ‖s - ρ‖ ^ 2 + 8 := by
    have hx := sq_norm_sub_sq_re (s - ρ)
    have hy := sq_norm_sub_sq_re (s + 2 - ρ)
    rw [hl] at hx
    rw [hr, show (s + 2 - ρ).im = (s - ρ).im by simp] at hy
    linarith
  have h : ‖(s - ρ)⁻¹‖ ^ 2 ≤ 3 * rise (fun z => Real.log ‖z - ρ‖) s := by
    rw [norm_inv, rise]
    linarith [log_increment ha hb he, rise_base (ρ := ρ) (by linarith)]
  have hx : ‖(s + 2 - ρ)⁻¹‖ ^ 2 ≤ ‖(s - ρ)⁻¹‖ ^ 2 := by
    rw [norm_inv, norm_inv, inv_pow, inv_pow]
    exact inv_anti₀ (by positivity) (by linarith)
  have hy : 0 ≤ rise (fun z => Real.log ‖z - ρ‖) s := by linarith [sq_nonneg ‖(s - ρ)⁻¹‖]
  have hn : (0 : ℝ) ≤ N := by positivity
  rw [kernel]
  linarith [mul_le_mul_of_nonneg_left h hn, mul_le_mul_of_nonneg_left hx hn,
    mul_nonneg hn hy, right_bound (N := N) hr]

theorem kernel_nonneg (hn : 1 ≤ N) (hs : s.re = 3 / 2) (hρ : ρ.re = 1 / 2) :
    0 ≤ kernel N s ρ := by
  apply le_trans _ (compensate hs hρ)
  exact neg_le_iff_add_nonneg.mp (left_bound (z := s - ρ) hn (by rw [sub_re, hs, hρ]; norm_num))

theorem kernel_near (hs : s.re = 3 / 2) (hρ : ρ.re = 1 / 2) (h : N * |s.im - ρ.im| ≤ 1 / 2) :
    (N : ℝ) ^ 2 / 4 ≤ kernel N s ρ := by
  have hl : (s - ρ).re = 1 := by rw [sub_re, hs, hρ]; norm_num
  have hp : 0 < ‖s - ρ‖ := by linarith [re_le_norm (s - ρ)]
  have hu : ‖(s - ρ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, inv_le_one₀ hp]
    exact hl ▸ re_le_norm _
  have hd : ‖(s - ρ)⁻¹ - 1‖ ≤ |s.im - ρ.im| := by
    have ht : ‖1 - (s - ρ)‖ = |s.im - ρ.im| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs]
      have := sq_norm_sub_sq_re (1 - (s - ρ))
      rw [sub_re, one_re, hl, sub_im, one_im, sub_im] at this
      linarith
    have he : (s - ρ)⁻¹ - 1 = (s - ρ)⁻¹ * (1 - (s - ρ)) := by
      rw [mul_sub, mul_one, inv_mul_cancel₀ (norm_pos_iff.mp hp)]
    rw [he, norm_mul, ht]
    exact mul_le_of_le_one_left (abs_nonneg _) hu
  exact (fejer_near hu ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg N)).trans h)).trans
    ((le_add_of_nonneg_right (by positivity)).trans (compensate hs hρ))

private theorem diff_log {a b d : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : |a - b| ≤ d) :
    |Real.log a - Real.log b| ≤ d := by
  have ab := abs_le.mp hd
  have hd0 := (abs_nonneg _).trans hd
  have bd (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hd' : x - y ≤ d) :
      Real.log x - Real.log y ≤ d := by
    have ux : 0 < x := by linarith
    have uy : 0 < y := by linarith
    rw [← Real.log_div ux.ne' uy.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ uy]
    nlinarith
  exact abs_sub_le_iff.mpr ⟨bd _ _ ha hb ab.2, bd _ _ hb ha (by linarith)⟩

theorem fejer_small (N : ℕ) {z : ℂ} (h : 2 ≤ ‖z‖) : |fejer N z⁻¹| ≤ N := by
  have hz : ‖z⁻¹‖ ≤ 1 / 2 := by rw [norm_inv, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) h
  have he := (abs_re_le_norm z⁻¹).trans hz
  have hx : 2 * ‖z⁻¹‖ ^ 2 ≤ 1 / 2 := by nlinarith [norm_nonneg z⁻¹]
  have hu := abs_le.mp (fejer_tail hz N)
  have hn := (Nat.cast_nonneg N : 0 ≤ (N : ℝ))
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp he).1 hn
  have hr := mul_le_mul_of_nonneg_left (abs_le.mp he).2 hn
  have hv := mul_le_mul_of_nonneg_left hx hn
  rw [abs_le]
  constructor <;> linarith

/-- Uniform allowance for the pole terms at zero and one. -/
theorem kernel_pole (N : ℕ) {c : ℝ} (hweight : |c| ≤ 100) (h : 2 ≤ |s.im|) (hρ : ρ = 0 ∨ ρ = 1) :
    |kernel N s ρ c| ≤ 500 * N := by
  have h₀ : ρ.im = 0 := by rcases hρ with rfl | rfl <;> simp
  have hl : 2 ≤ ‖s - ρ‖ := le_trans (by simpa [h₀]) (abs_im_le_norm _)
  have hr : 2 ≤ ‖s + 2 - ρ‖ := le_trans (by simpa [h₀]) (abs_im_le_norm _)
  have hb : 1 ≤ ‖-2 - ρ‖ ∧ 1 ≤ ‖-1 - ρ‖ := by
    rcases hρ with rfl | rfl <;> constructor <;> apply le_trans _ (abs_re_le_norm _) <;> norm_num
  have ha := diff_log (show 1 ≤ ‖s + 2 - ρ‖ by linarith) (show 1 ≤ ‖s - ρ‖ by linarith)
    (abs_norm_sub_norm_le (s + 2 - ρ) (s - ρ))
  have hc := diff_log hb.1 hb.2 (abs_norm_sub_norm_le (-2 - ρ) (-1 - ρ))
  rw [show s + 2 - ρ - (s - ρ) = 2 by ring, norm_ofNat] at ha
  rw [show -2 - ρ - (-1 - ρ) = -1 by ring, norm_neg, norm_one] at hc
  have hu : |rise (fun z => Real.log ‖z - ρ‖) s| ≤ 4 := by
    rw [rise, abs_le]
    constructor <;> linarith [abs_le.mp ha, abs_le.mp hc]
  have hx := (Nat.cast_nonneg N : 0 ≤ (N : ℝ))
  rw [kernel]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, Nat.abs_cast]
  have ha := mul_le_mul (mul_le_mul_of_nonneg_right hweight hx) hu (abs_nonneg _) (by positivity)
  have he := abs_sub (fejer N (s - ρ)⁻¹) (fejer N (s + 2 - ρ)⁻¹)
  linarith [fejer_small N hl, fejer_small N hr]

end TruthMines.ZetaMultiplicity
