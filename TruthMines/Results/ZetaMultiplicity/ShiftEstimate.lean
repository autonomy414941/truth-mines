module

public import TruthMines.Results.ZetaMultiplicity.Taper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A uniform bound for the difference between two triangular sums

A quarter of the horizontal margin in the Euler product pays for every
Taylor coefficient. A shift by two leaves just a polynomial from the
archimedean factors.
-/

@[expose] public noncomputable section

open Finset Filter Real

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K] {s : ℂ}

private lemma jet_majorant (hs : 3 / 2 ≤ s.re) (n : ℕ) :
    ‖jet n (zeta K) s‖ ≤ 4^n * mass K (5/4) := by
  rw [← norm_neg]
  refine (jet_series K (by linarith : 1 < s.re) n).norm_le_of_bounded
    ((mass_sum K (by norm_num : (1 : ℝ) < 5/4)).mul_left (4^n)) ?_
  intro m
  have hm := mangoldt_nonneg K m
  have hl := log_natCast_nonneg m
  rw [norm_mul, Complex.norm_real, norm_of_nonneg (by positivity), Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re]
  calc
    _ = mangoldt K m * 4^n * ((log m/4)^n / n.factorial) * exp (-s.re * log m) := by
      rw [div_pow]
      field_simp
    _ ≤ mangoldt K m * 4^n * exp (log m/4) * exp (-s.re * log m) := by
      gcongr
      exact pow_div_factorial_le_exp _ (by positivity) _
    _ ≤ _ := by
      rw [mul_assoc, ← exp_add, mul_left_comm (4^n) (mangoldt K m), ← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [exp_le_exp]
      nlinarith

private lemma triangle_majorant (hs : 3 / 2 ≤ s.re) (N : ℕ) :
    |triangle N (zeta K) s| ≤ (4:ℝ)^N * (N * mass K (5/4)) := by
  have hp := mass_nonneg K (by norm_num : (1:ℝ) < 5/4)
  have he : ∑ i ∈ range N, (4:ℝ)^i ≤ 4^N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      linarith [show (0:ℝ) ≤ 4^n by positivity]
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ N * mass K (5/4)))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hn : (i : ℝ) ≤ N := by exact_mod_cast (mem_range.mp hi).le
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hn)]
  exact (mul_le_mul (sub_le_self _ (Nat.cast_nonneg _))
    ((Complex.abs_re_le_norm _).trans (jet_majorant K hs i))
    (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)

def jetKernel (N : ℕ) (s z : ℂ) : ℝ :=
  fejer N (s - z)⁻¹ - fejer N (s + 2 - z)⁻¹

/-- Uniform in the height, the horizontal shift and the Taylor length. -/
theorem tested_jet :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ, 3/2 ≤ s.re → 2 ≤ |s.im| →
      ∀ᶠ R : ℝ in atTop, |tested (multiplicity K) R (jetKernel N s)| ≤ C * 4^N * N := by
  obtain ⟨C,hC,h⟩ := tested_probe K
  obtain ⟨c,a,b,hc,_,ha⟩ := shift_arch K
  have hp := mass_nonneg K (by norm_num : (1:ℝ) < 5/4)
  refine ⟨C + 2 * mass K (5/4) + (a + (b : ℝ)), by positivity, ?_⟩
  intro N hN s hs ht
  filter_upwards [h N hN 0 (by norm_num) s (by linarith) ht] with R hR
  simp only [probe, kernel, zero_mul, zero_add] at hR
  rw [(completed_increment K hc ha (by linarith : 1 < s.re) N).2] at hR
  have h₁ := abs_le.mp (triangle_majorant K hs N)
  have h₂ := abs_le.mp (triangle_majorant K (s := s+2) (by norm_num; linarith) N)
  have h₃ := abs_le.mp (multiplier_triangle hc a b N (by linarith : 0 < s.re) ht)
  have hx : (1 : ℝ) ≤ 4^N := one_le_pow₀ (by norm_num)
  have hb := mul_le_mul_of_nonneg_left hx
    (by positivity : 0 ≤ (C + (a + (b : ℝ))) * N)
  unfold jetKernel
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hR]

end TruthMines.ZetaMultiplicity
