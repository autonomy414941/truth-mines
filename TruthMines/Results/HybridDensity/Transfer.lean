module

public import TruthMines.Results.HybridDensity.Window
public import TruthMines.Results.HybridDensity.Local
import Mathlib.NumberTheory.Divisors

/-! # From the frequency-wise estimate to arbitrary finite linear forms -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open HybridDensity Finset ArithmeticFunction MeasureTheory

variable {d : ℕ} {a L : ℝ}

def windowed (b : ArithmeticFunction ℂ) (ha : 0 < a) (L : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => b n * window ha L n, by simp⟩

def coeff (F : Family d) (ha : 0 < a) (L : ℝ) : ArithmeticFunction ℂ :=
  windowed F.b ha L * F.a

theorem coeff_flat {F : Family d} (hf : F.Admissible) (ha : 0 < a) (hL : 0 < L) {n : ℕ}
    (hn : n ≠ 0) (hl : Real.log n ≤ a * L) :
    coeff F ha L n = (1 : ArithmeticFunction ℂ) n := by
  rw [coeff,← hf.inverse, mul_comm F.a, mul_apply,mul_apply]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hi',_⟩ := Nat.mem_divisorsAntidiagonal.mp hi
  have hi0 : i.1 ≠ 0 := fun he => hn (by rw [← hi',he,zero_mul])
  have hid : i.1 ∣ n := ⟨_,hi'.symm⟩
  have hlog : Real.log i.1 ≤ Real.log n :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hid)
  simp [windowed,window_flat ha hL hi0 (hlog.trans hl)]

theorem coeff_one {F : Family d} (hf : F.Admissible) (ha : 0 < a) (hL : 0 < L) :
    coeff F ha L 1 = 1 := by
  rw [coeff_flat hf ha hL one_ne_zero (by simpa using (mul_pos ha hL).le)]
  simp

private theorem integral_coeff (F : Family d) (ha : 0 < a) (hL : 0 < L) (n : ℕ) :
    Integrable (fun t : ℝ => transform ha t * shifted F (t/L) n) ∧
      (∫ t : ℝ, transform ha t * shifted F (t/L) n) = coeff F ha L n := by
  let g (i : ℕ × ℕ) (t : ℝ) := transform ha t * phase (t/L) i.1 * (F.b i.1 * F.a i.2)
  have he (t : ℝ) : transform ha t * shifted F (t/L) n =
      ∑ i ∈ n.divisorsAntidiagonal, g i t := by
    rw [shifted,mul_apply,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [modulate, coe_mk, g]
    ring
  have hi (i : ℕ × ℕ) (_ : i ∈ n.divisorsAntidiagonal) : Integrable (g i) :=
    (integrable_phase ha L i.1).mul_const _
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,coeff,mul_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [g, integral_mul_const, windowed, coe_mk, ← window_fourier ha hL]
  ring

private theorem integral_linear (F : Family d) (ha : 0 < a) (hL : 0 < L)
    (S : Finset ℕ) (y : ℕ → ℂ) :
    (∑ n ∈ S, coeff F ha L n * y n) =
      ∫ t : ℝ, transform ha t * ∑ n ∈ S, shifted F (t/L) n * y n := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ (fun n _ => (integral_coeff F ha hL n).1.mul_const (y n))]
  refine sum_congr rfl fun n _ => ?_
  rw [integral_mul_const,(integral_coeff F ha hL n).2]

theorem transfer (ha : 0 < a) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : Family d) (L : ℝ), 0 < L →
      ∀ (S : Finset ℕ) (y : ℕ → ℂ) (W : ℝ), 0 ≤ W →
      (∀ t : ℝ, ‖∑ n ∈ S, shifted F (t/L) n * y n‖^2 ≤ (1 + |t|)^m * W) →
      ‖∑ n ∈ S, coeff F ha L n * y n‖^2 ≤ C * W := by
  let g := fun t : ℝ => ‖transform ha t‖ * (1 + |t|)^m
  refine ⟨max 1 ((∫ t, g t)^2),le_max_left _ _,fun F L hL S y W hW hf => ?_⟩
  rw [integral_linear F ha hL S y]
  have hb : ‖∫ t : ℝ, transform ha t * ∑ n ∈ S, shifted F (t/L) n * y n‖ ≤
      (∫ t, g t) * Real.sqrt W := by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le ((integrable_transform ha m).mul_const (Real.sqrt W)) ?_
    filter_upwards with t
    dsimp only [g]
    rw [norm_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hW]
    exact (hf t).trans (mul_le_mul_of_nonneg_right (le_self_pow₀
      (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg t))) (by decide)) hW)
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
  rw [mul_pow,Real.sq_sqrt hW]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hW

end TruthMines.Results.HybridDensity.LogFree
