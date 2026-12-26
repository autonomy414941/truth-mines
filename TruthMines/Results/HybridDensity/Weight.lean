module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The multiplicative weight matched to a Fourier frequency -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open Finset

def localWeight (h : ℝ) (p : ℕ) : ℝ :=
  1 - Real.exp (-(h * Real.log p))

def weight (h : ℝ) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, localWeight h p

def phase (v : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((v * Real.log n : ℝ) : ℂ))

variable {h v : ℝ} {p : ℕ}

theorem localWeight_pos (hh : 0 < h) (hp : p.Prime) : 0 < localWeight h p := by
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [localWeight, sub_pos, Real.exp_lt_one_iff]
  exact neg_neg_of_pos (mul_pos hh hl)

theorem localWeight_le_one (h : ℝ) (p : ℕ) : localWeight h p ≤ 1 :=
  sub_le_self _ (Real.exp_pos _).le

theorem localWeight_le (h : ℝ) (p : ℕ) : localWeight h p ≤ h * Real.log p := by
  unfold localWeight
  linarith [Real.add_one_le_exp (-(h * Real.log p))]

theorem weight_pos (hh : 0 < h) (n : ℕ) : 0 < weight h n :=
  prod_pos fun _ hp => localWeight_pos hh (Nat.prime_of_mem_primeFactors hp)

theorem weight_le_one (hh : 0 < h) (n : ℕ) : weight h n ≤ 1 :=
  prod_le_one₀ (fun _ hp => (localWeight_pos hh (Nat.prime_of_mem_primeFactors hp)).le)
    (fun p _ => localWeight_le_one h p)

@[simp] theorem weight_one (h : ℝ) : weight h 1 = 1 := by simp [weight]

theorem weight_prime_pow (h : ℝ) (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    weight h (p ^ k) = localWeight h p := by
  simp [weight, Nat.primeFactors_pow p hk, hp.primeFactors]

theorem weight_mul (h : ℝ) {m n : ℕ} (hc : m.Coprime n) :
    weight h (m * n) = weight h m * weight h n := by
  simp only [weight, hc.primeFactors_mul, prod_union hc.disjoint_primeFactors]

@[simp] theorem phase_one (v : ℝ) : phase v 1 = 1 := by simp [phase]

@[simp] theorem norm_phase (v : ℝ) (n : ℕ) : ‖phase v n‖ = 1 := by
  rw [phase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

theorem phase_mul (v : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    phase v (m*n) = phase v m * phase v n := by
  rw [phase, Nat.cast_mul, Real.log_mul (by exact_mod_cast hm) (by exact_mod_cast hn),
    mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

private theorem weight_lower {x : ℝ} (hx : 0 ≤ x) :
    min 2 x ≤ 3 * (1 - Real.exp (-x)) := by
  rw [Real.exp_neg]
  have hex := Real.add_one_le_exp x
  have hl : (Real.exp x)⁻¹ ≤ (x+1)⁻¹ := inv_anti₀ (by positivity) hex
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left hl _) (by norm_num : (0:ℝ) ≤ 3))
  rcases le_total 2 x with h | h
  · rw [min_eq_left h]
    have hi : (x+1)⁻¹ ≤ (3:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    linarith
  · rw [min_eq_right h]
    have hpos : 0 < x+1 := by positivity
    field_simp
    nlinarith

theorem phase_diff_bound (hh : 0 < h) (hv : |v| ≤ h)
    (hp : p.Prime) {d r : ℕ} (hd : 1 ≤ d) (hr : r ≤ d) :
    ‖phase v (p ^ r) - 1‖ ≤ 3 * d * localWeight h p := by
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hm : ‖phase v (p ^ r) - 1‖ ≤ d * min 2 (h * Real.log p) := by
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg d)]
    refine le_min ((norm_sub_le _ _).trans ?_) ?_
    · rw [norm_phase, norm_one]; linarith
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le
      (x := v * Real.log ((p ^ r : ℕ) : ℝ))).trans ?_
    rw [Real.norm_eq_abs, abs_mul, Nat.cast_pow, Real.log_pow,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hl.le)]
    calc
      _ ≤ h * ((d : ℝ) * Real.log p) := by gcongr
      _ = _ := by ring
  refine hm.trans ?_
  rw [mul_comm 3, mul_assoc]
  exact mul_le_mul_of_nonneg_left (weight_lower (mul_pos hh hl).le) (Nat.cast_nonneg _)

end TruthMines.Results.HybridDensity.LogFree
