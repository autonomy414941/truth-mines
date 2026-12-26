module

public import TruthMines.Results.PositiveTwists.EulerExpansion

/-! # Subtracting all higher prime powers and a finite set in a common half-plane -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic
open scoped ComplexConjugate

namespace Prime

open scoped Classical

variable {m : ℕ} {z : ℂ}

/-- Common geometric ratio valid for the nonlinear Euler expansions too. -/
def ratio := (2:ℝ)^(-(7/20:ℝ))

theorem ratio_lt : ratio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

theorem ratio_pos : 0 < ratio := by unfold ratio; positivity

theorem weight_ratio (p : Nat.Primes) {s : ℝ} (h : 7/20 ≤ s) : pweight p s ≤ ratio :=
  (pw_anti p h).trans (Real.rpow_le_rpow_of_nonpos (by norm_num) (base_two p) (by norm_num))

theorem high (hz : -(11/40:ℝ) < z.re) : 7/10 ≤ (1+z).re := by
  rw [add_re, one_re]
  linarith

theorem atom_ratio (χ : DirichletCharacter ℂ m) (hz : -(11/40:ℝ) < z.re)
    (p : Nat.Primes) : ‖atom χ (1+z) p‖ ≤ ratio :=
  (atom_le _ _ _).trans (weight_ratio p (by linarith [high hz]))

def mainTerm (S : Finset Nat.Primes) (χ : DirichletCharacter ℂ m) (p : Nat.Primes) (z : ℂ) :=
  if p ∈ S then 0 else χ p.val * kernelFactor p z

def correction (S : Finset Nat.Primes) (χ : DirichletCharacter ℂ m) (p : Nat.Primes) (z : ℂ) :=
  (lp p:ℂ) * (if p ∈ S then atom χ (1+z) p else atom χ (1+z) p ^ 2) /
    (1 - atom χ (1+z) p)

def cost (S : Finset Nat.Primes) (p : Nat.Primes) :=
  (lp p * pweight p (7/5) + (if p ∈ S then lp p else 0)) / (1-ratio)

variable (S : Finset Nat.Primes) (χ : DirichletCharacter ℂ m)

theorem denominator (hz : -(11/40:ℝ) < z.re) (p : Nat.Primes) :
    1-ratio ≤ ‖1 - atom χ (1+z) p‖ := by
  have h := norm_sub_norm_le (1:ℂ) (atom χ (1+z) p)
  rw [norm_one] at h
  linarith [atom_ratio χ hz p]

theorem atom_ne (hz : -(11/40:ℝ) < z.re) (p : Nat.Primes) :
    1 - atom χ (1+z) p ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr ratio_lt).trans_le (denominator χ hz p))

theorem recombine (hz : 0 < z.re) (p : Nat.Primes) :
    mainTerm S χ p z + correction S χ p z =
      (lp p:ℂ) * atom χ (1+z) p / (1 - atom χ (1+z) p) := by
  rw [mainTerm, correction]
  split
  · exact zero_add _
  · have he : χ p.val * kernelFactor p z = lp p * atom χ (1+z) p := by
      rw [atom, kernelFactor]; ring
    rw [he]
    have hn := atom_ne χ (by linarith : -(11/40:ℝ) < z.re) p
    field_simp
    ring

theorem cost_sum : Summable (cost S) := by
  have hf : Summable (fun p => if p ∈ S then lp p else 0) :=
    summable_of_ne_finset_zero (s := S) (fun p hp => ite_eq_right hp)
  exact ((lp_pw_sum (by norm_num : (1:ℝ) < 7/5)).add hf).div_const _

theorem correction_bound (p : Nat.Primes) (z : ℂ) (hz : -(11/40:ℝ) < z.re) :
    ‖correction S χ p z‖ ≤ cost S p := by
  have h := lp_pos p
  have h' := pw_pos p (7/5)
  rw [correction, cost, norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos h]
  apply div_le_div₀ (by positivity) _ (sub_pos.mpr ratio_lt) (denominator χ hz p)
  split
  · simpa only [add_comm] using (mul_le_of_le_one_right h.le
      ((atom_ratio χ hz p).trans ratio_lt.le)).trans
      (le_add_of_nonneg_right (mul_nonneg h.le h'.le))
  · rw [norm_pow, add_zero]
    apply mul_le_mul_of_nonneg_left _ h.le
    refine (pow_le_pow_left₀ (norm_nonneg _) (atom_le _ _ _) 2).trans ?_
    rw [pw_pow]
    apply pw_anti
    norm_num
    linarith [high hz]

theorem correction_diff (p : Nat.Primes) (z : ℂ) (hz : -(11/40:ℝ) < z.re) :
    DifferentiableAt ℂ (correction S χ p) z := by
  have hd : DifferentiableAt ℂ (fun w => atom χ (1+w) p) z := by unfold atom inversePower; fun_prop
  have he : DifferentiableAt ℂ
      (fun w => if p ∈ S then atom χ (1+w) p else atom χ (1+w) p ^ 2) z := by
    by_cases hp : p ∈ S
    · simp only [hp, ↓reduceIte]; exact hd
    · simp only [hp, ↓reduceIte]; exact hd.pow 2
  exact (he.const_mul _).div ((differentiableAt_const _).sub hd) (atom_ne χ hz p)

end Prime

end TruthMines.Results.PositiveTwists
