module

public import TruthMines.WalshGrowth.Transfer

/-!
# Uniform dependence on the degree
-/

@[expose] public section

noncomputable section

namespace TruthMines.WalshGrowth

open Finset Real
open scoped Classical BigOperators

def baseFactor : ℝ := (10 + 10 * exp 2) * exp 2 + 10 * exp 2

def budgetFactor : ℝ := 2 * baseFactor * (12 * 1001^2 : ℝ)^((3:ℝ)/4) / exp (-100) * exp 1

def constant : ℝ := budgetFactor + (1 + exp 2)

theorem constant_pos : 0 < constant := by
  unfold constant budgetFactor baseFactor
  positivity

def width (d : ℕ) := 1 + log (d:ℝ)

def envelope (d : ℕ) := constant * (d:ℝ)^2 * width d ^ 2

theorem width_ge {d : ℕ} (hd : 0 < d) : 1 ≤ width d :=
  le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hd))

theorem envelope_pos {d : ℕ} (hd : 0 < d) : 0 < envelope d := by
  have hw : 0 < width d := zero_lt_one.trans_le (width_ge hd)
  have := constant_pos
  unfold envelope
  positivity

private theorem half_upper {d : ℕ} (hd : 0 < d) :
    halfCost d ≤ baseFactor * d * √(width d) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h := Real.one_le_sqrt.mpr (width_ge hd)
  have hr : rowCost d ≤ (10+10*exp 2) * √(width d) := by
    have hc : √(24*log (d:ℝ)+1) ≤ 5 * √(width d) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt
        (zero_le_one.trans (width_ge hd))]
      unfold width
      linarith [log_nonneg hd']
    unfold rowCost
    linarith [mul_le_mul_of_nonneg_left h (exp_pos 2).le]
  have hv : 1 ≤ (d:ℝ)*√(width d) := one_le_mul_of_one_le_of_one_le hd' h
  unfold halfCost baseFactor
  linarith [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ exp 2 * d),
    mul_le_mul_of_nonneg_left hv (exp_pos 2).le]

private theorem budget_upper {d : ℕ} {L : ℝ} (hd : 0 < d) (hp : 0 < L)
    (hu : L ≤ 1001*width d) :
    budget L d * (exp 1 * d) ≤ envelope d := by
  have hw : 0 < width d := zero_lt_one.trans_le (width_ge hd)
  have hc : 0 < baseFactor := by unfold baseFactor; positivity
  have h2 : exp (-100) ≤ scale L 2 := by
    rw [scale, exp_le_exp]
    linarith [mul_nonneg (by positivity : 0 ≤ (3/2:ℝ) + 100/L)
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  have ha : (12*L^2)^((3:ℝ)/4) ≤
      (12*1001^2:ℝ)^((3:ℝ)/4) * width d ^ ((3:ℝ)/2) := by
    apply le_trans (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hu 2)
        (by norm_num : (0:ℝ) ≤ 12)) (by norm_num : (0:ℝ) ≤ 3/4))
    rw [mul_pow, ← mul_assoc, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul hw.le]
    norm_num
  have hm : √(width d) * width d ^ ((3:ℝ)/2) = width d ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hw, show (1:ℝ)/2 + 3/2 = 2 by norm_num,
      Real.rpow_two]
  calc
    _ ≤ 2 * (baseFactor * d * √(width d)) *
          ((12*1001^2:ℝ)^((3:ℝ)/4) * width d ^ ((3:ℝ)/2)) / exp (-100) * (exp 1 * d) := by
      unfold budget
      have := halfCost_pos hd
      gcongr
      exact half_upper hd
    _ = budgetFactor * (d:ℝ)^2 * width d ^2 := by
      unfold budgetFactor
      rw [← hm]
      ring
    _ ≤ envelope d := by
      unfold envelope constant
      gcongr
      exact le_add_of_nonneg_right (by positivity)

private theorem envelope_low {d : ℕ} (hd : 0 < d) :
    1 + exp 2 * d ≤ envelope d := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h' := le_self_pow₀ h (by decide : (2:ℕ) ≠ 0)
  have hw := one_le_pow₀ (width_ge hd) (n := 2)
  have hc : 1 + exp 2 ≤ constant := by
    unfold constant budgetFactor baseFactor
    exact le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ (1 + exp 2) * d := by linarith
    _ ≤ constant * (d:ℝ)^2 := by have := constant_pos; gcongr
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg constant_pos.le (sq_nonneg _)) hw

theorem real_coefficients {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Finset ι}
    {d : ℕ} (hd : 0 < d) {a : Finset ι → ℝ} (hb : Bdd U a 1) (he : Deg U a d) :
    ∑ S ∈ U.powerset, (|a S| / envelope d)^pr d ≤ 2 := by
  let n := ⌈1000 * width d⌉₊
  have hw := width_ge hd
  have h : 1000 * width d ≤ (n:ℝ) := Nat.le_ceil _
  have hn : (1000:ℝ) ≤ n := by linarith
  have hp : 0 < (n:ℝ) := by linarith
  have hn' : 0 < n := by exact_mod_cast hp
  let _ : NeZero n := ⟨hn'.ne'⟩
  have hu : (n:ℝ) ≤ 1001 * width d := by
    have hh : (n:ℝ) < 1000 * width d + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hle : 100*log (d:ℝ) ≤ n := by unfold width at h hw; linarith
  exact real_moment (J := Fin n) hd hn (by simp) hle (budget_upper hd hp hu)
    (envelope_low hd) hb he

end TruthMines.WalshGrowth
