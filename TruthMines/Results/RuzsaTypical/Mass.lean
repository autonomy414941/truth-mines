module

public import TruthMines.Results.RuzsaTypical.Truncation
public import TruthMines.Results.RuzsaTypical.Euler
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Growth of the truncated mass

Give each usable prime `p` at least `p/131072` and at most `p` classes.
Bernoulli's inequality compares a fixed power of the resulting Euler product
to the ordinary harmonic product.
-/

open Filter Finset

@[expose] public noncomputable section

namespace TruthMines.Results.RuzsaTypical

variable {G : Classes} {p s Y : ℕ}

private theorem factor_le (hp : Nat.Prime p) (h : p ≤ 131072 * (G p).card) :
    factor p ≤ (1 + density G p) ^ 262144 := by
  have hp' : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have h₁ : 0 < (p : ℝ) := by linarith
  have h₂ : (p : ℝ) ≤ 131072 * (G p).card := by exact_mod_cast h
  have he : factor p = (p : ℝ) / ((p : ℝ) - 1) := by
    unfold factor
    rw [← inv_div]
    congr 1
    field_simp
  refine le_trans ?_ (one_add_mul_le_pow
    (show -2 ≤ density G p by linarith [density_nonneg G p]) 262144)
  rw [he, Nat.cast_ofNat]
  calc
    _ ≤ 1 + 2 / (p : ℝ) := by
      have h₃ : 0 < (p : ℝ) - 1 := by linarith
      field_simp
      linarith
    _ ≤ _ := by
      unfold density
      field_simp
      linarith

private theorem density_le (hp : Nat.Prime p) (h : (G p).card ≤ p) :
    density G p ≤ 1 / (p : ℝ) := by
  have hp' := hp.pos
  unfold density
  field_simp
  exact_mod_cast h

/-- Power-of-log lower bound with all constants kept inside integral powers. -/
theorem mass_lower (hs : 0 < s) (hlarge : 32768 ≤ Real.log s) (hy : 1 < Y)
    (hc : Real.log s ≤ 64 * Real.log Y)
    (hl : ∀ p ∈ usable s Y, p ≤ 131072 * (G p).card)
    (hu : ∀ p ∈ usable s Y, (G p).card ≤ p) :
    Real.log s ≤ 114688 * (2 * mass (usable s Y) (Y ^ 8) (density G)) ^ 524288 := by
  have hp : ∀ p ∈ usable s Y, Nat.Prime p := fun p h ↦ (mem_usable.mp h).1.2
  have hY : ∀ p ∈ usable s Y, p ≤ Y := fun p h ↦ (mem_usable.mp h).1.1
  have htr := mass_truncation hy hp hY (fun p _ ↦ density_nonneg G p)
    (fun p h ↦ density_le (hp p h) (hu p h))
  have hf : 0 ≤ ∏ p ∈ usable s Y, factor p :=
    prod_nonneg fun p h ↦ (factor_pos (hp p h)).le
  have hle : ∏ p ∈ usable s Y, factor p ≤
      (2 * mass (usable s Y) (Y ^ 8) (density G)) ^ 262144 := by
    refine le_trans ?_ (pow_le_pow_left₀ (prod_nonneg fun p _ ↦
      add_nonneg zero_le_one (density_nonneg G p)) htr 262144)
    rw [← prod_pow]
    exact prod_le_prod₀ (fun p h ↦ (factor_pos (hp p h)).le)
      (fun p h ↦ factor_le (hp p h) (hl p h))
  refine (usable_product hs hlarge (by omega) hc).trans ?_
  rw [show (524288 : ℕ) = 262144 * 2 from rfl, pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf hle 2) (by norm_num)

/-- A convenient integral cutoff giving room for the boundary terms. -/
theorem choose_scale (hs : 2 ^ 32 ≤ s) :
    ∃ Y : ℕ, 1 < Y ∧ (Y ^ 8) ^ 4 ≤ s ∧ Real.log s ≤ 64 * Real.log Y := by
  let k := Nat.log (2 ^ 32) s
  have hb : 1 < (2 : ℕ) ^ 32 := by decide
  have hk : 1 ≤ k := Nat.le_log_of_pow_le hb (by rw [pow_one]; exact hs)
  have hlo : (2 ^ k) ^ 32 ≤ s := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_log_le_self _ (by omega)
  have hhi : s < (2 ^ k) ^ 64 := by
    refine (Nat.lt_pow_succ_log_self hb s).trans_le ?_
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by change 32 * (k + 1) ≤ k * 64; omega)
  refine ⟨2 ^ k, one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : k ≠ 0),
    by rw [← pow_mul]; exact hlo, ?_⟩
  have h := Real.log_le_log (by exact_mod_cast (show 0 < s by omega) : 0 < (s : ℝ))
    (show (s : ℝ) ≤ ((↑(2 ^ k) : ℝ) ^ 64) by exact_mod_cast hhi.le)
  rw [Real.log_pow, Nat.cast_ofNat] at h
  push_cast
  exact h

/-- Absorb constants into half the available exponent, uniformly in the
mass parameter `R`. -/
theorem absorb_constants {k : ℕ} (hk : 0 < k) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ s : ℕ in atTop, ∀ R : ℝ, 0 ≤ R →
      Real.log s ≤ 114688 * R ^ k → 6 * (Real.log s) ^ η ≤ R := by
  let m := k * 2
  have hm : 0 < m := by unfold m; positivity
  have ht : Tendsto (fun s : ℕ ↦ Real.log s) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨1 / (m : ℝ), by positivity, ?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop ((114688 : ℝ) ^ 2 * 6 ^ m))]
    with s hs R hr hR
  change (114688 : ℝ) ^ 2 * 6 ^ m ≤ Real.log s at hs
  have hl : 0 ≤ Real.log s := le_trans (by positivity) hs
  apply le_of_pow_le_pow_left₀ hm.ne' hr
  rw [mul_pow, ← Real.rpow_mul_natCast hl, one_div, inv_mul_cancel₀ (by positivity),
    Real.rpow_one]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 114688 ^ 2 by norm_num)
  rw [← mul_assoc]
  calc
    _ ≤ Real.log s * Real.log s := mul_le_mul_of_nonneg_right hs hl
    _ ≤ (114688 * R ^ k) ^ 2 := by rw [← sq]; exact pow_le_pow_left₀ hl hR 2
    _ = _ := by rw [mul_pow, ← pow_mul]

end TruthMines.Results.RuzsaTypical
