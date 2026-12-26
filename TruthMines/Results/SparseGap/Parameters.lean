module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Choosing the accuracy from the measure itself

The degree after compression costs O(k² log m) in the logarithm.
Choosing m at the scale of the inverse cube root of the log measure
avoids any initial quantitative gap assumption.
-/

@[expose] public section

namespace TruthMines.Results.SparseGap

open Real

variable {k m : ℕ}

theorem scale_choice (hk : 0 < k) {H : ℝ} (h : 0 < H)
    (hs : H < 1 / (10^19 * (k : ℝ)^6)) :
    ∃ m : ℕ, 100000 * (k : ℝ)^2 ≤ m ∧
      1 / (100000 * (m : ℝ)^3) ≤ H ∧ H < 1 / (10000 * (m : ℝ)^3) := by
  let m₀ := 100000 * k^2
  have he : ∃ n : ℕ, 1 ≤ 10000 * (n : ℝ)^3 * H := by
    obtain ⟨j,hj⟩ := exists_nat_gt (1/H)
    have h1 : (1:ℝ) ≤ j := by
      exact_mod_cast Nat.pos_of_ne_zero (show j ≠ 0 by
        rintro rfl
        simp at hj
        exact (not_lt_of_ge (by positivity)) hj)
    have h2 := le_self_pow₀ h1 (by decide : 3 ≠ 0)
    exact ⟨j, ((div_lt_iff₀ h).mp hj).le.trans
      (mul_le_mul_of_nonneg_right (by linarith) h.le)⟩
  have h0 : 10000 * (m₀ : ℝ)^3 * H < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hs
    unfold m₀
    push_cast
    linarith
  have hmin : m₀ < Nat.find he := by
    by_contra! hle
    have hu := pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hle : (Nat.find he : ℝ) ≤ m₀) 3
    exact h0.not_ge ((Nat.find_spec he).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (by norm_num)) h.le))
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt hmin).ne'
  have hge : m₀ ≤ m := by omega
  have hm1 : (1:ℝ) ≤ m := by
    have hm₀ : 0 < m₀ := by unfold m₀; positivity
    exact_mod_cast hm₀.trans_le hge
  have hm0 : (0:ℝ) < m := by linarith
  refine ⟨m,by exact_mod_cast hge,?_,?_⟩
  · have h' := Nat.find_spec he
    rw [hm,Nat.cast_succ] at h'
    have h3 := pow_le_pow_left₀ (by positivity) (show (m:ℝ)+1 ≤ 2*m by linarith) 3
    rw [div_le_iff₀ (by positivity)]
    rw [mul_comm H]
    exact h'.trans (mul_le_mul_of_nonneg_right (by linarith [pow_pos hm0 3]) h.le)
  · have h' := lt_of_not_ge (Nat.find_min he (show m < Nat.find he by omega))
    rw [lt_div_iff₀ (by positivity),mul_comm]
    exact h'

theorem degree_budget (hk : 0 < k) (hm : 100000 * (k:ℝ)^2 ≤ m)
    {d : ℕ} (hd : d ≤ 2 * (4 * m^(50*k))^k) :
    log (d+1 : ℝ) ≤ m * log m / 1000 := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm4 : 4 ≤ m := by
    exact_mod_cast (show (4:ℝ) ≤ m by nlinarith)
  have hm1 : 1 ≤ m := by omega
  have hb : 4 * m^(50*k) ≤ m^(1+50*k) := by
    rw [pow_add,pow_one]
    exact Nat.mul_le_mul_right _ hm4
  have hd' : d+1 ≤ m^(1+(1+50*k)*k) := by
    rw [pow_add,pow_one,pow_mul]
    have hE : 1 ≤ (4 * m^(50*k))^k := Nat.one_le_pow _ _ (by positivity)
    have hp := Nat.mul_le_mul hm4 (Nat.pow_le_pow_left hb k)
    omega
  have hl := log_le_log (by positivity : 0 < (d:ℝ)+1)
    (by exact_mod_cast hd' : (d:ℝ)+1 ≤ (m:ℝ)^(1+(1+50*k)*k))
  rw [log_pow] at hl
  push_cast at hl
  apply hl.trans
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (by nlinarith)
    (log_nonneg (by exact_mod_cast hm1))

private lemma truncation_budget {x : ℝ} (hx : 1 ≤ x) (hk : 0 < k) :
    (x^2)^2 / (x^(50*k) * ((1/x^8)^k)^4) ≤ 1 / x^7 := by
  have h0 : 0 < x := by linarith
  rw [div_pow,one_pow,div_pow,one_pow,← pow_mul,← pow_mul,← pow_mul]
  field_simp
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ hx (by omega)

theorem error_budget (hk : 0 < k) (hm : 100000 * (k:ℝ)^2 ≤ m) :
    72 * (k:ℝ)^2 * (1 / (m:ℝ)^8) +
      ((m:ℝ)^2)^2 / (↑(m^(50*k)) * ((1/(m:ℝ)^8)^k)^4) ≤
        1 / (1000000 * (m : ℝ)^3) := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (100000:ℝ) ≤ m := by nlinarith
  have hm1 : (1:ℝ) ≤ m := by linarith
  have hm0 : (0:ℝ) < m := by linarith
  rw [Nat.cast_pow]
  apply le_trans (add_le_add le_rfl (truncation_budget hm1 hk))
  have h₁ : 72 * (k:ℝ)^2 * (1/(m:ℝ)^8) ≤ 1/(m:ℝ)^7 := by
    field_simp
    linarith
  apply le_trans (add_le_add h₁ le_rfl)
  field_simp
  linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100000) hm' 4]

end TruthMines.Results.SparseGap
