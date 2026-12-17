module

public import TruthMines.SpinResonance.Recurrence
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public noncomputable section

namespace TruthMines.SpinResonance

open Filter Topology

variable {W R : ℝ} {K : ℕ}

theorem length_exponential (hK : 0 < K) (hs : 512*4^K ≤ W)
    (hR : 1 < R) (hB : 2048*W/K < R) :
    ∀ᶠ n in atTop, (lengthBound W K n : ℝ) ≤ R^n := by
  let B := 2048*W/K
  let C := 65536*W^2
  have hw : 0 < W := by linarith [scale_admissible hs]
  have hb : 0 < B := by unfold B; positivity
  have hr : 0 < R := by linarith
  have he : B/R < 1 := (div_lt_one hr).mpr hB
  have ht (k : ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one k
    (div_nonneg hb.le hr.le) he
  have hu (k : ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one k
    (inv_nonneg.mpr hr.le) (inv_lt_one_of_one_lt₀ hR)
  have hc : Tendsto (fun n : ℕ => (5*C) * ((n:ℝ)^2 * (B/R)^n) +
      (6*C) * ((n:ℝ)^1 * (B/R)^n) + 5*((n:ℝ)^1 * R⁻¹^n) +
      6*((n:ℝ)^0 * R⁻¹^n)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using ((((ht 2).const_mul (5*C)).add
      ((ht 1).const_mul (6*C))).add ((hu 1).const_mul 5)).add ((hu 0).const_mul 6)
  filter_upwards [hc.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have h₁ : (n:ℝ) / rate W K n = (n:ℝ) * C * B^n := by
    unfold B C rate
    rw [div_eq_mul_inv, mul_inv, ← inv_pow, inv_div, inv_div]
    ring
  have h₂ : (trials W K n : ℝ) ≤ (n:ℝ)*C*B^n + 1 := by
    rw [← h₁]
    exact (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg _) (rate_pos hK hs n).le)).le
  rw [lengthBound, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  apply le_trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  apply (div_le_one (pow_pos hr n)).mp
  apply le_trans _ hn.le
  rw [div_pow B R]
  exact le_of_eq (by ring)

theorem log_selection {P : ℕ → Prop} (hp : ∀ᶠ n in atTop, P n)
    (hK : 0 < K) (hs : 512*4^K ≤ W) (hR : 1 < R) (hB : 2048*W/K < R) :
    ∀ᶠ N : ℕ in atTop, ∃ n : ℕ, P n ∧ lengthBound W K n ≤ N ∧
      Real.log N / Real.log R < (n : ℝ) + 1 := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (hp.and (length_exponential hK hs hR hB))
  filter_upwards [eventually_ge_atTop ⌈R^n₀⌉₊] with N hN
  have h₁ : R^n₀ ≤ (N:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
  have h₂ := (one_le_pow₀ hR.le).trans h₁
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near h₂ hR
  have hh : n₀ ≤ n := by
    by_contra! h
    exact hn'.not_ge ((pow_le_pow_right₀ hR.le (Nat.succ_le_of_lt h)).trans h₁)
  obtain ⟨ha,hb⟩ := h₀ n hh
  refine ⟨n,ha,Nat.cast_le.mp (hb.trans hn),?_⟩
  have he := Real.log_lt_log (by linarith : 0 < (N:ℝ)) hn'
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at he
  exact (div_lt_iff₀ (Real.log_pos hR)).mpr he

end TruthMines.SpinResonance
