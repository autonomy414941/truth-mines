module

public import TruthMines.Results.QuarticDelPezzoD4Manin.HyperbolaSieve

/-!
# `σ = 19 / 20` Absolute Convergence of `h_d` and Global Adic Euler Product Identification

This module proves that on every good odd prime `p ∤ 2 d`, the Tamagawa Dirichlet cofactor
`h_d = A_d * M_d⁻¹` (the Dirichlet convolution of `afA d` with the local degree-`16` inverse factor
`afMInv d`) vanishes at `k = 1` (`h_d(p) = 0`) and satisfies `|h_d(p²)| ≤ 3`,
`|h_d(p³)| ≤ 4 p`, and `|h_d(p⁴)| ≤ 21 p²`, so that the `σ = 19 / 20`-normalized ratios satisfy
`|h_d(p^k)| / (p^k)^{19/20} = O(p^{-6/5})` for `1 ≤ k ≤ 4`; combined with uniform
polynomial-geometric bounds across all prime powers `p^k` (`∑_{k ≥ 5} |h_d(p^k)| / (p^k)^{19/20} = O(p^{-6/5})`),
this yields `σ = 19 / 20` absolute convergence `∑' m, |h_d(m)| / m^{19/20} < ∞` and the global
Euler product identity `∑' m, h_d(m) / m = eulerProductAdic d`.
-/

@[expose] public section

open Filter MeasureTheory Set Finset Real ArithmeticFunction
open scoped Topology ENNReal Classical ArithmeticFunction.Moebius ArithmeticFunction.omega

noncomputable section

namespace QuarticDelPezzoD4Manin

/-! ### Section 2B: `σ = 19 / 20` Absolute Convergence of `h_d` and Global Euler Product -/

private lemma afFInv_prime_pow_closed (d : ℤ) {p : ℕ} (hp : p.Prime) :
    (∀ i : ℕ, afF1Inv (p ^ i) = if i = 0 then 1 else if i = 2 then -(p : ℝ) else 0) ∧
    (∀ i : ℕ, afF2Inv (p ^ i) = if i = 0 then 1 else if i = 2 then -(p : ℝ) else 0) ∧
    (∀ i : ℕ, afF3Inv d (p ^ i) =
      if i = 0 then 1 else if i = 2 then -(quadChar d p : ℝ) * (p : ℝ) else 0) ∧
    (∀ i : ℕ, afF4Inv (p ^ i) = if i = 0 then 1 else if i = 3 then -(p : ℝ) ^ 2 else 0) ∧
    (∀ i : ℕ, afF5Inv d (p ^ i) =
      if i = 0 then 1 else if i = 3 then -(quadChar d p : ℝ) * (p : ℝ) ^ 2 else 0) ∧
    (∀ i : ℕ, afF6Inv (p ^ i) = if i = 0 then 1 else if i = 4 then -(p : ℝ) ^ 3 else 0) := by
  rcases afFInv_prime_pow_data d hp with
    ⟨hf1_0, _, hf3_0, hf4_0, hf5_0, hf6_0, _, _, _, _, _⟩
  have hq1 : quadChar d 1 = 1 := by unfold quadChar; simp
  have h1 : ∀ i : ℕ, afF1Inv (p ^ i) = if i = 0 then 1 else if i = 2 then -(p : ℝ) else 0 := by
    intro i
    by_cases hi : 2 < i
    · have h0 : i ≠ 0 := by omega
      have h2 : i ≠ 2 := by omega
      simp only [h0, h2, ↓reduceIte, hf1_0 i hi]
    · have hle : i ≤ 2 := Nat.le_of_not_lt hi
      interval_cases i
      · unfold afF1Inv
        rw [powPush_prime_pow (by norm_num) _ hp 0]
        simp [afMulMuId]
      · unfold afF1Inv
        rw [powPush_prime_pow (by norm_num) _ hp 1]
        simp
      · unfold afF1Inv
        rw [powPush_prime_pow (by norm_num) _ hp 2]
        simp [afMulMuId, hp.ne_zero, moebius_apply_prime hp]
  have h3 : ∀ i : ℕ, afF3Inv d (p ^ i) =
      if i = 0 then 1 else if i = 2 then -(quadChar d p : ℝ) * (p : ℝ) else 0 := by
    intro i
    by_cases hi : 2 < i
    · have h0 : i ≠ 0 := by omega
      have h2 : i ≠ 2 := by omega
      simp only [h0, h2, ↓reduceIte, hf3_0 i hi]
    · have hle : i ≤ 2 := Nat.le_of_not_lt hi
      interval_cases i
      · unfold afF3Inv
        rw [powPush_prime_pow (by norm_num) _ hp 0]
        simp [afMulMuChiId, hq1]
      · unfold afF3Inv
        rw [powPush_prime_pow (by norm_num) _ hp 1]
        simp
      · unfold afF3Inv
        rw [powPush_prime_pow (by norm_num) _ hp 2]
        simp [afMulMuChiId, hp.ne_zero, moebius_apply_prime hp]
  have h4 : ∀ i : ℕ, afF4Inv (p ^ i) = if i = 0 then 1 else if i = 3 then -(p : ℝ) ^ 2 else 0 := by
    intro i
    by_cases hi : 3 < i
    · have h0 : i ≠ 0 := by omega
      have h3' : i ≠ 3 := by omega
      simp only [h0, h3', ↓reduceIte, hf4_0 i hi]
    · have hle : i ≤ 3 := Nat.le_of_not_lt hi
      interval_cases i <;> unfold afF4Inv <;>
        rw [powPush_prime_pow (by norm_num) _ hp _] <;>
        simp [afMulMuId, hp.ne_zero, moebius_apply_prime hp]
  have h5 : ∀ i : ℕ, afF5Inv d (p ^ i) =
      if i = 0 then 1 else if i = 3 then -(quadChar d p : ℝ) * (p : ℝ) ^ 2 else 0 := by
    intro i
    by_cases hi : 3 < i
    · have h0 : i ≠ 0 := by omega
      have h3' : i ≠ 3 := by omega
      simp only [h0, h3', ↓reduceIte, hf5_0 i hi]
    · have hle : i ≤ 3 := Nat.le_of_not_lt hi
      interval_cases i <;> unfold afF5Inv <;>
        rw [powPush_prime_pow (by norm_num) _ hp _] <;>
        simp [afMulMuChiId, hq1, hp.ne_zero, moebius_apply_prime hp]
  have h6 : ∀ i : ℕ, afF6Inv (p ^ i) = if i = 0 then 1 else if i = 4 then -(p : ℝ) ^ 3 else 0 := by
    intro i
    by_cases hi : 4 < i
    · have h0 : i ≠ 0 := by omega
      have h4' : i ≠ 4 := by omega
      simp only [h0, h4', ↓reduceIte, hf6_0 i hi]
    · have hle : i ≤ 4 := Nat.le_of_not_lt hi
      interval_cases i <;> unfold afF6Inv <;>
        rw [powPush_prime_pow (by norm_num) _ hp _] <;>
        simp [afMulMuId, hp.ne_zero, moebius_apply_prime hp]
  exact ⟨h1, h1, h3, h4, h5, h6⟩

private lemma afMInv_prime_pow_low_and_bound (d : ℤ) {p : ℕ} (hp : p.Prime) :
    let χ : ℝ := (quadChar d p : ℝ)
    afMInv d 1 = 1 ∧
    afMInv d p = 0 ∧
    afMInv d (p ^ 2) = -(2 + χ) * (p : ℝ) ∧
    afMInv d (p ^ 3) = -(1 + χ) * (p : ℝ) ^ 2 ∧
    afMInv d (p ^ 4) = (1 + 2 * χ) * (p : ℝ) ^ 2 - (p : ℝ) ^ 3 ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ 16 → |afMInv d (p ^ j)| ≤ 144 * (p : ℝ) ^ (j - 1)) ∧
    (∀ j : ℕ, 5 ≤ j → j ≤ 16 → |afMInv d (p ^ j)| ≤ 144 * (p : ℝ) ^ (j - 2)) := by
  intro χ
  rcases afFInv_prime_pow_closed d hp with ⟨h1, h2, h3, h4, h5, h6⟩
  rcases afFInv_prime_pow_data d hp with
    ⟨hf1_0, hf2_0, hf3_0, hf4_0, hf5_0, hf6_0, _, _, _, _, _⟩
  have hc12 := (cauchy_bounded_prime_pow hp hf1_0 hf2_0).1
  have hcB2 := (cauchy_bounded_prime_pow hp hc12 hf3_0).1
  have hcB3 := (cauchy_bounded_prime_pow hp hf4_0 hf5_0).1
  have h12_eval : ∀ k : ℕ, (afF1Inv * afF2Inv) (p ^ k) =
      if k = 0 then 1 else if k = 2 then -2 * (p : ℝ) else if k = 4 then (p : ℝ) ^ 2 else 0 := by
    intro k
    by_cases hk : 4 < k
    · have h0 : k ≠ 0 := by omega
      have h2' : k ≠ 2 := by omega
      have h4' : k ≠ 4 := by omega
      simp only [h0, h2', h4', ↓reduceIte, hc12 k (by omega)]
    · have hle : k ≤ 4 := Nat.le_of_not_lt hk
      rw [af_mul_prime_pow afF1Inv afF2Inv hp k]
      interval_cases k <;>
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.reduceSub, h1, h2] <;> norm_num <;> ring
  have hB2_eval : ∀ a : ℕ, afB2Inv d (p ^ a) =
      if a = 0 then 1
      else if a = 2 then -(2 + χ) * (p : ℝ)
      else if a = 4 then (1 + 2 * χ) * (p : ℝ) ^ 2
      else if a = 6 then -χ * (p : ℝ) ^ 3
      else 0 := by
    intro a
    by_cases ha : 6 < a
    · have h0 : a ≠ 0 := by omega
      have ha2 : a ≠ 2 := by omega
      have ha4 : a ≠ 4 := by omega
      have ha6 : a ≠ 6 := by omega
      unfold afB2Inv
      simp only [h0, ha2, ha4, ha6, ↓reduceIte, hcB2 a (by omega)]
    · have hle : a ≤ 6 := Nat.le_of_not_lt ha
      unfold afB2Inv
      rw [af_mul_prime_pow (afF1Inv * afF2Inv) (afF3Inv d) hp a]
      interval_cases a <;>
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.reduceSub, h12_eval, h3] <;>
        dsimp only [χ] <;> norm_num <;> ring
  have hB3_eval : ∀ b : ℕ, afB3Inv d (p ^ b) =
      if b = 0 then 1
      else if b = 3 then -(1 + χ) * (p : ℝ) ^ 2
      else if b = 6 then χ * (p : ℝ) ^ 4
      else 0 := by
    intro b
    by_cases hb : 6 < b
    · have h0 : b ≠ 0 := by omega
      have hb3 : b ≠ 3 := by omega
      have hb6 : b ≠ 6 := by omega
      unfold afB3Inv
      simp only [h0, hb3, hb6, ↓reduceIte, hcB3 b (by omega)]
    · have hle : b ≤ 6 := Nat.le_of_not_lt hb
      unfold afB3Inv
      rw [af_mul_prime_pow afF4Inv (afF5Inv d) hp b]
      interval_cases b <;>
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.reduceSub, h4, h5] <;>
        dsimp only [χ] <;> norm_num <;> ring
  have hB23_low : ∀ m : ℕ, m ≤ 4 → (afB2Inv d * afB3Inv d) (p ^ m) =
      if m = 0 then 1
      else if m = 2 then -(2 + χ) * (p : ℝ)
      else if m = 3 then -(1 + χ) * (p : ℝ) ^ 2
      else if m = 4 then (1 + 2 * χ) * (p : ℝ) ^ 2
      else 0 := by
    intro m hm
    rw [af_mul_prime_pow (afB2Inv d) (afB3Inv d) hp m]
    interval_cases m <;>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.reduceSub, hB2_eval, hB3_eval] <;>
      norm_num
  have hM_low : ∀ j : ℕ, j ≤ 4 → afMInv d (p ^ j) =
      if j = 0 then 1
      else if j = 2 then -(2 + χ) * (p : ℝ)
      else if j = 3 then -(1 + χ) * (p : ℝ) ^ 2
      else if j = 4 then (1 + 2 * χ) * (p : ℝ) ^ 2 - (p : ℝ) ^ 3
      else 0 := by
    have h23_0 := hB23_low 0 (by omega)
    have h23_1 := hB23_low 1 (by omega)
    have h23_2 := hB23_low 2 (by omega)
    have h23_3 := hB23_low 3 (by omega)
    have h23_4 := hB23_low 4 (by omega)
    intro j hj
    unfold afMInv afB4Inv
    rw [af_mul_prime_pow (afB2Inv d * afB3Inv d) afF6Inv hp j]
    interval_cases j
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub,
        h23_0, h6]; norm_num
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub,
        h23_0, h23_1, h6]; norm_num
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub,
        h23_0, h23_1, h23_2, h6]; norm_num
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub,
        h23_0, h23_1, h23_2, h23_3, h6]; norm_num
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub,
        h23_0, h23_1, h23_2, h23_3, h23_4, h6]; norm_num; ring
  have hχ_le : |χ| ≤ 1 := abs_quadChar_le_one d p
  have hχ_bounds : -1 ≤ χ ∧ χ ≤ 1 := abs_le.mp hχ_le
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hB2_bd : ∀ a : ℕ, |afB2Inv d (p ^ a)| ≤
      if a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6 then 3 * (p : ℝ) ^ (a / 2) else 0 := by
    intro a
    rw [hB2_eval a]
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    rcases eq_or_ne a 2 with rfl | ha2
    · simp only [ha0, ↓reduceIte, true_or, or_true, show 2 / 2 = 1 by rfl, pow_one,
        abs_mul, abs_neg, abs_of_nonneg hp_nn]
      have : |2 + χ| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact mul_le_mul_of_nonneg_right this hp_nn
    rcases eq_or_ne a 4 with rfl | ha4
    · simp only [ha0, ha2, ↓reduceIte, true_or, or_true, show 4 / 2 = 2 by rfl,
        abs_mul, abs_of_nonneg (pow_nonneg hp_nn 2)]
      have : |1 + 2 * χ| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact mul_le_mul_of_nonneg_right this (pow_nonneg hp_nn 2)
    rcases eq_or_ne a 6 with rfl | ha6
    · simp only [ha0, ha2, ha4, ↓reduceIte, or_true, show 6 / 2 = 3 by rfl,
        abs_mul, abs_neg, abs_of_nonneg (pow_nonneg hp_nn 3)]
      calc |χ| * (p : ℝ) ^ 3 ≤ 1 * (p : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right hχ_le (pow_nonneg hp_nn 3)
        _ ≤ 3 * (p : ℝ) ^ 3 := by linarith [pow_nonneg hp_nn 3]
    · simp [ha0, ha2, ha4, ha6]
  have hB3_bd : ∀ b : ℕ, |afB3Inv d (p ^ b)| ≤
      if b = 0 ∨ b = 3 ∨ b = 6 then 2 * (p : ℝ) ^ (2 * (b / 3)) else 0 := by
    intro b
    rw [hB3_eval b]
    rcases eq_or_ne b 0 with rfl | hb0
    · simp
    rcases eq_or_ne b 3 with rfl | hb3
    · simp only [hb0, ↓reduceIte, true_or, or_true, show 2 * (3 / 3) = 2 by rfl,
        abs_mul, abs_neg, abs_of_nonneg (pow_nonneg hp_nn 2)]
      have : |1 + χ| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact mul_le_mul_of_nonneg_right this (pow_nonneg hp_nn 2)
    rcases eq_or_ne b 6 with rfl | hb6
    · simp only [hb0, hb3, ↓reduceIte, or_true, show 2 * (6 / 3) = 4 by rfl,
        abs_mul, abs_of_nonneg (pow_nonneg hp_nn 4)]
      calc |χ| * (p : ℝ) ^ 4 ≤ 1 * (p : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right hχ_le (pow_nonneg hp_nn 4)
        _ ≤ 2 * (p : ℝ) ^ 4 := by linarith [pow_nonneg hp_nn 4]
    · simp [hb0, hb3, hb6]
  have hB4_bd : ∀ c : ℕ, |afB4Inv (p ^ c)| ≤
      if c = 0 ∨ c = 4 then (p : ℝ) ^ (3 * (c / 4)) else 0 := by
    intro c
    unfold afB4Inv
    rw [h6 c]
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    rcases eq_or_ne c 4 with rfl | hc4
    · simp [abs_of_nonneg (pow_nonneg hp_nn 3)]
    · simp [hc0, hc4]
  have hgen_bd : ∀ j δ : ℕ, δ ≤ j → j ≤ 16 →
      (∀ a b c : ℕ, (a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6) →
        (b = 0 ∨ b = 3 ∨ b = 6) → (c = 0 ∨ c = 4) →
        a + b + c = j → a / 2 + 2 * (b / 3) + 3 * (c / 4) ≤ j - δ) →
      |afMInv d (p ^ j)| ≤ 144 * (p : ℝ) ^ (j - δ) := by
    intro j δ _hjδ hj16 hexp
    unfold afMInv
    rw [af_mul_prime_pow (afB2Inv d * afB3Inv d) afB4Inv hp j]
    -- Triple sum bound: at most (j + 1) ≤ 17 outer indices? Wait: filter to valid c ∈ {0, 4} and b ∈ {0, 3, 6}!
    have htriple :
        |∑ c ∈ Finset.range (j + 1), (afB2Inv d * afB3Inv d) (p ^ (j - c)) * afB4Inv (p ^ c)| ≤
          ∑ c ∈ ({0, 4} : Finset ℕ),
            ∑ b ∈ ({0, 3, 6} : Finset ℕ),
              6 * (p : ℝ) ^ (j - δ) := by
      calc |∑ c ∈ Finset.range (j + 1), (afB2Inv d * afB3Inv d) (p ^ (j - c)) * afB4Inv (p ^ c)|
          ≤ ∑ c ∈ Finset.range (j + 1),
              |(afB2Inv d * afB3Inv d) (p ^ (j - c))| * |afB4Inv (p ^ c)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
            rw [abs_mul]
        _ ≤ ∑ c ∈ ({0, 4} : Finset ℕ),
              (if c ≤ j then |(afB2Inv d * afB3Inv d) (p ^ (j - c))| * (p : ℝ) ^ (3 * (c / 4))
               else 0) := by
            -- Restrict range (j+1) to range (j+1) ∩ {0, 4}:
            have hsub : (Finset.range (j + 1)).filter (fun c => c = 0 ∨ c = 4) ⊆ ({0, 4} : Finset ℕ) := by
              intro c hc
              rcases (Finset.mem_filter.mp hc).2 with rfl | rfl <;> simp
            calc ∑ c ∈ Finset.range (j + 1),
                    |(afB2Inv d * afB3Inv d) (p ^ (j - c))| * |afB4Inv (p ^ c)|
                ≤ ∑ c ∈ Finset.range (j + 1),
                    |(afB2Inv d * afB3Inv d) (p ^ (j - c))| *
                      (if c = 0 ∨ c = 4 then (p : ℝ) ^ (3 * (c / 4)) else 0) :=
                  Finset.sum_le_sum fun c _ =>
                    mul_le_mul_of_nonneg_left (hB4_bd c) (abs_nonneg _)
              _ = ∑ c ∈ (Finset.range (j + 1)).filter (fun c => c = 0 ∨ c = 4),
                    |(afB2Inv d * afB3Inv d) (p ^ (j - c))| * (p : ℝ) ^ (3 * (c / 4)) := by
                  simp_rw [mul_ite, mul_zero,
                    Finset.sum_filter (p := fun c : ℕ => c = 0 ∨ c = 4)]
              _ = ∑ c ∈ (Finset.range (j + 1)).filter (fun c => c = 0 ∨ c = 4),
                    (if c ≤ j then |(afB2Inv d * afB3Inv d) (p ^ (j - c))| * (p : ℝ) ^ (3 * (c / 4))
                     else 0) := by
                  refine Finset.sum_congr rfl fun c hc => ?_
                  have hcj : c ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hc).1)
                  simp [hcj]
              _ ≤ ∑ c ∈ ({0, 4} : Finset ℕ),
                    (if c ≤ j then |(afB2Inv d * afB3Inv d) (p ^ (j - c))| * (p : ℝ) ^ (3 * (c / 4))
                     else 0) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
                    split_ifs <;> positivity
        _ ≤ ∑ c ∈ ({0, 4} : Finset ℕ),
              ∑ b ∈ ({0, 3, 6} : Finset ℕ), 6 * (p : ℝ) ^ (j - δ) := by
            refine Finset.sum_le_sum fun c hc_mem => ?_
            have hc_or : c = 0 ∨ c = 4 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
              exact hc_mem
            by_cases hcj : c ≤ j
            · simp only [hcj, ↓reduceIte]
              set m := j - c
              rw [af_mul_prime_pow (afB2Inv d) (afB3Inv d) hp m]
              have hsub_b : (Finset.range (m + 1)).filter (fun b => b = 0 ∨ b = 3 ∨ b = 6) ⊆
                  ({0, 3, 6} : Finset ℕ) := by
                intro b hb
                rcases (Finset.mem_filter.mp hb).2 with rfl | rfl | rfl <;> simp
              calc (|∑ b ∈ Finset.range (m + 1), afB2Inv d (p ^ (m - b)) * afB3Inv d (p ^ b)|) *
                      (p : ℝ) ^ (3 * (c / 4))
                  ≤ (∑ b ∈ Finset.range (m + 1),
                      |afB2Inv d (p ^ (m - b))| *
                        (if b = 0 ∨ b = 3 ∨ b = 6 then 2 * (p : ℝ) ^ (2 * (b / 3)) else 0)) *
                      (p : ℝ) ^ (3 * (c / 4)) := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_left (hB3_bd b) (abs_nonneg _)
                _ = ∑ b ∈ (Finset.range (m + 1)).filter (fun b => b = 0 ∨ b = 3 ∨ b = 6),
                      |afB2Inv d (p ^ (m - b))| * (2 * (p : ℝ) ^ (2 * (b / 3))) *
                        (p : ℝ) ^ (3 * (c / 4)) := by
                    rw [← Finset.sum_mul]
                    congr 1
                    simp_rw [mul_ite, mul_zero,
                      Finset.sum_filter (p := fun b : ℕ => b = 0 ∨ b = 3 ∨ b = 6)]
                _ ≤ ∑ _b ∈ (Finset.range (m + 1)).filter (fun b => b = 0 ∨ b = 3 ∨ b = 6),
                      6 * (p : ℝ) ^ (j - δ) := by
                    refine Finset.sum_le_sum fun b hb_flt => ?_
                    rcases Finset.mem_filter.mp hb_flt with ⟨hb_rng, hb_or⟩
                    have hbm : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb_rng)
                    set a := m - b
                    by_cases ha_or : a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6
                    · have habc : a + b + c = j := by omega
                      have hexp_le := hexp a b c ha_or hb_or hc_or habc
                      have hpow_le : (p : ℝ) ^ (a / 2 + 2 * (b / 3) + 3 * (c / 4)) ≤
                          (p : ℝ) ^ (j - δ) :=
                        pow_le_pow_right₀ hp1 hexp_le
                      calc |afB2Inv d (p ^ a)| * (2 * (p : ℝ) ^ (2 * (b / 3))) *
                              (p : ℝ) ^ (3 * (c / 4))
                          ≤ (3 * (p : ℝ) ^ (a / 2)) * (2 * (p : ℝ) ^ (2 * (b / 3))) *
                              (p : ℝ) ^ (3 * (c / 4)) := by
                            refine mul_le_mul_of_nonneg_right
                              (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
                            have := hB2_bd a
                            simpa [ha_or] using this
                        _ = 6 * (p : ℝ) ^ (a / 2 + 2 * (b / 3) + 3 * (c / 4)) := by
                            rw [pow_add, pow_add]; ring
                        _ ≤ 6 * (p : ℝ) ^ (j - δ) :=
                            mul_le_mul_of_nonneg_left hpow_le (by norm_num)
                    · have h0 : |afB2Inv d (p ^ a)| ≤ 0 := by
                        have := hB2_bd a; simpa [ha_or] using this
                      have h0' : |afB2Inv d (p ^ a)| = 0 := le_antisymm h0 (abs_nonneg _)
                      rw [h0', zero_mul, zero_mul]
                      positivity
                _ ≤ ∑ _b ∈ ({0, 3, 6} : Finset ℕ), 6 * (p : ℝ) ^ (j - δ) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub_b fun _ _ _ => by positivity
            · simp only [hcj, ↓reduceIte]
              exact Finset.sum_nonneg fun _ _ => by positivity
    have hcard_c : #({0, 4} : Finset ℕ) ≤ 2 := by decide
    have hcard_b : #({0, 3, 6} : Finset ℕ) ≤ 3 := by decide
    calc |∑ c ∈ Finset.range (j + 1), (afB2Inv d * afB3Inv d) (p ^ (j - c)) * afB4Inv (p ^ c)|
        ≤ ∑ _c ∈ ({0, 4} : Finset ℕ), ∑ _b ∈ ({0, 3, 6} : Finset ℕ), 6 * (p : ℝ) ^ (j - δ) := htriple
      _ = (#({0, 4} : Finset ℕ) : ℝ) * ((#({0, 3, 6} : Finset ℕ) : ℝ) * (6 * (p : ℝ) ^ (j - δ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (3 * (6 * (p : ℝ) ^ (j - δ))) := by
          have hc2 : (#({0, 4} : Finset ℕ) : ℝ) ≤ 2 := by exact_mod_cast hcard_c
          have hb3 : (#({0, 3, 6} : Finset ℕ) : ℝ) ≤ 3 := by exact_mod_cast hcard_b
          exact mul_le_mul hc2
            (mul_le_mul_of_nonneg_right hb3 (by positivity)) (by positivity) (by norm_num)
      _ ≤ 144 * (p : ℝ) ^ (j - δ) := by linarith [pow_nonneg hp_nn (j - δ)]
  refine ⟨by simpa using hM_low 0 (by omega),
    by simpa using hM_low 1 (by omega),
    by simpa using hM_low 2 (by omega),
    by simpa using hM_low 3 (by omega),
    by simpa using hM_low 4 (by omega),
    fun j hj2 hj16 => hgen_bd j 1 (by omega) hj16 (fun a b c ha hb hc habc => by omega),
    fun j hj5 hj16 => hgen_bd j 2 (by omega) hj16 (fun a b c ha hb hc habc => by omega)⟩

private lemma localExponentWeight_le_div_mul_resCount (d : ℤ) {p : ℕ} (hp : p.Prime)
    (eg ew1 ev2 ey1 ey2 : ℕ) :
    localExponentWeight d p eg ew1 ev2 ey1 ey2 ≤
      ((resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) 1 : ℕ) : ℝ) /
        ((p : ℝ) ^ (ew1 + ev2 + ey1 + ey2)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have h1m_le : (if eg + ew1 + ev2 + ey1 = 0 then (1 : ℝ) else 1 - (p : ℝ)⁻¹) ≤ 1 := by
    split_ifs
    · exact le_rfl
    · linarith [inv_pos.mpr hp_pos]
  have h1m_nn : 0 ≤ (if eg + ew1 + ev2 + ey1 = 0 then (1 : ℝ) else 1 - (p : ℝ)⁻¹) := by
    split_ifs
    · norm_num
    · have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp.pos
      have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
      linarith
  have hsub_le :
      ((resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) 1 : ℝ) -
        if ew1 + ev2 + ey2 = 0 then 0
        else (resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) p : ℝ) / (p : ℝ)) ≤
      (resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) 1 : ℝ) := by
    split_ifs <;> linarith [div_nonneg (Nat.cast_nonneg
      (resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) p)) hp_pos.le]
  unfold localExponentWeight
  have hinv_nn : 0 ≤ (1 : ℝ) / ((p : ℝ) ^ (ew1 + ev2 + ey1 + ey2)) := by positivity
  rw [mul_assoc]
  conv_rhs => rw [div_eq_inv_mul, ← one_div]
  refine mul_le_mul_of_nonneg_left ?_ hinv_nn
  calc (if eg + ew1 + ev2 + ey1 = 0 then (1 : ℝ) else 1 - (p : ℝ)⁻¹) *
          ((resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) 1 : ℝ) -
            if ew1 + ev2 + ey2 = 0 then 0
            else (resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) p : ℝ) / (p : ℝ))
      ≤ (if eg + ew1 + ev2 + ey1 = 0 then (1 : ℝ) else 1 - (p : ℝ)⁻¹) *
          (resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) 1 : ℝ) :=
        mul_le_mul_of_nonneg_left hsub_le h1m_nn
    _ ≤ 1 * (resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) 1 : ℝ) :=
        mul_le_mul_of_nonneg_right h1m_le (Nat.cast_nonneg _)
    _ = (resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) 1 : ℝ) := one_mul _

private lemma afA_good_prime_pow_low_and_tail {d : ℤ} (hd : d ≠ 0) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpd : ¬ ((p : ℤ) ∣ d)) :
    let χ : ℝ := (quadChar d p : ℝ)
    let ρ : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 20)
    afA d 1 = 1 ∧
    afA d p = 0 ∧
    afA d (p ^ 2) = (2 + χ) * ((p : ℝ) - 1) ∧
    afA d (p ^ 3) = (1 + χ) * ((p : ℝ) - 1) ^ 2 ∧
    afA d (p ^ 4) = (p : ℝ) ^ 3 - (p : ℝ) ∧
    (∀ l : ℕ, 2 ≤ l →
      |afA d (p ^ l)| / (((p ^ l : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) ≤
        (p : ℝ) ^ (-(3 : ℝ) / 5) * (2 * ((l : ℝ) + 1) ^ 5 * ρ ^ l)) ∧
    (∀ l : ℕ, 5 ≤ l →
      |afA d (p ^ l)| / (((p ^ l : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) ≤
        (p : ℝ) ^ (-(6 : ℝ) / 5) * (2 * ((l : ℝ) + 1) ^ 5 * ρ ^ l)) := by
  intro χ ρ
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpm0 : ¬ (p ∣ squarePart d) := by
    intro hdvd
    apply hpd
    refine dvd_trans ?_ (sq_squarePart_dvd d)
    have hnat : p ∣ (squarePart d) ^ 2 := dvd_trans hdvd (dvd_pow_self _ (by norm_num))
    exact_mod_cast hnat
  have hsp0 : squarePart d = p ^ 0 * squarePart d := by simp
  have hdEff1 : dEff d 1 = d := by unfold dEff; simp
  have hnsq0 : ¬ ((p : ℤ) ^ 2 ∣ dEff d (p ^ 0)) := by
    rw [pow_zero, hdEff1]
    intro h2
    exact hpd (dvd_trans ⟨(p : ℤ), sq (p : ℤ)⟩ h2)
  have hχ_le : |χ| ≤ 1 := abs_quadChar_le_one d p
  have h1pχ_nn : 0 ≤ 1 + χ := by linarith [(abs_le.mp hχ_le).1]
  have h1pχ_le2 : 1 + χ ≤ 2 := by linarith [(abs_le.mp hχ_le).2]
  have hqrc_good : ∀ a : ℕ, 1 ≤ a → (quadRootCount d (p ^ a) : ℝ) = 1 + χ := by
    intro a ha
    rw [quadRootCount_prime_pow_of_odd_not_dvd hp hp2 hpd ha,
      quadRootCount_prime_of_odd_not_dvd hp hp2 hpd]
    dsimp [χ]
    rw [quadChar_eq_jacobiSym_of_coprime hd (coprime_four_mul_of_odd_not_dvd hp hp2 hpd)]
  have hres_one : resCountY3 d 1 1 1 1 1 = 1 := by
    have hr := resCountY3_of_ey1_zero d hp 1 1 0 0
    simpa [quadRootCount_one] using hr
  have hres_ey2_1 : ∀ ey2 : ℕ, resCountY3 d 1 1 1 (p ^ ey2) 1 = 1 := by
    intro ey2
    have hr := resCountY3_of_ey1_zero d hp 1 (p ^ ey2) 0 0
    simpa [quadRootCount_one] using hr
  have hres_ey2_p : ∀ ey2 : ℕ, 1 ≤ ey2 → resCountY3 d 1 1 1 (p ^ ey2) p = 1 := by
    intro ey2 hey2
    have hr := resCountY3_of_ey1_zero d hp 1 (p ^ ey2) 0 1
    simp only [pow_zero, pow_one, add_zero] at hr
    have hdvd : ((p ^ 1 : ℕ) : ℤ) ∣ dEff d 1 * (p ^ ey2 : ℤ) ^ 2 := by
      refine dvd_mul_of_dvd_right ?_ _
      have hnat : p ^ 1 ∣ (p ^ ey2) ^ 2 := by rw [← pow_mul]; exact pow_dvd_pow p (by omega)
      exact_mod_cast hnat
    have hq := quadRootCount_of_dvd_prime_pow hp hdvd
    simp only [pow_one, show 1 / 2 = 0 by rfl, pow_zero] at hq
    exact hr.trans hq
  -- Helper: keep E5 opaque as `goodE5 l` so rewriting never unfolds `range (l+1)^5`!
  let goodE5 : ℕ → Finset (ℕ × ℕ × ℕ × ℕ × ℕ) := fun l =>
    let R := Finset.range (l + 1)
    (R ×ˢ (R ×ˢ (R ×ˢ (R ×ˢ R)))).filter fun e : ℕ × ℕ × ℕ × ℕ × ℕ =>
      e.1 ≤ 0 ∧ (e.1 < 0 → e.2.1 = 0) ∧ e.2.2.1 ≤ 1 ∧
      2 * e.1 + 4 * e.2.1 + 3 * e.2.2.1 + 2 * e.2.2.2.1 + 2 * e.2.2.2.2 = l
  have ht_good : ∀ l : ℕ,
      torsorCoeff d (p ^ l) =
        ∑ e ∈ goodE5 l, localExponentWeight d p e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 :=
    fun l => torsorCoeff_prime_pow_eq d hp hpm0 hsp0 l
  -- Evaluate afA d 1 = 1:
  have hA0 : afA d 1 = 1 := (isMultiplicative_afA d).map_one
  -- Evaluate afA d p = 0:
  have hA1 : afA d p = 0 := by
    have ht1 := ht_good 1
    have hemp : goodE5 1 = ∅ := by
      ext ⟨eg, ew1, ev2, ey1, ey2⟩
      simp only [goodE5, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.sum_empty, pow_one] at ht1
    unfold afA
    simp [ht1]
  -- Evaluate afA d (p^2) = (2 + χ) * (p - 1):
  have hA2 : afA d (p ^ 2) = (2 + χ) * ((p : ℝ) - 1) := by
    have ht2 := ht_good 2
    have hset2 : goodE5 2 = {(0, 0, 0, 1, 0), (0, 0, 0, 0, 1)} := by
      ext ⟨eg, ew1, ev2, ey1, ey2⟩
      simp only [goodE5, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [hset2, Finset.sum_insert (by simp), Finset.sum_singleton] at ht2
    have hw10 : localExponentWeight d p 0 0 0 1 0 =
        (1 / (p : ℝ)) * (1 - (p : ℝ)⁻¹) * (1 + χ) := by
      unfold localExponentWeight
      have hr1 := resCountY3_eq_quadRootCount_of_ey1_pos hp hnsq0 (ev2 := 0) (ey1 := 1) (δ := 0) le_rfl
      simp only [pow_zero, pow_one, hdEff1] at hr1
      rw [show p ^ 0 = 1 from rfl, show p ^ 1 = p from pow_one p, hr1, hqrc_good 2 (by omega)]
      norm_num
    have hw01 : localExponentWeight d p 0 0 0 0 1 =
        (1 / (p : ℝ)) * (1 - (p : ℝ)⁻¹) := by
      unfold localExponentWeight
      have hr1 := hres_ey2_1 1
      have hrp := hres_ey2_p 1 le_rfl
      rw [pow_one] at hr1 hrp
      rw [show p ^ 0 = 1 from rfl, show p ^ 1 = p from pow_one p, hr1, hrp]
      simp only [Nat.cast_one]
      norm_num
    unfold afA
    simp only [ArithmeticFunction.coe_mk, ht2, hw10, hw01, Nat.cast_pow]
    field_simp [hp_ne]
    ring
  -- Evaluate afA d (p^3) = (1 + χ) * (p - 1)^2:
  have hA3 : afA d (p ^ 3) = (1 + χ) * ((p : ℝ) - 1) ^ 2 := by
    have ht3 := ht_good 3
    have hset3 : goodE5 3 = {(0, 0, 1, 0, 0)} := by
      ext ⟨eg, ew1, ev2, ey1, ey2⟩
      simp only [goodE5, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [hset3, Finset.sum_singleton] at ht3
    have hw3 : localExponentWeight d p 0 0 1 0 0 =
        (1 / (p : ℝ)) * (1 - (p : ℝ)⁻¹) * ((1 + χ) - (1 + χ) / (p : ℝ)) := by
      unfold localExponentWeight
      have hr1 := resCountY3_of_ey1_zero d hp 1 1 1 0
      have hrp := resCountY3_of_ey1_zero d hp 1 1 1 1
      simp only [pow_zero, pow_one, hdEff1, Nat.cast_one, one_pow, mul_one, zero_add] at hr1 hrp
      rw [show p ^ 0 = 1 from rfl, show p ^ 1 = p from pow_one p, hr1, hrp,
        show quadRootCount d p = quadRootCount d (p ^ 1) by rw [pow_one],
        hqrc_good 1 le_rfl, hqrc_good 2 (by omega)]
      norm_num
    unfold afA
    simp only [ArithmeticFunction.coe_mk, ht3, hw3, Nat.cast_pow]
    field_simp [hp_ne]
  -- Evaluate afA d (p^4) = p^3 - p:
  have hA4 : afA d (p ^ 4) = (p : ℝ) ^ 3 - (p : ℝ) := by
    have ht4 := ht_good 4
    have hset4 : goodE5 4 =
        {(0, 1, 0, 0, 0), (0, 0, 0, 2, 0), (0, 0, 0, 1, 1), (0, 0, 0, 0, 2)} := by
      ext ⟨eg, ew1, ev2, ey1, ey2⟩
      simp only [goodE5, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        rcases h with ⟨⟨heg5, hew5, hev5, hey15, hey25⟩, heg0, _, hev1, hsum⟩
        have : eg = 0 ∧
            ((ew1 = 1 ∧ ev2 = 0 ∧ ey1 = 0 ∧ ey2 = 0) ∨
             (ew1 = 0 ∧ ev2 = 0 ∧ ey1 = 2 ∧ ey2 = 0) ∨
             (ew1 = 0 ∧ ev2 = 0 ∧ ey1 = 1 ∧ ey2 = 1) ∨
             (ew1 = 0 ∧ ev2 = 0 ∧ ey1 = 0 ∧ ey2 = 2)) := by omega
        rcases this with ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ <;> simp
      · rintro (h | h | h | h) <;>
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> simp
    rw [hset4, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton] at ht4
    have hw_a : localExponentWeight d p 0 1 0 0 0 =
        (1 / (p : ℝ)) * (1 - (p : ℝ)⁻¹) * (1 - (1 + χ) / (p : ℝ)) := by
      unfold localExponentWeight
      have hrp := resCountY3_of_ey1_zero d hp 1 1 0 1
      simp only [pow_zero, pow_one, hdEff1, Nat.cast_one, one_pow, mul_one, add_zero] at hrp
      simp only [pow_zero, hres_one, hrp,
        show quadRootCount d p = quadRootCount d (p ^ 1) by rw [pow_one],
        hqrc_good 1 le_rfl, Nat.cast_one]
      norm_num
    have hw_b : localExponentWeight d p 0 0 0 2 0 =
        (1 / (p : ℝ) ^ 2) * (1 - (p : ℝ)⁻¹) * (1 + χ) := by
      unfold localExponentWeight
      have hr1 := resCountY3_eq_quadRootCount_of_ey1_pos hp hnsq0 (ev2 := 0) (ey1 := 2) (δ := 0) (by omega)
      simp only [pow_zero, hdEff1, zero_add] at hr1
      rw [show p ^ 0 = 1 from rfl, hr1, hqrc_good 4 (by omega)]
      norm_num
    have hw_c : localExponentWeight d p 0 0 0 1 1 = 0 := by
      have hsq : (p : ℤ) ^ 2 ∣ dEff d (p ^ 0) * (p ^ 1 : ℤ) ^ 2 :=
        dvd_mul_of_dvd_right (by simp) _
      have h0_1 := resCountY3_eq_zero_of_ey1_pos_of_sq_dvd hp (eg := 0) (ev2 := 0) (ey1 := 1) (ey2 := 1) (δ := 0) le_rfl hsq
      have h0_p := resCountY3_eq_zero_of_ey1_pos_of_sq_dvd hp (eg := 0) (ev2 := 0) (ey1 := 1) (ey2 := 1) (δ := 1) le_rfl hsq
      unfold localExponentWeight
      simp only [pow_zero, pow_one] at h0_1 h0_p ⊢
      simp [h0_1, h0_p]
    have hw_d : localExponentWeight d p 0 0 0 0 2 =
        (1 / (p : ℝ) ^ 2) * (1 - (p : ℝ)⁻¹) := by
      unfold localExponentWeight
      have hr1 := hres_ey2_1 2
      have hrp := hres_ey2_p 2 (by omega)
      rw [show p ^ 0 = 1 from rfl, hr1, hrp]
      simp only [Nat.cast_one]
      norm_num
    unfold afA
    simp only [ArithmeticFunction.coe_mk, ht4, hw_a, hw_b, hw_c, hw_d, Nat.cast_pow]
    field_simp [hp_ne]
    ring
  -- Uniform good-prime bound resCountY3 d 1 (p^ev2) (p^ey1) (p^ey2) 1 ≤ 2 for ev2 ≤ 1:
  have hres_le2 : ∀ ev2 ey1 ey2 : ℕ, ev2 ≤ 1 →
      (resCountY3 d 1 (p ^ ev2) (p ^ ey1) (p ^ ey2) 1 : ℝ) ≤ 2 := by
    intro ev2 ey1 ey2 hev2
    rcases Nat.eq_zero_or_pos ey1 with rfl | hey1
    · interval_cases ev2
      · simp only [pow_zero, hres_ey2_1 ey2, Nat.cast_one]; norm_num
      · rcases Nat.eq_zero_or_pos ey2 with rfl | hey2
        · have hr := resCountY3_of_ey1_zero d hp 1 1 1 0
          simp only [pow_zero, pow_one, hdEff1, Nat.cast_one, one_pow, mul_one, zero_add] at hr ⊢
          rw [hr, show quadRootCount d p = quadRootCount d (p ^ 1) by rw [pow_one],
            hqrc_good 1 le_rfl]
          exact h1pχ_le2
        · have hr := resCountY3_of_ey1_zero d hp 1 (p ^ ey2) 1 0
          simp only [pow_zero, pow_one, hdEff1, zero_add] at hr ⊢
          have hdvd : ((p ^ 1 : ℕ) : ℤ) ∣ d * ((p ^ ey2 : ℕ) : ℤ) ^ 2 := by
            refine dvd_mul_of_dvd_right ?_ _
            have hnat : p ^ 1 ∣ (p ^ ey2) ^ 2 := by rw [← pow_mul]; exact pow_dvd_pow p (by omega)
            exact_mod_cast hnat
          have hq := quadRootCount_of_dvd_prime_pow hp hdvd
          simp only [pow_one, show 1 / 2 = 0 by rfl, pow_zero] at hq
          rw [hr, hq, Nat.cast_one]; norm_num
    · rcases Nat.eq_zero_or_pos ey2 with rfl | hey2
      · have hr := resCountY3_eq_quadRootCount_of_ey1_pos hp hnsq0 (ev2 := ev2) (ey1 := ey1) (δ := 0) hey1
        simp only [pow_zero, zero_add] at hr ⊢
        rw [hr, hdEff1, hqrc_good _ (by omega)]
        exact h1pχ_le2
      · have hsq : (p : ℤ) ^ 2 ∣ dEff d (p ^ 0) * (p ^ ey2 : ℤ) ^ 2 := by
          refine dvd_mul_of_dvd_right ?_ _
          have hnat : p ^ 2 ∣ (p ^ ey2) ^ 2 := by rw [← pow_mul]; exact pow_dvd_pow p (by omega)
          exact_mod_cast hnat
        have h0 := resCountY3_eq_zero_of_ey1_pos_of_sq_dvd hp (eg := 0) (ev2 := ev2) (δ := 0) hey1 hsq
        simp only [pow_zero] at h0
        rw [h0, Nat.cast_zero]; norm_num
  -- General tail estimate parameterized by α with (l ≤ 4 * S ⇒ 10 * α + l ≤ 10 * S):
  have htail_gen : ∀ (l : ℕ) (α : ℝ),
      (∀ S : ℕ, l ≤ 4 * S → 10 * α + (l : ℝ) ≤ 10 * (S : ℝ)) →
      |afA d (p ^ l)| / (((p ^ l : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) ≤
        (p : ℝ) ^ (-α) * (2 * ((l : ℝ) + 1) ^ 5 * ρ ^ l) := by
    intro l α hS_ineq
    have hA_nn : 0 ≤ afA d (p ^ l) := by
      unfold afA
      exact mul_nonneg (Nat.cast_nonneg _) (torsorCoeff_nonneg d _)
    rw [abs_of_nonneg hA_nn]
    unfold afA
    simp only [ArithmeticFunction.coe_mk]
    have hpow_simp :
        (((p ^ l : ℕ) : ℝ) * torsorCoeff d (p ^ l)) / (((p ^ l : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) =
          torsorCoeff d (p ^ l) * (p : ℝ) ^ ((l : ℝ) / 20) := by
      push_cast
      rw [← Real.rpow_natCast (p : ℝ) l, ← Real.rpow_mul hp_pos.le,
        mul_comm _ (torsorCoeff d (p ^ l)), mul_div_assoc,
        div_eq_mul_inv, ← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos]
      congr 2; ring
    rw [hpow_simp, torsorCoeff_prime_pow_eq d hp hpm0 hsp0 l, Finset.sum_mul]
    set R := Finset.range (l + 1)
    set E5 := (R ×ˢ (R ×ˢ (R ×ˢ (R ×ˢ R)))).filter fun e : ℕ × ℕ × ℕ × ℕ × ℕ =>
      e.1 ≤ 0 ∧ (e.1 < 0 → e.2.1 = 0) ∧ e.2.2.1 ≤ 1 ∧
      2 * e.1 + 4 * e.2.1 + 3 * e.2.2.1 + 2 * e.2.2.2.1 + 2 * e.2.2.2.2 = l
    have hcard_E5 : (#E5 : ℝ) ≤ ((l : ℝ) + 1) ^ 5 := by
      have hc : #E5 ≤ (l + 1) ^ 5 := by
        calc #E5 ≤ #(R ×ˢ (R ×ˢ (R ×ˢ (R ×ˢ R)))) := Finset.card_filter_le _ _
          _ = (l + 1) ^ 5 := by dsimp [R]; simp [Finset.card_product]; ring
      exact_mod_cast hc
    calc ∑ e ∈ E5, localExponentWeight d p e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 *
            (p : ℝ) ^ ((l : ℝ) / 20)
        ≤ ∑ _e ∈ E5, 2 * (p : ℝ) ^ (-α) * ρ ^ l := by
          refine Finset.sum_le_sum fun e he => ?_
          rcases Finset.mem_filter.mp he with ⟨_, heg0, _, hev2, hdeg⟩
          have heg_eq : e.1 = 0 := Nat.eq_zero_of_le_zero heg0
          set S : ℕ := e.2.1 + e.2.2.1 + e.2.2.2.1 + e.2.2.2.2
          have h4S : l ≤ 4 * S := by dsimp [S]; omega
          have hw_le := localExponentWeight_le_div_mul_resCount d hp e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2
          rw [heg_eq, pow_zero] at hw_le
          have hw_le2 : localExponentWeight d p e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 ≤
              2 / (p : ℝ) ^ S := by
            rw [heg_eq]
            exact le_trans hw_le
              (div_le_div_of_nonneg_right (hres_le2 _ _ _ hev2) (by positivity))
          have hexp_le : -(S : ℝ) + (l : ℝ) / 20 ≤ -α + (-(1 : ℝ) / 20) * (l : ℝ) := by
            have := hS_ineq S h4S
            linarith
          have hp_pow : ((p : ℝ) ^ S)⁻¹ * (p : ℝ) ^ ((l : ℝ) / 20) ≤
              (p : ℝ) ^ (-α) * ρ ^ l := by
            rw [← Real.rpow_natCast (p : ℝ) S, ← Real.rpow_neg hp_pos.le,
              ← Real.rpow_add hp_pos]
            calc (p : ℝ) ^ (-(S : ℝ) + (l : ℝ) / 20)
                ≤ (p : ℝ) ^ (-α + (-(1 : ℝ) / 20) * (l : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
              _ = (p : ℝ) ^ (-α) * (p : ℝ) ^ ((-(1 : ℝ) / 20) * (l : ℝ)) :=
                  Real.rpow_add hp_pos _ _
              _ ≤ (p : ℝ) ^ (-α) * ρ ^ l := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  rw [Real.rpow_mul hp_pos.le, Real.rpow_natCast]
                  exact pow_le_pow_left₀ (by positivity)
                    (Real.rpow_le_rpow_of_nonpos zero_lt_two hp_ge2 (by norm_num)) l
          calc localExponentWeight d p e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 *
                  (p : ℝ) ^ ((l : ℝ) / 20)
              ≤ (2 / (p : ℝ) ^ S) * (p : ℝ) ^ ((l : ℝ) / 20) :=
                mul_le_mul_of_nonneg_right hw_le2 (by positivity)
            _ = 2 * (((p : ℝ) ^ S)⁻¹ * (p : ℝ) ^ ((l : ℝ) / 20)) := by
                rw [div_eq_mul_inv, mul_assoc]
            _ ≤ 2 * ((p : ℝ) ^ (-α) * ρ ^ l) :=
                mul_le_mul_of_nonneg_left hp_pow (by norm_num)
            _ = 2 * (p : ℝ) ^ (-α) * ρ ^ l := by ring
      _ = (#E5 : ℝ) * (2 * (p : ℝ) ^ (-α) * ρ ^ l) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((l : ℝ) + 1) ^ 5 * (2 * (p : ℝ) ^ (-α) * ρ ^ l) :=
          mul_le_mul_of_nonneg_right hcard_E5 (by dsimp [ρ]; positivity)
      _ = (p : ℝ) ^ (-α) * (2 * ((l : ℝ) + 1) ^ 5 * ρ ^ l) := by ring
  refine ⟨hA0, hA1, hA2, hA3, hA4, ?_, ?_⟩
  · intro l hl2
    simpa [neg_div] using htail_gen l (3 / 5) fun S h4S => by
      have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
      have h4Sr : (l : ℝ) ≤ 4 * (S : ℝ) := by exact_mod_cast h4S
      linarith
  · intro l hl5
    simpa [neg_div] using htail_gen l (6 / 5) fun S h4S => by
      have hS2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : 2 ≤ S)
      have h4Sr : (l : ℝ) ≤ 4 * (S : ℝ) := by exact_mod_cast h4S
      linarith
private lemma summable_polyGeom_1_20 :
    Summable fun l : ℕ => 2 * ((l : ℝ) + 1) ^ 5 * ((2 : ℝ) ^ (-(1 : ℝ) / 20)) ^ l := by
  set ρ : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 20)
  have hρ_nn : 0 ≤ ρ := Real.rpow_nonneg zero_le_two _
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hρ_norm : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ_nn]
  have hs5 : Summable fun l : ℕ => (l : ℝ) ^ 5 * ρ ^ l :=
    summable_pow_mul_geometric_of_norm_lt_one 5 hρ_norm
  have hs0 : Summable fun l : ℕ => ρ ^ l :=
    summable_geometric_of_lt_one hρ_nn hρ_lt1
  have hdom : Summable fun l : ℕ => 64 * ((l : ℝ) ^ 5 * ρ ^ l + ρ ^ l) :=
    (hs5.add hs0).mul_left 64
  refine Summable.of_nonneg_of_le (fun l => by positivity) (fun l => ?_) hdom
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · norm_num
  · have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hle2l : (l : ℝ) + 1 ≤ 2 * (l : ℝ) := by linarith
    have hpow5 : ((l : ℝ) + 1) ^ 5 ≤ 32 * (l : ℝ) ^ 5 := by
      calc ((l : ℝ) + 1) ^ 5 ≤ (2 * (l : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) hle2l 5
        _ = 32 * (l : ℝ) ^ 5 := by ring
    have hρl_nn : 0 ≤ ρ ^ l := pow_nonneg hρ_nn l
    calc 2 * ((l : ℝ) + 1) ^ 5 * ρ ^ l
        ≤ 2 * (32 * (l : ℝ) ^ 5) * ρ ^ l :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow5 zero_le_two) hρl_nn
      _ ≤ 64 * ((l : ℝ) ^ 5 * ρ ^ l + ρ ^ l) := by linarith

private def polyGeomConst : ℝ :=
  ∑' l : ℕ, 2 * ((l : ℝ) + 1) ^ 5 * ((2 : ℝ) ^ (-(1 : ℝ) / 20)) ^ l

private lemma polyGeomConst_nonneg : 0 ≤ polyGeomConst :=
  tsum_nonneg fun _ => by positivity

private lemma afA_any_prime_pow_rpow_bound {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime) (l : ℕ) :
    |afA d (p ^ l)| / (((p ^ l : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) ≤
      (((p + 4 * d.natAbs : ℕ) : ℝ) * (d.natAbs : ℝ)) *
        (2 * ((l : ℝ) + 1) ^ 5 * ((2 : ℝ) ^ (-(1 : ℝ) / 20)) ^ l) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hA_nn : 0 ≤ afA d (p ^ l) :=
    mul_nonneg (Nat.cast_nonneg _) (torsorCoeff_nonneg d _)
  rw [abs_of_nonneg hA_nn]
  unfold afA
  simp only [ArithmeticFunction.coe_mk]
  have hpow_simp :
      (((p ^ l : ℕ) : ℝ) * torsorCoeff d (p ^ l)) / (((p ^ l : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) =
        torsorCoeff d (p ^ l) * (p : ℝ) ^ ((l : ℝ) / 20) := by
    push_cast
    rw [← Real.rpow_natCast (p : ℝ) l, ← Real.rpow_mul hp_pos.le,
      mul_comm _ (torsorCoeff d (p ^ l)), mul_div_assoc,
      div_eq_mul_inv, ← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos]
    congr 2; ring
  obtain ⟨r, m, hpm, hsp⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.pos_iff_ne_zero.mp (squarePart_pos d)) p hp.ne_one
  have hnsq := not_sq_dvd_dEff_prime_pow hd hp hpm hsp
  have hdr_ne := dEff_prime_pow_ne_zero hd hsp
  have hm_pos : 1 ≤ m := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hpos := squarePart_pos d
    rw [hsp, h0, mul_zero] at hpos; omega
  have hpr_le_d : (p : ℝ) ^ (r / 2 : ℝ) ≤ (d.natAbs : ℝ) := by
    have hpr_le_sp : p ^ r ≤ squarePart d := by
      rw [hsp]; exact Nat.le_mul_of_pos_right _ hm_pos
    have hsp_le_d : squarePart d ≤ d.natAbs := by
      have hdvd : (squarePart d) ^ 2 ∣ d.natAbs :=
        Int.ofNat_dvd_left.mp (by simpa using sq_squarePart_dvd d)
      exact le_trans (Nat.le_self_pow (by norm_num) _)
        (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hdvd)
    have hpr_d : (p : ℝ) ^ r ≤ (d.natAbs : ℝ) := by
      exact_mod_cast le_trans hpr_le_sp hsp_le_d
    calc (p : ℝ) ^ ((r : ℝ) / 2)
        ≤ (p : ℝ) ^ (r : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith)
            (by linarith [Nat.cast_nonneg (α := ℝ) r] : (r : ℝ) / 2 ≤ (r : ℝ))
      _ = (p : ℝ) ^ r := Real.rpow_natCast _ _
      _ ≤ (d.natAbs : ℝ) := hpr_d
  have hdr_le_d : (dEff d (p ^ r)).natAbs ≤ d.natAbs := by
    have heq := congrArg Int.natAbs (d_eq_mul_dEff_prime_pow d hsp)
    rw [Int.natAbs_mul] at heq
    rw [heq]
    have hpos : 0 < ((p : ℤ) ^ (2 * r)).natAbs :=
      Int.natAbs_pos.mpr (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))
    exact Nat.le_mul_of_pos_left _ hpos
  -- Bound resCountY3 on any valid tuple e ∈ E5:
  have hres_bd : ∀ eg ev2 ey1 ey2 : ℕ, eg ≤ r → ev2 ≤ 1 →
      resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) 1 ≤ p + 4 * d.natAbs := by
    intro eg ev2 ey1 ey2 heg hev2
    rcases Nat.eq_zero_or_pos ey1 with rfl | hey1
    · set q := 1 * p ^ ev2 * (p ^ 0) ^ 2
      have hq_eq : q = p ^ ev2 := by dsimp [q]; simp
      have hq_ne : q ≠ 0 := by rw [hq_eq]; exact pow_ne_zero _ hp.ne_zero
      have hq_ne' : 1 * p ^ ev2 * (p ^ 0) ^ 2 ≠ 0 := hq_ne
      let _ : NeZero q := ⟨hq_ne⟩
      unfold resCountY3
      dsimp only
      simp only [hq_ne', ↓reduceDIte]
      calc ((Finset.univ : Finset (ZMod q)).filter _).card
          ≤ (Finset.univ : Finset (ZMod q)).card := Finset.card_filter_le _ _
        _ = p ^ ev2 := by rw [Finset.card_univ, ZMod.card, hq_eq]
        _ ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos hev2
        _ ≤ p + 4 * d.natAbs := by simp
    · rcases Nat.eq_zero_or_pos ey2 with rfl | hey2
      · by_cases heg_lt : eg < r
        · have hsq : (p : ℤ) ^ 2 ∣ dEff d (p ^ eg) * (p ^ 0 : ℤ) ^ 2 := by
            refine dvd_mul_of_dvd_left ?_ _
            rw [dEff_prime_pow_of_le d hp hsp (le_of_lt heg_lt)]
            refine dvd_mul_of_dvd_left ?_ _
            have hnat : p ^ 2 ∣ p ^ (2 * (r - eg)) := pow_dvd_pow p (by omega)
            exact_mod_cast hnat
          have h0 := resCountY3_eq_zero_of_ey1_pos_of_sq_dvd hp (eg := eg) (ev2 := ev2)
            (ey2 := 0) (δ := 0) hey1 hsq
          simp only [pow_zero] at h0 ⊢
          rw [h0]; exact Nat.zero_le _
        · have heg_eq : eg = r := by omega
          subst heg_eq
          have hr1 := resCountY3_eq_quadRootCount_of_ey1_pos hp hnsq (ev2 := ev2) (ey1 := ey1) (δ := 0) hey1
          simp only [pow_zero, zero_add] at hr1 ⊢
          rw [hr1]
          exact le_trans (quadRootCount_prime_pow_le hdr_ne hp _) (by omega)
      · have hsq : (p : ℤ) ^ 2 ∣ dEff d (p ^ eg) * (p ^ ey2 : ℤ) ^ 2 := by
          refine dvd_mul_of_dvd_right ?_ _
          have hnat : p ^ 2 ∣ (p ^ ey2) ^ 2 := by rw [← pow_mul]; exact pow_dvd_pow p (by omega)
          exact_mod_cast hnat
        have h0 := resCountY3_eq_zero_of_ey1_pos_of_sq_dvd hp (eg := eg) (ev2 := ev2)
          (ey2 := ey2) (δ := 0) hey1 hsq
        simp only [pow_zero] at h0
        rw [h0]; exact Nat.zero_le _
  rw [hpow_simp, torsorCoeff_prime_pow_eq d hp hpm hsp l, Finset.sum_mul]
  set R := Finset.range (l + 1)
  set E5 := (R ×ˢ (R ×ˢ (R ×ˢ (R ×ˢ R)))).filter fun e : ℕ × ℕ × ℕ × ℕ × ℕ =>
    e.1 ≤ r ∧ (e.1 < r → e.2.1 = 0) ∧ e.2.2.1 ≤ 1 ∧
    2 * e.1 + 4 * e.2.1 + 3 * e.2.2.1 + 2 * e.2.2.2.1 + 2 * e.2.2.2.2 = l
  have hcard_E5 : (#E5 : ℝ) ≤ ((l : ℝ) + 1) ^ 5 := by
    have hc : #E5 ≤ (l + 1) ^ 5 := by
      calc #E5 ≤ #(R ×ˢ (R ×ˢ (R ×ˢ (R ×ˢ R)))) := Finset.card_filter_le _ _
        _ = (l + 1) ^ 5 := by dsimp [R]; simp [Finset.card_product]; ring
    exact_mod_cast hc
  set K_bd : ℝ := ((p + 4 * d.natAbs : ℕ) : ℝ) * (d.natAbs : ℝ)
  set ρ : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 20)
  calc ∑ e ∈ E5, localExponentWeight d p e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 *
          (p : ℝ) ^ ((l : ℝ) / 20)
      ≤ ∑ _e ∈ E5, K_bd * ρ ^ l := by
        refine Finset.sum_le_sum fun e he => ?_
        rcases Finset.mem_filter.mp he with ⟨_, hegr, _, hev2, hdeg⟩
        set S : ℕ := e.2.1 + e.2.2.1 + e.2.2.2.1 + e.2.2.2.2
        have h4S : l ≤ 2 * r + 4 * S := by dsimp [S]; omega
        have hw_le := localExponentWeight_le_div_mul_resCount d hp e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2
        have hres_le : (resCountY3 d (p ^ e.1) (p ^ e.2.2.1) (p ^ e.2.2.2.1) (p ^ e.2.2.2.2) 1 : ℝ) ≤
            ((p + 4 * d.natAbs : ℕ) : ℝ) := by exact_mod_cast hres_bd _ _ _ _ hegr hev2
        have hexp_le : -(S : ℝ) + (l : ℝ) / 20 ≤ (r : ℝ) / 2 + (-(1 : ℝ) / 20) * (l : ℝ) := by
          have h4Sr : (l : ℝ) ≤ 2 * (r : ℝ) + 4 * (S : ℝ) := by exact_mod_cast h4S
          linarith
        have hp_pow : ((p : ℝ) ^ S)⁻¹ * (p : ℝ) ^ ((l : ℝ) / 20) ≤ (d.natAbs : ℝ) * ρ ^ l := by
          rw [← Real.rpow_natCast (p : ℝ) S, ← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos]
          calc (p : ℝ) ^ (-(S : ℝ) + (l : ℝ) / 20)
              ≤ (p : ℝ) ^ ((r : ℝ) / 2 + (-(1 : ℝ) / 20) * (l : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
            _ = (p : ℝ) ^ ((r : ℝ) / 2) * (p : ℝ) ^ ((-(1 : ℝ) / 20) * (l : ℝ)) :=
                Real.rpow_add hp_pos _ _
            _ ≤ (d.natAbs : ℝ) * ρ ^ l := by
                refine mul_le_mul hpr_le_d ?_ (by positivity) (Nat.cast_nonneg _)
                rw [Real.rpow_mul hp_pos.le, Real.rpow_natCast]
                exact pow_le_pow_left₀ (by positivity)
                  (Real.rpow_le_rpow_of_nonpos zero_lt_two hp_ge2 (by norm_num)) l
        calc localExponentWeight d p e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 *
                (p : ℝ) ^ ((l : ℝ) / 20)
            ≤ (((p + 4 * d.natAbs : ℕ) : ℝ) / (p : ℝ) ^ S) * (p : ℝ) ^ ((l : ℝ) / 20) :=
              mul_le_mul_of_nonneg_right
                (le_trans hw_le (div_le_div_of_nonneg_right hres_le (by positivity)))
                (by positivity)
          _ = ((p + 4 * d.natAbs : ℕ) : ℝ) * (((p : ℝ) ^ S)⁻¹ * (p : ℝ) ^ ((l : ℝ) / 20)) := by
              rw [div_eq_mul_inv, mul_assoc]
          _ ≤ ((p + 4 * d.natAbs : ℕ) : ℝ) * ((d.natAbs : ℝ) * ρ ^ l) :=
              mul_le_mul_of_nonneg_left hp_pow (Nat.cast_nonneg _)
          _ = K_bd * ρ ^ l := by dsimp [K_bd]; ring
    _ = (#E5 : ℝ) * (K_bd * ρ ^ l) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((l : ℝ) + 1) ^ 5 * (K_bd * ρ ^ l) :=
        mul_le_mul_of_nonneg_right hcard_E5 (by dsimp [K_bd, ρ]; positivity)
    _ ≤ K_bd * (2 * ((l : ℝ) + 1) ^ 5 * ρ ^ l) := by
        have h1 : 0 ≤ K_bd * ((l : ℝ) + 1) ^ 5 * ρ ^ l := by dsimp [K_bd, ρ]; positivity
        linarith

private lemma abs_afH_prime_pow_div_rpow_le (d : ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    |afH d (p ^ k)| / (((p ^ k : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) ≤
      ∑ j ∈ Finset.range 17,
        (|afMInv d (p ^ j)| / (((p ^ j : ℕ) : ℝ) ^ ((19 : ℝ) / 20))) *
          (if j ≤ k then |afA d (p ^ (k - j))| / (((p ^ (k - j) : ℕ) : ℝ) ^ ((19 : ℝ) / 20))
           else 0) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rcases afMInv_prime_pow_vanish_and_sum d hp with ⟨hM_van, _⟩
  unfold afH
  rw [af_mul_prime_pow (afA d) (afMInv d) hp k]
  have hper : ∀ j : ℕ, j ≤ k →
      (|afA d (p ^ (k - j)) * afMInv d (p ^ j)|) / (((p ^ k : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) =
        (|afMInv d (p ^ j)| / (((p ^ j : ℕ) : ℝ) ^ ((19 : ℝ) / 20))) *
          (|afA d (p ^ (k - j))| / (((p ^ (k - j) : ℕ) : ℝ) ^ ((19 : ℝ) / 20))) := by
    intro j hjk
    have hpk : ((p ^ k : ℕ) : ℝ) ^ ((19 : ℝ) / 20) =
        (((p ^ (k - j) : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) * (((p ^ j : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) := by
      have hmul_nat : (p ^ k : ℕ) = p ^ (k - j) * p ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjk]
      rw [hmul_nat, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    rw [abs_mul, hpk, ← div_mul_div_comm, mul_comm]
  calc |∑ j ∈ Finset.range (k + 1), afA d (p ^ (k - j)) * afMInv d (p ^ j)| /
          (((p ^ k : ℕ) : ℝ) ^ ((19 : ℝ) / 20))
      ≤ (∑ j ∈ Finset.range (k + 1), |afA d (p ^ (k - j)) * afMInv d (p ^ j)|) /
          (((p ^ k : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ j ∈ Finset.range (k + 1),
          (|afA d (p ^ (k - j)) * afMInv d (p ^ j)|) / (((p ^ k : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) :=
        Finset.sum_div _ _ _
    _ ≤ ∑ j ∈ Finset.range 17,
          (|afMInv d (p ^ j)| / (((p ^ j : ℕ) : ℝ) ^ ((19 : ℝ) / 20))) *
            (if j ≤ k then |afA d (p ^ (k - j))| / (((p ^ (k - j) : ℕ) : ℝ) ^ ((19 : ℝ) / 20))
             else 0) := by
        by_cases hk16 : k ≤ 16
        · have hsub : Finset.range (k + 1) ⊆ Finset.range 17 := Finset.range_mono (by omega)
          calc ∑ j ∈ Finset.range (k + 1),
                  (|afA d (p ^ (k - j)) * afMInv d (p ^ j)|) /
                    (((p ^ k : ℕ) : ℝ) ^ ((19 : ℝ) / 20))
              = ∑ j ∈ Finset.range (k + 1),
                  (|afMInv d (p ^ j)| / (((p ^ j : ℕ) : ℝ) ^ ((19 : ℝ) / 20))) *
                    (if j ≤ k then
                      |afA d (p ^ (k - j))| / (((p ^ (k - j) : ℕ) : ℝ) ^ ((19 : ℝ) / 20))
                     else 0) := by
                refine Finset.sum_congr rfl fun j hj => ?_
                have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                rw [hper j hjk]; simp [hjk]
            _ ≤ ∑ j ∈ Finset.range 17, _ :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
                  split_ifs <;> positivity
        · have hsub : Finset.range 17 ⊆ Finset.range (k + 1) := Finset.range_mono (by omega)
          have heq : ∑ j ∈ Finset.range (k + 1),
              (|afA d (p ^ (k - j)) * afMInv d (p ^ j)|) /
                (((p ^ k : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) =
              ∑ j ∈ Finset.range 17,
                (|afA d (p ^ (k - j)) * afMInv d (p ^ j)|) /
                  (((p ^ k : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) := by
            refine (Finset.sum_subset hsub ?_).symm
            intro j _ hj_not
            have hgt : 16 < j := by
              by_contra hle; exact hj_not (Finset.mem_range.mpr (by omega))
            rw [hM_van j hgt, mul_zero, abs_zero, zero_div]
          rw [heq]
          refine le_of_eq (Finset.sum_congr rfl fun j hj => ?_)
          have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
          rw [hper j hjk]; simp [hjk]

private lemma sum_afH_good_prime_pow_rpow_le {d : ℤ} (hd : d ≠ 0) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpd : ¬ ((p : ℤ) ∣ d)) (E : ℕ) :
    (∑ k ∈ Finset.range (E + 1),
      |afH d (p ^ k)| / (((p ^ k : ℕ) : ℝ) ^ ((19 : ℝ) / 20))) ≤
      1 + (28 + 2305 * (1 + polyGeomConst)) * ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
  rcases afMInv_prime_pow_low_and_bound d hp with
    ⟨hM0, hM1, hM2, hM3, hM4, hM_j1, hM_j2⟩
  rcases afA_good_prime_pow_low_and_tail hd hp hp2 hpd with
    ⟨hA0, hA1, hA2, hA3, hA4, hA_l2, hA_l5⟩
  set χ : ℝ := (quadChar d p : ℝ)
  have hχ_le : |χ| ≤ 1 := abs_quadChar_le_one d p
  have hχ_bds : -1 ≤ χ ∧ χ ≤ 1 := abs_le.mp hχ_le
  let termH : ℕ → ℝ := fun k => |afH d (p ^ k)| / (((p ^ k : ℕ) : ℝ) ^ ((19 : ℝ) / 20))
  have ht0 : termH 0 = 1 := by
    dsimp [termH]; unfold afH
    simp [ArithmeticFunction.mul_apply, hA0, hM0]
  have ht1 : termH 1 = 0 := by
    dsimp [termH]; unfold afH
    rw [af_mul_prime_pow (afA d) (afMInv d) hp 1]
    simp [Finset.sum_range_succ, hA0, hA1, hM0, hM1]
  have ht2 : termH 2 ≤ 3 * ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹ := by
    dsimp [termH]
    have hH2 : afH d (p ^ 2) = -(2 + χ) := by
      unfold afH
      rw [af_mul_prime_pow (afA d) (afMInv d) hp 2]
      simp [Finset.sum_range_succ, hA0, hA1, hA2, hM0, hM1, hM2, χ]
      ring
    have habs2 : |afH d (p ^ 2)| ≤ 3 := by
      rw [hH2, abs_neg]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hden2 : (p : ℝ) ^ ((6 : ℝ) / 5) ≤ ((p ^ 2 : ℕ) : ℝ) ^ ((19 : ℝ) / 20) := by
      push_cast; rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
    calc |afH d (p ^ 2)| / (((p ^ 2 : ℕ) : ℝ) ^ ((19 : ℝ) / 20))
        ≤ 3 / ((p : ℝ) ^ ((6 : ℝ) / 5)) :=
          div_le_div₀ (by norm_num) habs2 (by positivity) hden2
      _ = 3 * ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹ := div_eq_mul_inv _ _
  have ht3 : termH 3 ≤ 4 * ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹ := by
    dsimp [termH]
    have hH3 : afH d (p ^ 3) = -(1 + χ) * (2 * (p : ℝ) - 1) := by
      unfold afH
      rw [af_mul_prime_pow (afA d) (afMInv d) hp 3]
      simp [Finset.sum_range_succ, hA0, hA1, hA2, hA3, hM0, hM1, hM2, hM3, χ]
      ring
    have habs3 : |afH d (p ^ 3)| ≤ 4 * (p : ℝ) := by
      rw [hH3, abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 2 * (p : ℝ) - 1)]
      have h1c : |1 + χ| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |1 + χ| * (2 * (p : ℝ) - 1) ≤ 2 * (2 * (p : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right h1c (by linarith)
        _ ≤ 4 * (p : ℝ) := by linarith
    have hden3 : (p : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5) ≤ ((p ^ 3 : ℕ) : ℝ) ^ ((19 : ℝ) / 20) := by
      have hadd_p : (p : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5) = (p : ℝ) ^ ((1 : ℝ) + (6 : ℝ) / 5) := by
        rw [Real.rpow_add hp_pos, Real.rpow_one]
      rw [hadd_p]
      push_cast; rw [← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul hp_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
    calc |afH d (p ^ 3)| / (((p ^ 3 : ℕ) : ℝ) ^ ((19 : ℝ) / 20))
        ≤ (4 * (p : ℝ)) / ((p : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5)) :=
          div_le_div₀ (by positivity) habs3 (by positivity) hden3
      _ = 4 * ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹ := by
          field_simp [hp_pos.ne']
  have ht4 : termH 4 ≤ 21 * ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹ := by
    dsimp [termH]
    have hH4 : afH d (p ^ 4) =
        (-(2 + χ) ^ 2 + 1 + 2 * χ) * (p : ℝ) ^ 2 + ((2 + χ) ^ 2 - 1) * (p : ℝ) := by
      unfold afH
      rw [af_mul_prime_pow (afA d) (afMInv d) hp 4]
      simp [Finset.sum_range_succ, hA0, hA1, hA2, hA3, hA4, hM0, hM1, hM2, hM3, hM4, χ]
      ring
    have habs4 : |afH d (p ^ 4)| ≤ 21 * (p : ℝ) ^ 2 := by
      rw [hH4]
      have hsq_le : (2 + χ) ^ 2 ≤ 9 := by nlinarith
      have hsq_nn : 0 ≤ (2 + χ) ^ 2 := sq_nonneg _
      have hc1 : |-(2 + χ) ^ 2 + 1 + 2 * χ| ≤ 12 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hc2 : |(2 + χ) ^ 2 - 1| ≤ 9 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hp_le_p2 : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      have hp2_nn : 0 ≤ (p : ℝ) ^ 2 := sq_nonneg _
      calc |(-(2 + χ) ^ 2 + 1 + 2 * χ) * (p : ℝ) ^ 2 + ((2 + χ) ^ 2 - 1) * (p : ℝ)|
          ≤ |(-(2 + χ) ^ 2 + 1 + 2 * χ) * (p : ℝ) ^ 2| + |((2 + χ) ^ 2 - 1) * (p : ℝ)| :=
            abs_add_le _ _
        _ = |-(2 + χ) ^ 2 + 1 + 2 * χ| * (p : ℝ) ^ 2 + |(2 + χ) ^ 2 - 1| * (p : ℝ) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hp2_nn, abs_of_nonneg hp_pos.le]
        _ ≤ 12 * (p : ℝ) ^ 2 + 9 * (p : ℝ) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right hc1 hp2_nn)
              (mul_le_mul hc2 hp_le_p2 hp_pos.le (by norm_num))
        _ = 21 * (p : ℝ) ^ 2 := by ring
    have hden4 : (p : ℝ) ^ 2 * (p : ℝ) ^ ((6 : ℝ) / 5) ≤ ((p ^ 4 : ℕ) : ℝ) ^ ((19 : ℝ) / 20) := by
      have hadd_p : (p : ℝ) ^ 2 * (p : ℝ) ^ ((6 : ℝ) / 5) = (p : ℝ) ^ ((2 : ℝ) + (6 : ℝ) / 5) := by
        rw [Real.rpow_add hp_pos, Real.rpow_two]
      rw [hadd_p]
      push_cast; rw [← Real.rpow_natCast (p : ℝ) 4, ← Real.rpow_mul hp_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
    calc |afH d (p ^ 4)| / (((p ^ 4 : ℕ) : ℝ) ^ ((19 : ℝ) / 20))
        ≤ (21 * (p : ℝ) ^ 2) / ((p : ℝ) ^ 2 * (p : ℝ) ^ ((6 : ℝ) / 5)) :=
          div_le_div₀ (by positivity) habs4 (by positivity) hden4
      _ = 21 * ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹ := by
          field_simp [hp_pos.ne']
  -- Pad range (E + 1) up to range (max E 5 + 1) since termH ≥ 0:
  set E' : ℕ := max E 5
  have hterm_nn : ∀ k, 0 ≤ termH k := fun k => by dsimp [termH]; positivity
  have hsub_E' : Finset.range (E + 1) ⊆ Finset.range (E' + 1) :=
    Finset.range_mono (by dsimp [E']; omega)
  have hsplit5 : ∑ k ∈ Finset.range (E' + 1), termH k =
      (∑ k ∈ Finset.range 5, termH k) + ∑ k ∈ Finset.Icc 5 E', termH k := by
    have hu : Finset.range (E' + 1) = Finset.range 5 ∪ Finset.Icc 5 E' := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; dsimp [E']; omega
    have hdisj : Disjoint (Finset.range 5) (Finset.Icc 5 E') := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    rw [hu, Finset.sum_union hdisj]
  have hlow5 : ∑ k ∈ Finset.range 5, termH k ≤ 1 + 28 * ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹ := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, ht0, ht1]
    linarith [ht2, ht3, ht4]
  -- Bound ∑_{k ∈ Icc 5 E'} termH k ≤ 2305 * (1 + polyGeomConst) * p^{-6/5}:
  have htail5 : ∑ k ∈ Finset.Icc 5 E', termH k ≤
      (2305 * (1 + polyGeomConst)) * ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹ := by
    calc ∑ k ∈ Finset.Icc 5 E', termH k
        ≤ ∑ k ∈ Finset.Icc 5 E',
            ∑ j ∈ Finset.range 17,
              (|afMInv d (p ^ j)| / (((p ^ j : ℕ) : ℝ) ^ ((19 : ℝ) / 20))) *
                (if j ≤ k then
                  |afA d (p ^ (k - j))| / (((p ^ (k - j) : ℕ) : ℝ) ^ ((19 : ℝ) / 20))
                 else 0) :=
          Finset.sum_le_sum fun k _ => abs_afH_prime_pow_div_rpow_le d hp k
      _ = ∑ j ∈ Finset.range 17,
            (|afMInv d (p ^ j)| / (((p ^ j : ℕ) : ℝ) ^ ((19 : ℝ) / 20))) *
              ∑ k ∈ Finset.Icc 5 E',
                (if j ≤ k then
                  |afA d (p ^ (k - j))| / (((p ^ (k - j) : ℕ) : ℝ) ^ ((19 : ℝ) / 20))
                 else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ j ∈ Finset.range 17,
            (if j = 0 then 1 + polyGeomConst else 144 * (1 + polyGeomConst)) *
              ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹ := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj16 : j ≤ 16 := by have := Finset.mem_range.mp hj; omega
          set ρ : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 20)
          let pg : ℕ → ℝ := fun l => 2 * ((l : ℝ) + 1) ^ 5 * ρ ^ l
          have hpg_nn : ∀ l, 0 ≤ pg l := fun l => by dsimp [pg, ρ]; positivity
          -- Re-index inner sum via k ↦ k - j into range (E' + 1):
          have hinner_reindex : ∀ (l₀ : ℕ) (B_A : ℝ),
              0 ≤ B_A →
              (∀ k ∈ Finset.Icc 5 E', j ≤ k → l₀ ≤ k - j) →
              (∀ l : ℕ, l₀ ≤ l →
                |afA d (p ^ l)| / (((p ^ l : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) ≤ B_A * pg l) →
              ∑ k ∈ Finset.Icc 5 E',
                (if j ≤ k then
                  |afA d (p ^ (k - j))| / (((p ^ (k - j) : ℕ) : ℝ) ^ ((19 : ℝ) / 20))
                 else 0) ≤ B_A * polyGeomConst := by
            intro l₀ B_A hBA_nn hl₀_cond hA_bd
            set S_jk := (Finset.Icc 5 E').filter (j ≤ ·)
            have hflt : ∑ k ∈ Finset.Icc 5 E',
                (if j ≤ k then
                  |afA d (p ^ (k - j))| / (((p ^ (k - j) : ℕ) : ℝ) ^ ((19 : ℝ) / 20))
                 else 0) =
                ∑ k ∈ S_jk,
                  (|afA d (p ^ (k - j))| / (((p ^ (k - j) : ℕ) : ℝ) ^ ((19 : ℝ) / 20))) :=
              (Finset.sum_filter (p := (j ≤ ·)) _).symm
            rw [hflt]
            have hinj : Set.InjOn (fun k : ℕ => k - j) (S_jk : Set ℕ) := by
              intro k1 hk1 k2 hk2 heq
              have h1 := (Finset.mem_filter.mp hk1).2
              have h2 := (Finset.mem_filter.mp hk2).2
              dsimp at heq; omega
            calc ∑ k ∈ S_jk,
                    (|afA d (p ^ (k - j))| / (((p ^ (k - j) : ℕ) : ℝ) ^ ((19 : ℝ) / 20)))
                ≤ ∑ k ∈ S_jk, B_A * pg (k - j) := by
                  refine Finset.sum_le_sum fun k hk => ?_
                  rcases Finset.mem_filter.mp hk with ⟨hk_icc, hjk⟩
                  exact hA_bd (k - j) (hl₀_cond k hk_icc hjk)
              _ = ∑ l ∈ S_jk.image (· - j), B_A * pg l :=
                  (Finset.sum_image (f := fun l : ℕ => B_A * pg l) hinj).symm
              _ ≤ ∑' l : ℕ, B_A * pg l :=
                  (summable_polyGeom_1_20.mul_left B_A).sum_le_tsum _
                    fun l _ => mul_nonneg hBA_nn (hpg_nn l)
              _ = B_A * polyGeomConst := tsum_mul_left
          rcases eq_or_ne j 0 with rfl | hj0
          · simp only [↓reduceIte, pow_zero, hM0, abs_one, Nat.cast_one, Real.one_rpow,
              div_one, one_mul]
            have hin := hinner_reindex 5 ((p : ℝ) ^ (-(6 : ℝ) / 5)) (by positivity)
              (fun k hk _ => by have := (Finset.mem_Icc.mp hk).1; omega) hA_l5
            rw [show (-(6 : ℝ) / 5) = -((6 : ℝ) / 5) by ring, Real.rpow_neg hp_pos.le] at hin
            calc ∑ k ∈ Finset.Icc 5 E', _
                ≤ ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹ * polyGeomConst := hin
              _ ≤ (1 + polyGeomConst) * ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹ := by
                  nlinarith [inv_nonneg.mpr (Real.rpow_nonneg hp_pos.le ((6 : ℝ) / 5))]
          rcases eq_or_ne j 1 with rfl | hj1
          · simp only [Nat.one_ne_zero, ↓reduceIte, pow_one, hM1, abs_zero, zero_div, zero_mul]
            have := polyGeomConst_nonneg
            positivity
          by_cases hj4 : j ≤ 4
          · simp only [hj0, ↓reduceIte]
            have hj2 : 2 ≤ j := by omega
            have hM_div : |afMInv d (p ^ j)| / (((p ^ j : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) ≤
                144 * (p : ℝ) ^ (-(4 : ℝ) / 5) := by
              have h1 := hM_j1 j hj2 hj16
              have hden : (p : ℝ) ^ (j - 1) * (p : ℝ) ^ ((4 : ℝ) / 5) ≤
                  ((p ^ j : ℕ) : ℝ) ^ ((19 : ℝ) / 20) := by
                have hadd_p : (p : ℝ) ^ (j - 1) * (p : ℝ) ^ ((4 : ℝ) / 5) =
                    (p : ℝ) ^ (((j - 1 : ℕ) : ℝ) + (4 : ℝ) / 5) := by
                  rw [Real.rpow_add hp_pos, Real.rpow_natCast]
                rw [hadd_p]
                push_cast; rw [← Real.rpow_natCast (p : ℝ) j, ← Real.rpow_mul hp_pos.le]
                refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
                have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
                  simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ j)
                have hj4r : (j : ℝ) ≤ 4 := by exact_mod_cast hj4
                rw [hcast]; linarith
              rw [show (-(4 : ℝ) / 5) = -((4 : ℝ) / 5) by ring, Real.rpow_neg hp_pos.le]
              calc |afMInv d (p ^ j)| / (((p ^ j : ℕ) : ℝ) ^ ((19 : ℝ) / 20))
                  ≤ (144 * (p : ℝ) ^ (j - 1)) / ((p : ℝ) ^ (j - 1) * (p : ℝ) ^ ((4 : ℝ) / 5)) :=
                    div_le_div₀ (by positivity) h1 (by positivity) hden
                _ = 144 * ((p : ℝ) ^ ((4 : ℝ) / 5))⁻¹ := by
                    field_simp [hp_pos.ne', pow_ne_zero (j - 1) hp_pos.ne']
            have hA_l1 : ∀ l : ℕ, 1 ≤ l →
                |afA d (p ^ l)| / (((p ^ l : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) ≤
                  (p : ℝ) ^ (-(3 : ℝ) / 5) * pg l := by
              intro l hl1
              rcases eq_or_ne l 1 with rfl | hl_ne1
              · rw [pow_one, hA1, abs_zero, zero_div]
                exact mul_nonneg (by positivity) (hpg_nn 1)
              · exact hA_l2 l (by omega)
            have hin := hinner_reindex 1 ((p : ℝ) ^ (-(3 : ℝ) / 5)) (by positivity)
              (fun k hk _ => by have := (Finset.mem_Icc.mp hk).1; omega) hA_l1
            have hprod_p : (p : ℝ) ^ (-(4 : ℝ) / 5) * (p : ℝ) ^ (-(3 : ℝ) / 5) ≤
                ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹ := by
              rw [← Real.rpow_add hp_pos, ← Real.rpow_neg hp_pos.le]
              exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
            have hpg_nn_c := polyGeomConst_nonneg
            calc (|afMInv d (p ^ j)| / (((p ^ j : ℕ) : ℝ) ^ ((19 : ℝ) / 20))) *
                    ∑ k ∈ Finset.Icc 5 E', _
                ≤ (144 * (p : ℝ) ^ (-(4 : ℝ) / 5)) * ((p : ℝ) ^ (-(3 : ℝ) / 5) * polyGeomConst) :=
                  mul_le_mul hM_div hin (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
                    (by positivity)
              _ = 144 * polyGeomConst * ((p : ℝ) ^ (-(4 : ℝ) / 5) * (p : ℝ) ^ (-(3 : ℝ) / 5)) := by
                  ring
              _ ≤ 144 * polyGeomConst * ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹ :=
                  mul_le_mul_of_nonneg_left hprod_p (by positivity)
              _ ≤ 144 * (1 + polyGeomConst) * ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹ := by
                  nlinarith [inv_nonneg.mpr (Real.rpow_nonneg hp_pos.le ((6 : ℝ) / 5))]
          · simp only [hj0, ↓reduceIte]
            have hj5 : 5 ≤ j := by omega
            have hM_div : |afMInv d (p ^ j)| / (((p ^ j : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) ≤
                144 * ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹ := by
              have h2 := hM_j2 j hj5 hj16
              have hden : (p : ℝ) ^ (j - 2) * (p : ℝ) ^ ((6 : ℝ) / 5) ≤
                  ((p ^ j : ℕ) : ℝ) ^ ((19 : ℝ) / 20) := by
                have hadd_p : (p : ℝ) ^ (j - 2) * (p : ℝ) ^ ((6 : ℝ) / 5) =
                    (p : ℝ) ^ (((j - 2 : ℕ) : ℝ) + (6 : ℝ) / 5) := by
                  rw [Real.rpow_add hp_pos, Real.rpow_natCast]
                rw [hadd_p]
                push_cast; rw [← Real.rpow_natCast (p : ℝ) j, ← Real.rpow_mul hp_pos.le]
                refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
                have hcast : ((j - 2 : ℕ) : ℝ) = (j : ℝ) - 2 := by
                  simpa using Nat.cast_sub (R := ℝ) (by omega : 2 ≤ j)
                have hj16r : (j : ℝ) ≤ 16 := by exact_mod_cast hj16
                rw [hcast]; linarith
              calc |afMInv d (p ^ j)| / (((p ^ j : ℕ) : ℝ) ^ ((19 : ℝ) / 20))
                  ≤ (144 * (p : ℝ) ^ (j - 2)) / ((p : ℝ) ^ (j - 2) * (p : ℝ) ^ ((6 : ℝ) / 5)) :=
                    div_le_div₀ (by positivity) h2 (by positivity) hden
                _ = 144 * ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹ := by
                    field_simp [hp_pos.ne', pow_ne_zero (j - 2) hp_pos.ne']
            have hA_l0 : ∀ l : ℕ, 0 ≤ l →
                |afA d (p ^ l)| / (((p ^ l : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) ≤ 1 * pg l := by
              intro l _
              rcases eq_or_ne l 0 with rfl | hl0
              · dsimp [pg]; simp [hA0]
              rcases eq_or_ne l 1 with rfl | hl1
              · rw [pow_one, hA1, abs_zero, zero_div, one_mul]; exact hpg_nn 1
              have hle := hA_l2 l (by omega)
              have hp_le1 : (p : ℝ) ^ (-(3 : ℝ) / 5) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)
              exact le_trans hle (mul_le_mul_of_nonneg_right hp_le1 (hpg_nn l))
            have hin := hinner_reindex 0 1 zero_le_one (fun _ _ _ => Nat.zero_le _) hA_l0
            rw [one_mul] at hin
            have hpg_nn_c := polyGeomConst_nonneg
            calc (|afMInv d (p ^ j)| / (((p ^ j : ℕ) : ℝ) ^ ((19 : ℝ) / 20))) *
                    ∑ k ∈ Finset.Icc 5 E', _
                ≤ (144 * ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹) * (1 + polyGeomConst) :=
                  mul_le_mul hM_div (by linarith)
                    (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)
              _ = 144 * (1 + polyGeomConst) * ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹ := by ring
      _ = (2305 * (1 + polyGeomConst)) * ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹ := by
          rw [← Finset.sum_mul, Finset.sum_range_succ']
          simp only [Nat.succ_ne_zero, ↓reduceIte, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          ring
  calc ∑ k ∈ Finset.range (E + 1), termH k
      ≤ ∑ k ∈ Finset.range (E' + 1), termH k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_E' fun k _ _ => hterm_nn k
    _ = (∑ k ∈ Finset.range 5, termH k) + ∑ k ∈ Finset.Icc 5 E', termH k := hsplit5
    _ ≤ (1 + 28 * ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹) +
          (2305 * (1 + polyGeomConst)) * ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹ :=
        add_le_add hlow5 htail5
    _ = 1 + (28 + 2305 * (1 + polyGeomConst)) * ((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹ := by ring

private lemma sum_afH_bad_prime_pow_rpow_le {d : ℤ} (hd : d ≠ 0) {p P₀ : ℕ}
    (hp : p.Prime) (hp_le : p ≤ P₀) (E : ℕ) :
    (∑ k ∈ Finset.range (E + 1),
      |afH d (p ^ k)| / (((p ^ k : ℕ) : ℝ) ^ ((19 : ℝ) / 20))) ≤
      1 + 2448 * ((P₀ : ℝ) ^ 16) *
        (((P₀ + 4 * d.natAbs : ℕ) : ℝ) * (d.natAbs : ℝ)) * polyGeomConst := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rcases afMInv_prime_pow_low_and_bound d hp with ⟨hM0, hM1, _, _, _, hM_j1, _⟩
  have hP0 : (p : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast hp_le
  have hM_unif : ∀ j ∈ Finset.range 17,
      |afMInv d (p ^ j)| / (((p ^ j : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) ≤ 144 * (P₀ : ℝ) ^ 16 := by
    intro j hj
    have hj16 : j ≤ 16 := by have := Finset.mem_range.mp hj; omega
    have hP0_16_ge1 : (1 : ℝ) ≤ (P₀ : ℝ) ^ 16 :=
      one_le_pow₀ (le_trans (by exact_mod_cast hp.pos) hP0)
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [pow_zero, hM0, abs_one, Nat.cast_one, Real.one_rpow, div_one]
      linarith
    rcases eq_or_ne j 1 with rfl | hj1
    · simp only [pow_one, hM1, abs_zero, zero_div]
      positivity
    have hj2 : 2 ≤ j := by omega
    have hden_ge1 : (1 : ℝ) ≤ ((p ^ j : ℕ) : ℝ) ^ ((19 : ℝ) / 20) :=
      Real.one_le_rpow (by exact_mod_cast pow_pos hp.pos j) (by norm_num)
    calc |afMInv d (p ^ j)| / (((p ^ j : ℕ) : ℝ) ^ ((19 : ℝ) / 20))
        ≤ |afMInv d (p ^ j)| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hden_ge1
      _ = |afMInv d (p ^ j)| := div_one _
      _ ≤ 144 * (p : ℝ) ^ (j - 1) := hM_j1 j hj2 hj16
      _ ≤ 144 * (p : ℝ) ^ 16 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by exact_mod_cast hp.pos) (by omega)) (by norm_num)
      _ ≤ 144 * (P₀ : ℝ) ^ 16 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp_pos.le hP0 16) (by norm_num)
  set K_P0 : ℝ := ((P₀ + 4 * d.natAbs : ℕ) : ℝ) * (d.natAbs : ℝ)
  have hKP0_ge : (((p + 4 * d.natAbs : ℕ) : ℝ) * (d.natAbs : ℝ)) ≤ K_P0 := by
    dsimp [K_P0]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hp_le _)
      (Nat.cast_nonneg _)
  let pg : ℕ → ℝ := fun l => 2 * ((l : ℝ) + 1) ^ 5 * ((2 : ℝ) ^ (-(1 : ℝ) / 20)) ^ l
  calc ∑ k ∈ Finset.range (E + 1),
          |afH d (p ^ k)| / (((p ^ k : ℕ) : ℝ) ^ ((19 : ℝ) / 20))
      ≤ ∑ k ∈ Finset.range (E + 1),
          ∑ j ∈ Finset.range 17,
            (|afMInv d (p ^ j)| / (((p ^ j : ℕ) : ℝ) ^ ((19 : ℝ) / 20))) *
              (if j ≤ k then
                |afA d (p ^ (k - j))| / (((p ^ (k - j) : ℕ) : ℝ) ^ ((19 : ℝ) / 20))
               else 0) :=
        Finset.sum_le_sum fun k _ => abs_afH_prime_pow_div_rpow_le d hp k
    _ = ∑ j ∈ Finset.range 17,
          (|afMInv d (p ^ j)| / (((p ^ j : ℕ) : ℝ) ^ ((19 : ℝ) / 20))) *
            ∑ k ∈ Finset.range (E + 1),
              (if j ≤ k then
                |afA d (p ^ (k - j))| / (((p ^ (k - j) : ℕ) : ℝ) ^ ((19 : ℝ) / 20))
               else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ _j ∈ Finset.range 17, (144 * (P₀ : ℝ) ^ 16) * (K_P0 * polyGeomConst) := by
        refine Finset.sum_le_sum fun j hj => ?_
        refine mul_le_mul (hM_unif j hj) ?_
          (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)
        set S_jk := (Finset.range (E + 1)).filter (j ≤ ·)
        rw [← Finset.sum_filter (p := (j ≤ ·))]
        have hinj : Set.InjOn (fun k : ℕ => k - j) (S_jk : Set ℕ) := by
          intro k1 hk1 k2 hk2 heq
          change k1 - j = k2 - j at heq
          have h1 := (Finset.mem_filter.mp hk1).2
          have h2 := (Finset.mem_filter.mp hk2).2
          omega
        have hpg_nn : ∀ l : ℕ, 0 ≤ pg l := fun l => by
          show 0 ≤ 2 * ((l : ℝ) + 1) ^ 5 * ((2 : ℝ) ^ (-(1 : ℝ) / 20)) ^ l
          positivity
        calc ∑ k ∈ S_jk, (|afA d (p ^ (k - j))| / (((p ^ (k - j) : ℕ) : ℝ) ^ ((19 : ℝ) / 20)))
            ≤ ∑ k ∈ S_jk, K_P0 * pg (k - j) :=
              Finset.sum_le_sum fun k _ =>
                le_trans (afA_any_prime_pow_rpow_bound hd hp (k - j))
                  (mul_le_mul_of_nonneg_right hKP0_ge (hpg_nn (k - j)))
          _ = ∑ l ∈ S_jk.image (· - j), K_P0 * pg l :=
              (Finset.sum_image (f := fun l : ℕ => K_P0 * pg l) hinj).symm
          _ ≤ ∑' l : ℕ, K_P0 * pg l :=
              (summable_polyGeom_1_20.mul_left K_P0).sum_le_tsum _
                fun l _ => mul_nonneg (by dsimp [K_P0]; positivity) (hpg_nn l)
          _ = K_P0 * polyGeomConst := tsum_mul_left
    _ ≤ 1 + 2448 * ((P₀ : ℝ) ^ 16) * K_P0 * polyGeomConst := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        linarith
private def primesUpTo (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter Nat.Prime

private lemma prod_pow_factorization_of_primeFactors_subset {S : Finset ℕ}
    (_hS : ∀ p ∈ S, p.Prime) {n : ℕ} (hn : 1 ≤ n) (hsub : n.primeFactors ⊆ S) :
    ∏ p ∈ S, p ^ (n.factorization p) = n := by
  have hsupp : n.factorization.support ⊆ S := by
    rwa [Nat.support_factorization]
  have hsub_eq : ∏ p ∈ n.factorization.support, p ^ (n.factorization p) =
      ∏ p ∈ S, p ^ (n.factorization p) :=
    Finset.prod_subset hsupp fun p _ hp_not => by
      rw [Finsupp.notMem_support_iff.mp hp_not, pow_zero]
  rw [← hsub_eq]
  exact Nat.prod_factorization_pow_eq_self (by omega)

private lemma isMultiplicative_prod_prime_pow {φ : ArithmeticFunction ℝ}
    (hφ : IsMultiplicative φ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ) :
    φ (∏ p ∈ S, p ^ (e p)) = ∏ p ∈ S, φ (p ^ (e p)) := by
  induction S using Finset.cons_induction with
  | empty => simp [hφ.map_one]
  | cons p0 S' hp0_not ih =>
    have hp0 : p0.Prime := hS p0 (Finset.mem_cons_self p0 S')
    have hS' : ∀ q ∈ S', q.Prime := fun q hq => hS q (Finset.mem_cons_of_mem hq)
    have hcop : Nat.Coprime (p0 ^ (e p0)) (∏ q ∈ S', q ^ (e q)) :=
      Nat.Coprime.prod_right fun q hq =>
        (((Nat.coprime_primes hp0 (hS' q hq)).mpr fun heq => hp0_not (heq ▸ hq)).pow_left _).pow_right _
    rw [Finset.prod_cons, Finset.prod_cons, hφ.map_mul_of_coprime hcop, ih hS']

private def smoothSet (S : Finset ℕ) (E : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (∏ p ∈ S, p ^ E)).filter fun n =>
    n.primeFactors ⊆ S ∧ ∀ p ∈ S, n.factorization p ≤ E

private lemma nat_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' _ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact Nat.mul_le_mul (h a (Finset.mem_cons_self a s'))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

private lemma real_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (α : ℝ) :
    (∏ i ∈ s, f i) ^ α = ∏ i ∈ s, (f i) ^ α := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' _ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons,
      Real.mul_rpow (hf a (Finset.mem_cons_self a s'))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' _ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_cons_self a s')
    have ha_le : f a ≤ g a := hfg a (Finset.mem_cons_self a s')
    exact mul_le_mul ha_le
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
        (fun i hi => hfg i (Finset.mem_cons_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi))
      (le_trans ha_nn ha_le)

private lemma mem_smoothSet_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (E n : ℕ) :
    n ∈ smoothSet S E ↔
      1 ≤ n ∧ n.primeFactors ⊆ S ∧ ∀ p ∈ S, n.factorization p ≤ E := by
  simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hn1, _⟩, hsub, hexp⟩
    exact ⟨hn1, hsub, hexp⟩
  · rintro ⟨hn1, hsub, hexp⟩
    refine ⟨⟨hn1, ?_⟩, hsub, hexp⟩
    rw [← prod_pow_factorization_of_primeFactors_subset hS hn1 hsub]
    exact nat_prod_le_prod S (fun p => p ^ (n.factorization p)) (fun p => p ^ E)
      fun p hp => Nat.pow_le_pow_right (hS p hp).pos (hexp p hp)

private lemma Icc_subset_smoothSet_primesUpTo {N E : ℕ} (hNE : N ≤ E) :
    Finset.Icc 1 N ⊆ smoothSet (primesUpTo N) E := by
  have hP : ∀ p ∈ primesUpTo N, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).2
  intro n hn
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
  rw [mem_smoothSet_iff hP E n]
  refine ⟨hn1, ?_, ?_⟩
  · intro p hp
    obtain ⟨hp_pr, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hp_le : p ≤ N := le_trans (Nat.le_of_dvd hn1 hp_dvd) hnN
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp_le), hp_pr⟩
  · intro p hp
    have hp_pr : p.Prime := hP p hp
    have hdvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
    have hpow_le : p ^ (n.factorization p) ≤ N := le_trans (Nat.le_of_dvd hn1 hdvd) hnN
    have h2_le : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
      Nat.pow_le_pow_left hp_pr.two_le _
    exact le_trans (le_of_lt (lt_of_lt_of_le (Nat.lt_pow_self one_lt_two) (le_trans h2_le hpow_le))) hNE

private lemma sum_smoothSet_prod_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (E : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ n ∈ smoothSet S E, ∏ p ∈ S, f p (n.factorization p) =
      ∏ p ∈ S, ∑ e ∈ Finset.range (E + 1), f p e := by
  induction S using Finset.cons_induction with
  | empty =>
    have heq : smoothSet ∅ E = {1} := by
      ext n
      rw [mem_smoothSet_iff (fun _ h => (Finset.notMem_empty _ h).elim) E n, Finset.mem_singleton]
      constructor
      · rintro ⟨hn1, hsub, _⟩
        have := prod_pow_factorization_of_primeFactors_subset
          (fun _ h => (Finset.notMem_empty _ h).elim) hn1 hsub
        simpa using this.symm
      · rintro rfl; simp
    rw [heq]; simp
  | cons p0 S' hp0_not ih =>
    have hp0 : p0.Prime := hS p0 (Finset.mem_cons_self p0 S')
    have hS' : ∀ q ∈ S', q.Prime := fun q hq => hS q (Finset.mem_cons_of_mem hq)
    let slice : ℕ → Finset ℕ := fun e => (smoothSet S' E).image (fun m => p0 ^ e * m)
    have hp0_not_m : ∀ m ∈ smoothSet S' E, ¬ (p0 ∣ m) := by
      intro m hm hd
      rcases (mem_smoothSet_iff hS' E m).mp hm with ⟨hm1, hm_sub, _⟩
      exact hp0_not (hm_sub (Nat.mem_primeFactors.mpr ⟨hp0, hd, by omega⟩))
    have hfac_mul_p0 : ∀ e : ℕ, ∀ m ∈ smoothSet S' E,
        (p0 ^ e * m).factorization p0 = e := by
      intro e m hm
      rcases (mem_smoothSet_iff hS' E m).mp hm with ⟨hm1, _, _⟩
      rw [Nat.factorization_mul (pow_ne_zero e hp0.ne_zero) (by omega),
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
        hp0.factorization_self, smul_eq_mul, mul_one,
        Nat.factorization_eq_zero_of_not_dvd (hp0_not_m m hm), add_zero]
    have hfac_mul_q : ∀ e : ℕ, ∀ m ∈ smoothSet S' E, ∀ q ∈ S',
        (p0 ^ e * m).factorization q = m.factorization q := by
      intro e m hm q hq
      rcases (mem_smoothSet_iff hS' E m).mp hm with ⟨hm1, _, _⟩
      have hqp0 : q ≠ p0 := fun heq => hp0_not (heq ▸ hq)
      have hnpq : ¬ (q ∣ p0 ^ e) := fun hd =>
        hqp0 (((Nat.dvd_prime hp0).mp ((hS' q hq).dvd_of_dvd_pow hd)).resolve_left
          (hS' q hq).ne_one)
      rw [Nat.factorization_mul (pow_ne_zero e hp0.ne_zero) (by omega),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnpq, zero_add]
    have hpart : smoothSet (Finset.cons p0 S' hp0_not) E =
        (Finset.range (E + 1)).biUnion slice := by
      ext n
      rw [mem_smoothSet_iff hS E n, Finset.mem_biUnion]
      constructor
      · rintro ⟨hn1, hsub, hexp⟩
        set e0 := n.factorization p0
        set m := ∏ q ∈ S', q ^ (n.factorization q)
        have hm1 : 1 ≤ m := Finset.prod_pos fun q hq => pow_pos (hS' q hq).pos _
        have hn_split : n = p0 ^ e0 * m := by
          have := (prod_pow_factorization_of_primeFactors_subset hS hn1 hsub).symm
          rwa [Finset.prod_cons] at this
        have hm_sub : m.primeFactors ⊆ S' := by
          intro q hq
          obtain ⟨hq_pr, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
          rcases (hq_pr.prime.dvd_finsetProd_iff _).mp hq_dvd with ⟨r, hr_S', hq_r⟩
          have hr_pr : r.Prime := hS' r hr_S'
          have heq : q = r := (Nat.dvd_prime hr_pr).mp (hq_pr.dvd_of_dvd_pow hq_r)
            |>.resolve_left hq_pr.ne_one
          rwa [heq]
        have hm_fac : ∀ q ∈ S', m.factorization q = n.factorization q := by
          intro q hq
          have hqp0 : q ≠ p0 := fun heq => hp0_not (heq ▸ hq)
          have hnpq : ¬ (q ∣ p0 ^ e0) := fun hd =>
            hqp0 (((Nat.dvd_prime hp0).mp ((hS' q hq).dvd_of_dvd_pow hd)).resolve_left
              (hS' q hq).ne_one)
          rw [hn_split, Nat.factorization_mul (pow_ne_zero e0 hp0.ne_zero) (by omega),
            Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnpq, zero_add]
        have hm_smooth : m ∈ smoothSet S' E := by
          rw [mem_smoothSet_iff hS' E m]
          exact ⟨hm1, hm_sub, fun q hq => by
            rw [hm_fac q hq]; exact hexp q (Finset.mem_cons_of_mem hq)⟩
        have he0_le : e0 ≤ E := hexp p0 (Finset.mem_cons_self p0 S')
        exact ⟨e0, Finset.mem_range.mpr (Nat.lt_succ_of_le he0_le),
          Finset.mem_image.mpr ⟨m, hm_smooth, hn_split.symm⟩⟩
      · rintro ⟨e, he_rng, hn_img⟩
        obtain ⟨m, hm_smooth, rfl⟩ := Finset.mem_image.mp hn_img
        rcases (mem_smoothSet_iff hS' E m).mp hm_smooth with ⟨hm1, hm_sub, hm_exp⟩
        refine ⟨Nat.mul_pos (pow_pos hp0.pos e) hm1, ?_, ?_⟩
        · intro q hq
          obtain ⟨hq_pr, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
          rcases hq_pr.dvd_mul.mp hq_dvd with hq_p0 | hq_m
          · have heq : q = p0 := (Nat.dvd_prime hp0).mp (hq_pr.dvd_of_dvd_pow hq_p0)
              |>.resolve_left hq_pr.ne_one
            rw [heq]; exact Finset.mem_cons_self p0 S'
          · exact Finset.mem_cons_of_mem (hm_sub (Nat.mem_primeFactors.mpr ⟨hq_pr, hq_m, by omega⟩))
        · intro q hq
          rcases Finset.mem_cons.mp hq with rfl | hqS'
          · rw [hfac_mul_p0 e m hm_smooth]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp he_rng)
          · rw [hfac_mul_q e m hm_smooth q hqS']; exact hm_exp q hqS'
    have hdisj : (Finset.range (E + 1) : Set ℕ).PairwiseDisjoint slice := by
      intro e₁ _ e₂ _ hne
      refine Finset.disjoint_left.mpr fun n hn₁ hn₂ => ?_
      obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hn₁
      obtain ⟨m₂, hm₂, heq⟩ := Finset.mem_image.mp hn₂
      have hf1 := hfac_mul_p0 e₁ m₁ hm₁
      have hf2 := hfac_mul_p0 e₂ m₂ hm₂
      rw [heq] at hf2
      exact hne (hf1.symm.trans hf2)
    rw [hpart, Finset.sum_biUnion hdisj]
    have hslice_eq : ∀ e ∈ Finset.range (E + 1),
        (∑ n ∈ slice e, ∏ p ∈ Finset.cons p0 S' hp0_not, f p (n.factorization p)) =
          f p0 e * ∏ q ∈ S', ∑ e' ∈ Finset.range (E + 1), f q e' := by
      intro e _
      have hinj : Function.Injective (fun m : ℕ => p0 ^ e * m) :=
        fun a b h => Nat.mul_left_cancel (pow_pos hp0.pos e) h
      dsimp [slice]
      rw [Finset.sum_image fun a _ b _ h => hinj h]
      have hcongr : ∀ m ∈ smoothSet S' E,
          (∏ p ∈ Finset.cons p0 S' hp0_not, f p ((p0 ^ e * m).factorization p)) =
            f p0 e * ∏ q ∈ S', f q (m.factorization q) := by
        intro m hm
        rw [Finset.prod_cons, hfac_mul_p0 e m hm]
        congr 1
        exact Finset.prod_congr rfl fun q hq => by rw [hfac_mul_q e m hm q hq]
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, ih hS']
    rw [Finset.sum_congr rfl hslice_eq, ← Finset.sum_mul, Finset.prod_cons]

/-- **`σ = 19 / 20` Absolute Summability of `h_d = A_d * M_d⁻¹`**:
For every non-square `d : ℤ`, `∑_{m ≥ 1} |h_d(m)| / m^{19/20} < ∞`. -/
theorem summable_abs_afH_div_rpow_19_20 {d : ℤ} (hd : ¬ IsSquare d) :
    Summable fun m : ℕ => |afH d m| / (m : ℝ) ^ ((19 : ℝ) / 20) := by
  have hd0 : d ≠ 0 := ne_zero_of_not_isSquare hd
  have hmult := isMultiplicative_afH hd
  let g : ℕ → ℝ := fun m => |afH d m| / (m : ℝ) ^ ((19 : ℝ) / 20)
  have hg_nn : ∀ m : ℕ, 0 ≤ g m := fun m => div_nonneg (abs_nonneg _) (by positivity)
  have hg0 : g 0 = 0 := by dsimp [g]; simp
  set P₀ : ℕ := 2 * d.natAbs + 2
  set C_bad : ℝ := 1 + 2448 * ((P₀ : ℝ) ^ 16) *
    (((P₀ + 4 * d.natAbs : ℕ) : ℝ) * (d.natAbs : ℝ)) * polyGeomConst
  have hC_bad_ge1 : 1 ≤ C_bad := by
    have := polyGeomConst_nonneg
    dsimp [C_bad]
    have hnn : 0 ≤ 2448 * ((P₀ : ℝ) ^ 16) *
        (((P₀ + 4 * d.natAbs : ℕ) : ℝ) * (d.natAbs : ℝ)) * polyGeomConst := by positivity
    linarith
  set C_unr : ℝ := 28 + 2305 * (1 + polyGeomConst)
  have hC_unr_nn : 0 ≤ C_unr := by
    have := polyGeomConst_nonneg
    dsimp [C_unr]; positivity
  have hsum_65 : Summable fun p : ℕ => C_unr * (((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 6 / 5)).mul_left C_unr
  set S_65 : ℝ := ∑' p : ℕ, C_unr * (((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹)
  set C_tot : ℝ := C_bad ^ (P₀ + 1) * Real.exp S_65
  refine summable_of_sum_range_le (c := C_tot) hg_nn fun K => ?_
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · simp; dsimp [C_tot]
    exact mul_nonneg (pow_nonneg (le_trans zero_le_one hC_bad_ge1) _) (Real.exp_pos _).le
  · set N : ℕ := K
    have hrange_sub : (Finset.range K).erase 0 ⊆ Finset.Icc 1 N := by
      intro m hm
      rcases Finset.mem_erase.mp hm with ⟨hm0, hmr⟩
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm0, le_of_lt (Finset.mem_range.mp hmr)⟩
    have hsum_le_Icc : ∑ m ∈ Finset.range K, g m ≤ ∑ m ∈ Finset.Icc 1 N, g m := by
      have h0_mem : (0 : ℕ) ∈ Finset.range K := Finset.mem_range.mpr hK_pos
      rw [← Finset.add_sum_erase _ _ h0_mem, hg0, zero_add]
      exact Finset.sum_le_sum_of_subset_of_nonneg hrange_sub fun _ _ _ => hg_nn _
    have hP : ∀ p ∈ primesUpTo N, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).2
    let f_loc : ℕ → ℕ → ℝ := fun p e =>
      |afH d (p ^ e)| / (((p ^ e : ℕ) : ℝ) ^ ((19 : ℝ) / 20))
    have hIcc_le_smooth : ∑ m ∈ Finset.Icc 1 N, g m ≤
        ∑ m ∈ smoothSet (primesUpTo N) N, ∏ p ∈ primesUpTo N, f_loc p (m.factorization p) := by
      refine le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_smoothSet_primesUpTo le_rfl)
          fun _ _ _ => hg_nn _)
        (Finset.sum_le_sum fun m hm_sm => le_of_eq ?_)
      rcases (mem_smoothSet_iff hP N m).mp hm_sm with ⟨hm1, hm_sub, _⟩
      have hm_prod := prod_pow_factorization_of_primeFactors_subset hP hm1 hm_sub
      dsimp [g, f_loc]
      have hH_prod : |afH d m| = ∏ p ∈ primesUpTo N, |afH d (p ^ (m.factorization p))| := by
        conv_lhs => rw [← hm_prod, isMultiplicative_prod_prime_pow hmult hP]
        exact Finset.abs_prod _ _
      have hpow_prod : (m : ℝ) ^ ((19 : ℝ) / 20) =
          ∏ p ∈ primesUpTo N, (((p ^ (m.factorization p) : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) := by
        conv_lhs => rw [← hm_prod]
        push_cast
        rw [real_prod_rpow (primesUpTo N) (fun p => (p : ℝ) ^ (m.factorization p))
          (fun _ _ => by positivity) ((19 : ℝ) / 20)]
      rw [hH_prod, hpow_prod, Finset.prod_div_distrib]
    rw [sum_smoothSet_prod_eq hP N f_loc] at hIcc_le_smooth
    let F_N : ℕ → ℝ := fun p => ∑ e ∈ Finset.range (N + 1), f_loc p e
    have hF_ge1 : ∀ p ∈ primesUpTo N, 1 ≤ F_N p := by
      intro p _
      have h0_mem : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
      dsimp [F_N]
      rw [← Finset.add_sum_erase _ _ h0_mem]
      have hf0 : f_loc p 0 = 1 := by
        dsimp [f_loc]; simp [hmult.map_one]
      rw [hf0]
      have hrest : 0 ≤ ∑ e ∈ (Finset.range (N + 1)).erase 0, f_loc p e :=
        Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (by positivity)
      linarith
    set S_bad := (primesUpTo N).filter (· ≤ P₀)
    set S_unr := (primesUpTo N).filter (fun p => ¬ (p ≤ P₀))
    have hsplit_prod :
        (∏ p ∈ primesUpTo N, F_N p) = (∏ p ∈ S_bad, F_N p) * (∏ p ∈ S_unr, F_N p) :=
      (Finset.prod_filter_mul_prod_filter_not (primesUpTo N) (· ≤ P₀) F_N).symm
    have hbad_prod_le : (∏ p ∈ S_bad, F_N p) ≤ C_bad ^ (P₀ + 1) := by
      have hsub_bad : S_bad ⊆ Finset.range (P₀ + 1) := fun p hp =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
      have hcard_bad : #S_bad ≤ P₀ + 1 :=
        le_trans (Finset.card_le_card hsub_bad) (le_of_eq (Finset.card_range (P₀ + 1)))
      calc ∏ p ∈ S_bad, F_N p
          ≤ ∏ _p ∈ S_bad, C_bad :=
            real_prod_le_prod S_bad F_N (fun _ => C_bad)
              (fun p hp => le_trans zero_le_one (hF_ge1 p (Finset.mem_filter.mp hp).1))
              (fun p hp => by
                rcases Finset.mem_filter.mp hp with ⟨hpN, hp_le⟩
                exact sum_afH_bad_prime_pow_rpow_le hd0 (hP p hpN) hp_le N)
        _ = C_bad ^ (#S_bad) := Finset.prod_const C_bad
        _ ≤ C_bad ^ (P₀ + 1) := pow_le_pow_right₀ hC_bad_ge1 hcard_bad
    have hunr_prod_le : (∏ p ∈ S_unr, F_N p) ≤ Real.exp S_65 := by
      calc ∏ p ∈ S_unr, F_N p
          ≤ ∏ p ∈ S_unr, Real.exp (C_unr * (((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹)) :=
            real_prod_le_prod S_unr F_N _
              (fun p hp => le_trans zero_le_one (hF_ge1 p (Finset.mem_filter.mp hp).1))
              (fun p hp => by
                rcases Finset.mem_filter.mp hp with ⟨hpN, hgt⟩
                have hp_pr := hP p hpN
                have hp_gt : P₀ < p := lt_of_not_ge hgt
                have hp2 : p ≠ 2 := by dsimp [P₀] at hp_gt; omega
                have hpd : ¬ ((p : ℤ) ∣ d) := by
                  intro hdvd
                  have hnat : p ∣ d.natAbs := by
                    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
                    rwa [Int.natAbs_natCast] at h1
                  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hd0) hnat
                  dsimp [P₀] at hp_gt; omega
                calc F_N p
                    ≤ 1 + C_unr * (((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹) :=
                      sum_afH_good_prime_pow_rpow_le hd0 hp_pr hp2 hpd N
                  _ = C_unr * (((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹) + 1 := add_comm _ _
                  _ ≤ Real.exp (C_unr * (((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹)) := Real.add_one_le_exp _)
        _ = Real.exp (∑ p ∈ S_unr, C_unr * (((p : ℝ) ^ ((6 : ℝ) / 5))⁻¹)) :=
            (Real.exp_sum S_unr _).symm
        _ ≤ Real.exp S_65 :=
            Real.exp_le_exp.mpr
              (hsum_65.sum_le_tsum S_unr fun _ _ => mul_nonneg hC_unr_nn (by positivity))
    calc ∑ m ∈ Finset.range K, g m
        ≤ ∑ m ∈ Finset.Icc 1 N, g m := hsum_le_Icc
      _ ≤ ∏ p ∈ primesUpTo N, F_N p := hIcc_le_smooth
      _ = (∏ p ∈ S_bad, F_N p) * (∏ p ∈ S_unr, F_N p) := hsplit_prod
      _ ≤ C_bad ^ (P₀ + 1) * Real.exp S_65 :=
          mul_le_mul hbad_prod_le hunr_prod_le
            (Finset.prod_nonneg fun p hp =>
              le_trans zero_le_one (hF_ge1 p (Finset.mem_filter.mp hp).1))
            (pow_nonneg (le_trans zero_le_one hC_bad_ge1) _)

theorem summable_abs_afH_div_self {d : ℤ} (hd : ¬ IsSquare d) :
    Summable fun m : ℕ => |afH d m| / (m : ℝ) := by
  refine Summable.of_nonneg_of_le
    (fun m => div_nonneg (abs_nonneg _) (Nat.cast_nonneg m))
    (fun m => ?_) (summable_abs_afH_div_rpow_19_20 hd)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hrpow : (m : ℝ) ^ ((19 : ℝ) / 20) ≤ (m : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (m : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hrpow

/-- **Global Adic Euler Product Identification (`∑' m, h_d(m) / m = eulerProductAdic d`)**:
For every non-square integer `d : ℤ`, the absolutely convergent Dirichlet series of `h_d = A_d * M_d⁻¹`
at `s = 1` equals the global non-archimedean Tamagawa Euler product `eulerProductAdic d`. -/
theorem tsum_afH_div_eq_eulerProductAdic {d : ℤ} (hd : ¬ IsSquare d) :
    (∑' m : ℕ, afH d m / (m : ℝ)) = eulerProductAdic d := by
  have hd0 : d ≠ 0 := ne_zero_of_not_isSquare hd
  have hmult := isMultiplicative_afH hd
  have habs_sum := summable_abs_afH_div_self hd
  have h_sum : Summable fun m : ℕ => afH d m / (m : ℝ) := by
    refine Summable.of_norm ?_
    refine habs_sum.congr fun m => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
  -- For fixed N ≥ 1 and any E ≥ N, compare smoothSet (primesUpTo N) E with Icc 1 N:
  have hN_bound : ∀ N : ℕ, 1 ≤ N →
      |(∏ p ∈ primesUpTo N, localEulerFactor d p) -
        (∑ m ∈ Finset.Icc 1 N, afH d m / (m : ℝ))| ≤
      (∑' m : ℕ, |afH d m| / (m : ℝ)) -
        (∑ m ∈ Finset.range (N + 1), |afH d m| / (m : ℝ)) := by
    intro N hN1
    have hP : ∀ p ∈ primesUpTo N, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).2
    let tail_g : ℕ → ℝ := fun m => if N < m then |afH d m| / (m : ℝ) else 0
    have htail_nn : ∀ m, 0 ≤ tail_g m := fun m => by
      dsimp [tail_g]; split_ifs <;> positivity
    have htail_sum : Summable tail_g :=
      Summable.of_nonneg_of_le htail_nn
        (fun m => by
          dsimp [tail_g]; split_ifs
          · exact le_rfl
          · exact div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
        habs_sum
    have htail_eq : ∑' m : ℕ, tail_g m =
        (∑' m : ℕ, |afH d m| / (m : ℝ)) -
          (∑ m ∈ Finset.range (N + 1), |afH d m| / (m : ℝ)) := by
      have hadd : ∀ m : ℕ,
          (if m ≤ N then |afH d m| / (m : ℝ) else 0) + tail_g m = |afH d m| / (m : ℝ) := by
        intro m
        dsimp [tail_g]
        by_cases hm : m ≤ N
        · have hnot : ¬ (N < m) := by omega
          simp [hm, hnot]
        · have hgt : N < m := by omega
          simp [hm, hgt]
      have hfin_has : HasSum (fun m : ℕ => if m ≤ N then |afH d m| / (m : ℝ) else 0)
          (∑ m ∈ Finset.range (N + 1), |afH d m| / (m : ℝ)) := by
        have heq_s : (∑ m ∈ Finset.range (N + 1), |afH d m| / (m : ℝ)) =
            ∑ m ∈ Finset.range (N + 1), (if m ≤ N then |afH d m| / (m : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          simp [this]
        rw [heq_s]
        exact hasSum_sum_of_ne_finset_zero fun m hm => by
          have : ¬ (m ≤ N) := fun hle => hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
          simp [this]
      have htot := hfin_has.add htail_sum.hasSum
      have htot' : HasSum (fun m : ℕ => |afH d m| / (m : ℝ))
          ((∑ m ∈ Finset.range (N + 1), |afH d m| / (m : ℝ)) + ∑' m : ℕ, tail_g m) :=
        htot.congr fun S => Finset.sum_congr rfl fun m _ => hadd m
      linarith [htot'.tsum_eq]
    rw [← htail_eq]
    -- Show the finite-E product inequality for all E ≥ N, then pass E → ∞:
    have hE_le : ∀ E : ℕ, N ≤ E →
        |(∏ p ∈ primesUpTo N, ∑ e ∈ Finset.range (E + 1), afH d (p ^ e) / (p : ℝ) ^ e) -
          (∑ m ∈ Finset.Icc 1 N, afH d m / (m : ℝ))| ≤ ∑' m : ℕ, tail_g m := by
      intro E hNE
      let f_loc : ℕ → ℕ → ℝ := fun p e => afH d (p ^ e) / (p : ℝ) ^ e
      have hprod_smooth :
          ∏ p ∈ primesUpTo N, ∑ e ∈ Finset.range (E + 1), afH d (p ^ e) / (p : ℝ) ^ e =
            ∑ m ∈ smoothSet (primesUpTo N) E, afH d m / (m : ℝ) := by
        rw [← sum_smoothSet_prod_eq hP E f_loc]
        refine Finset.sum_congr rfl fun m hm => ?_
        rcases (mem_smoothSet_iff hP E m).mp hm with ⟨hm1, hm_sub, _⟩
        have hm_prod := prod_pow_factorization_of_primeFactors_subset hP hm1 hm_sub
        dsimp [f_loc]
        have hH_prod : afH d m = ∏ p ∈ primesUpTo N, afH d (p ^ (m.factorization p)) := by
          conv_lhs => rw [← hm_prod, isMultiplicative_prod_prime_pow hmult hP]
        have hm_cast : (m : ℝ) = ∏ p ∈ primesUpTo N, (p : ℝ) ^ (m.factorization p) := by
          conv_lhs => rw [← hm_prod]
          push_cast; rfl
        rw [hH_prod, hm_cast, Finset.prod_div_distrib]
      rw [hprod_smooth]
      have hsub_sm : Finset.Icc 1 N ⊆ smoothSet (primesUpTo N) E :=
        Icc_subset_smoothSet_primesUpTo hNE
      have hdiff_sdiff :
          (∑ m ∈ smoothSet (primesUpTo N) E, afH d m / (m : ℝ)) -
            (∑ m ∈ Finset.Icc 1 N, afH d m / (m : ℝ)) =
          ∑ m ∈ smoothSet (primesUpTo N) E \ Finset.Icc 1 N, afH d m / (m : ℝ) := by
        have hu := Finset.sum_sdiff hsub_sm (f := fun m : ℕ => afH d m / (m : ℝ))
        linarith
      rw [hdiff_sdiff]
      calc |∑ m ∈ smoothSet (primesUpTo N) E \ Finset.Icc 1 N, afH d m / (m : ℝ)|
          ≤ ∑ m ∈ smoothSet (primesUpTo N) E \ Finset.Icc 1 N, |afH d m / (m : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ m ∈ smoothSet (primesUpTo N) E \ Finset.Icc 1 N, tail_g m := by
            refine Finset.sum_congr rfl fun m hm => ?_
            rcases Finset.mem_sdiff.mp hm with ⟨hm_sm, hm_not⟩
            rcases (mem_smoothSet_iff hP E m).mp hm_sm with ⟨hm1, _, _⟩
            have hgt : N < m := by
              by_contra hle
              exact hm_not (Finset.mem_Icc.mpr ⟨hm1, Nat.le_of_not_lt hle⟩)
            dsimp [tail_g]
            simp only [hgt, ↓reduceIte]
            rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
        _ ≤ ∑' m : ℕ, tail_g m := htail_sum.sum_le_tsum _ fun m _ => htail_nn m
    have hE_tendsto :
        Tendsto
          (fun E : ℕ =>
            |(∏ p ∈ primesUpTo N, ∑ e ∈ Finset.range (E + 1), afH d (p ^ e) / (p : ℝ) ^ e) -
              (∑ m ∈ Finset.Icc 1 N, afH d m / (m : ℝ))|)
          atTop
          (𝓝 |(∏ p ∈ primesUpTo N, localEulerFactor d p) -
            (∑ m ∈ Finset.Icc 1 N, afH d m / (m : ℝ))|) := by
      refine Continuous.tendsto continuous_abs _ |>.comp (Tendsto.sub ?_ tendsto_const_nhds)
      refine tendsto_finsetProd (primesUpTo N) fun p hp => ?_
      exact ((hasSum_afH_prime_pow_div hd0 (hP p hp)).1.tendsto_sum_nat).comp
        (tendsto_add_atTop_nat 1)
    exact le_of_tendsto hE_tendsto (Filter.eventually_atTop.mpr ⟨N, hE_le⟩)
  -- Pass N → ∞:
  have hprod_tendsto :
      Tendsto (fun N : ℕ => ∏ p ∈ primesUpTo N, localEulerFactor d p)
        atTop (𝓝 (eulerProductAdic d)) :=
    (tendsto_eulerProductAdic_and_pos hd).1
  have hIcc_eq_range : ∀ N : ℕ,
      ∑ m ∈ Finset.Icc 1 N, afH d m / (m : ℝ) =
        ∑ m ∈ Finset.range (N + 1), afH d m / (m : ℝ) := by
    intro N
    have h0 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h0, Finset.sum_insert (by simp)]
    simp
  have hseries_tendsto :
      Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc 1 N, afH d m / (m : ℝ))
        atTop (𝓝 (∑' m : ℕ, afH d m / (m : ℝ))) := by
    simp_rw [hIcc_eq_range]
    exact h_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hrhs_zero :
      Tendsto
        (fun N : ℕ =>
          (∑' m : ℕ, |afH d m| / (m : ℝ)) -
            (∑ m ∈ Finset.range (N + 1), |afH d m| / (m : ℝ)))
        atTop (𝓝 0) := by
    simpa [sub_self] using
      (tendsto_const_nhds (x := ∑' m : ℕ, |afH d m| / (m : ℝ))).sub
        (habs_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have hdiff_zero :
      Tendsto
        (fun N : ℕ =>
          (∏ p ∈ primesUpTo N, localEulerFactor d p) -
            (∑ m ∈ Finset.Icc 1 N, afH d m / (m : ℝ)))
        atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hrhs_zero ⊢
    intro ε hε
    rcases hrhs_zero ε hε with ⟨N₀, hN₀⟩
    refine ⟨max 1 N₀, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_left 1 N₀) hN
    have hNN₀ : N₀ ≤ N := le_trans (le_max_right 1 N₀) hN
    have hbd := hN_bound N hN1
    have hlt := hN₀ N hNN₀
    rw [Real.dist_eq, sub_zero] at hlt ⊢
    have hrhs_nn : 0 ≤ (∑' m : ℕ, |afH d m| / (m : ℝ)) -
        (∑ m ∈ Finset.range (N + 1), |afH d m| / (m : ℝ)) :=
      sub_nonneg.mpr (habs_sum.sum_le_tsum _ fun _ _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
    rw [abs_of_nonneg hrhs_nn] at hlt
    exact lt_of_le_of_lt hbd hlt
  have hprod_tendsto' :
      Tendsto (fun N : ℕ => ∏ p ∈ primesUpTo N, localEulerFactor d p)
        atTop (𝓝 (∑' m : ℕ, afH d m / (m : ℝ))) := by
    have hsum2 := hdiff_zero.add hseries_tendsto
    rw [zero_add] at hsum2
    exact hsum2.congr fun N => sub_add_cancel _ _
  exact tendsto_nhds_unique hprod_tendsto' hprod_tendsto

end QuarticDelPezzoD4Manin

end
