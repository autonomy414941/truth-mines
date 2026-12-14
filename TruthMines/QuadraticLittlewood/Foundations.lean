/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.LittlewoodConjecture.Definitions
import TruthMines.ContinuedFractions.Lagrange
import Mathlib.NumberTheory.Real.Irrational

/-!
# Foundations for Optimal Quadratic-Rate Simultaneous Diophantine Approximation on `Bad`

Formalizes the standard model primitives for Question 2 and Section 4 of Boris Adamczewski and
Yann Bugeaud (*On the Littlewood conjecture in simultaneous Diophantine approximation*,
J. London Math. Soc. **73** (2006), 355–366):

1. `IsBadlyApproximable α`: `∃ c > 0, ∀ q ≥ 1, c ≤ q · ‖q α‖` (`α ∈ Bad`);
2. `QuadraticLittlewoodBounded α β`: `liminf_{q → ∞} q² · ‖q α‖ · ‖q β‖ < +∞`, together with the
   universal quadratic floor `q² · ‖q α‖ · ‖q β‖ ≥ c₁ c₂ > 0` on `Bad × Bad` and the implication
   `QuadraticLittlewoodBounded α β → LittlewoodPair α β`;
3. Exact Gauss-map continued-fraction characterization
   `IsBadlyApproximable α ↔ ∃ b d, Alphabet d b ∧ α - ⌊α⌋ = value d` with canonical uniqueness
   `d = gaussD (α - ⌊α⌋)`;
4. Matrix reversal transposition `(word d' 0 m = (word d 0 m)ᵀ)` yielding
   `[0; d_{m-1}, …, d₀] = q_{m-1} / q_m` and two-sided continuant splitting bounds.
-/

set_option autoImplicit false

namespace TruthMines.QuadraticLittlewood

open Filter Matrix TruthMines.LittlewoodConjecture TruthMines.ContinuedFractions

/-! ## Section 1: Badly Approximable Numbers and Optimal Quadratic-Rate Simultaneous Approximation -/

/-- A real number `α` is badly approximable (`α ∈ Bad`) if `inf_{q ≥ 1} q · ‖q α‖ > 0`. -/
def IsBadlyApproximable (α : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 1 ≤ q → c ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * α)

/-- Optimal quadratic-rate simultaneous approximation (`liminf_{q → ∞} q² · ‖q α‖ · ‖q β‖ < +∞`,
eq. (5.1) in Question 2 of Adamczewski–Bugeaud, J. London Math. Soc. 73 (2006), p. 365). -/
def QuadraticLittlewoodBounded (α β : ℝ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, ∃ q : ℕ, max N 1 ≤ q ∧
    (q : ℝ) ^ 2 * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) ≤ C

/-- Quadratic-rate simultaneous approximation on `Bad × Bad` cannot beat `O(1 / q²)`:
for every `α, β ∈ Bad`, there exists `c > 0` with `c ≤ q² · ‖q α‖ · ‖q β‖` for all `q ≥ 1`. -/
theorem IsBadlyApproximable.quadratic_floor {α β : ℝ}
    (hα : IsBadlyApproximable α) (hβ : IsBadlyApproximable β) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 1 ≤ q →
      c ≤ (q : ℝ) ^ 2 * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) := by
  rcases hα with ⟨c₁, hc₁, h₁⟩
  rcases hβ with ⟨c₂, hc₂, h₂⟩
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, fun q hq => ?_⟩
  have ha := h₁ q hq
  have hb := h₂ q hq
  have hprod : c₁ * c₂ ≤ ((q : ℝ) * nearestIntDist ((q : ℝ) * α)) *
      ((q : ℝ) * nearestIntDist ((q : ℝ) * β)) :=
    mul_le_mul ha hb hc₂.le (mul_nonneg (Nat.cast_nonneg q) (nearestIntDist_nonneg _))
  have hcomm : ((q : ℝ) * nearestIntDist ((q : ℝ) * α)) *
      ((q : ℝ) * nearestIntDist ((q : ℝ) * β)) =
    (q : ℝ) ^ 2 * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) := by ring
  linarith

/-- Optimal quadratic-rate simultaneous approximation implies Littlewood's conjecture for `(α, β)`. -/
theorem QuadraticLittlewoodBounded.littlewoodPair {α β : ℝ}
    (h : QuadraticLittlewoodBounded α β) : LittlewoodPair α β := by
  rcases h with ⟨C, hC⟩
  intro ε hε N
  let B : ℝ := max C 1
  have hBpos : 0 < B := lt_max_of_lt_right zero_lt_one
  rcases exists_nat_gt (B / ε) with ⟨M, hM⟩
  rcases hC (max N M) with ⟨q, hq, hbound⟩
  have hqN : max N 1 ≤ q := le_trans (max_le_max_right 1 (le_max_left N M)) hq
  have hqM : M ≤ q := le_trans (le_trans (le_max_right N M) (le_max_left _ 1)) hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    have : 1 ≤ q := le_trans (le_max_right _ 1) hq
    exact_mod_cast this
  have hqpos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans_le hq1
  have hBM : B < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
  have hBq : B < (q : ℝ) * ε := by
    have hMq : (M : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqM
    nlinarith
  refine ⟨q, (le_max_left N 1).trans hqN, (le_max_right N 1).trans hqN, ?_⟩
  have hCB : C ≤ B := le_max_left C 1
  have hmul : (q : ℝ) * ((q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β)) ≤ B := by
    have : (q : ℝ) * ((q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β)) =
        (q : ℝ) ^ 2 * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) := by ring
    linarith
  exact (mul_lt_mul_iff_right₀ hqpos).mp (hmul.trans_lt hBq)

/-- Every badly approximable real number is irrational. -/
theorem IsBadlyApproximable.irrational {α : ℝ} (hα : IsBadlyApproximable α) : Irrational α := by
  rcases hα with ⟨c, hc, hbound⟩
  rintro ⟨r, rfl⟩
  have hq : 1 ≤ r.den := Nat.one_le_iff_ne_zero.mpr r.den_ne_zero
  have hb := hbound r.den hq
  have hmul : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by
    rw [mul_comm]
    exact_mod_cast Rat.mul_den_eq_num r
  rw [hmul, nearestIntDist_intCast, mul_zero] at hb
  linarith

theorem IsBadlyApproximable.add_int {α : ℝ} (h : IsBadlyApproximable α) (k : ℤ) :
    IsBadlyApproximable (α + (k : ℝ)) := by
  rcases h with ⟨c, hc, hb⟩
  refine ⟨c, hc, fun q hq => ?_⟩
  have heq : nearestIntDist ((q : ℝ) * (α + (k : ℝ))) = nearestIntDist ((q : ℝ) * α) := by
    rw [mul_add, show (q : ℝ) * (k : ℝ) = (((q : ℤ) * k : ℤ) : ℝ) by push_cast; ring,
      nearestIntDist_add_int]
  rw [heq]
  exact hb q hq

theorem isBadlyApproximable_add_int_iff (α : ℝ) (k : ℤ) :
    IsBadlyApproximable (α + (k : ℝ)) ↔ IsBadlyApproximable α := by
  constructor
  · intro h
    have := h.add_int (-k)
    simpa [add_assoc] using this
  · exact fun h => h.add_int k

theorem isBadlyApproximable_sub_int_iff (α : ℝ) (k : ℤ) :
    IsBadlyApproximable (α - (k : ℝ)) ↔ IsBadlyApproximable α := by
  simpa [sub_eq_add_neg, Int.cast_neg] using isBadlyApproximable_add_int_iff α (-k)

/-! ## Section 2: Gauss-Map Continued Fractions and the `Bad ↔ Bounded Partial Quotients` Theorem -/

/-- Iterates of the Gauss map `x ↦ x⁻¹ - ⌊x⁻¹⌋` starting from `x₀`. -/
noncomputable def gaussX (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | i + 1 => (gaussX x₀ i)⁻¹ - (⌊(gaussX x₀ i)⁻¹⌋ : ℝ)

/-- Canonical partial-quotient sequence `d_i = ⌊(gaussX x₀ i)⁻¹⌋` of `x₀`. -/
noncomputable def gaussD (x₀ : ℝ) (i : ℕ) : ℤ :=
  ⌊(gaussX x₀ i)⁻¹⌋

theorem irr_sub_int {y : ℝ} (hy : Irrational y) (k : ℤ) : Irrational (y - (k : ℝ)) := by
  rintro ⟨r, hr⟩
  apply hy
  refine ⟨r + k, ?_⟩
  push_cast
  linarith

theorem fract_mem_Ioo_of_irrational {y : ℝ} (hy : Irrational y) :
    0 < y - (⌊y⌋ : ℝ) ∧ y - (⌊y⌋ : ℝ) < 1 := by
  have hle : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  have hlt : y < (⌊y⌋ : ℝ) + 1 := Int.lt_floor_add_one y
  have hne : (⌊y⌋ : ℝ) ≠ y := by
    intro heq
    exact hy ⟨⌊y⌋, by simpa using heq⟩
  exact ⟨sub_pos.mpr (lt_of_le_of_ne hle hne), by linarith⟩

theorem gaussX_irrational_and_mem_Ioo {x₀ : ℝ} (hx₀ : Irrational x₀)
    (h0 : 0 < x₀) (h1 : x₀ < 1) :
    ∀ i : ℕ, Irrational (gaussX x₀ i) ∧ 0 < gaussX x₀ i ∧ gaussX x₀ i < 1
  | 0 => ⟨hx₀, h0, h1⟩
  | i + 1 => by
    rcases gaussX_irrational_and_mem_Ioo hx₀ h0 h1 i with ⟨hirr, hpos, hlt⟩
    have hinv : Irrational (gaussX x₀ i)⁻¹ := hirr.inv
    have hirr' : Irrational (gaussX x₀ (i + 1)) := by
      simpa [gaussX] using irr_sub_int hinv ⌊(gaussX x₀ i)⁻¹⌋
    have hmem := fract_mem_Ioo_of_irrational hinv
    exact ⟨hirr', hmem.1, hmem.2⟩

theorem gaussD_one_le {x₀ : ℝ} (hx₀ : Irrational x₀) (h0 : 0 < x₀) (h1 : x₀ < 1) (i : ℕ) :
    (1 : ℤ) ≤ gaussD x₀ i := by
  rcases gaussX_irrational_and_mem_Ioo hx₀ h0 h1 i with ⟨_, hpos, hlt⟩
  have hgt : (1 : ℝ) < (gaussX x₀ i)⁻¹ := (one_lt_inv₀ hpos).mpr hlt
  exact Int.le_floor.mpr (by norm_num; exact hgt.le)

theorem expansion_gauss {x₀ : ℝ} (hx₀ : Irrational x₀) (h0 : 0 < x₀) (h1 : x₀ < 1) :
    Expansion (gaussD x₀) (gaussX x₀) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rcases gaussX_irrational_and_mem_Ioo hx₀ h0 h1 i with ⟨_, hp, hl⟩
    exact ⟨hp.le, hl.le⟩
  · rcases gaussX_irrational_and_mem_Ioo hx₀ h0 h1 i with ⟨_, hp, _⟩
    have hsum : (gaussD x₀ i : ℝ) + gaussX x₀ (i + 1) = (gaussX x₀ i)⁻¹ := by
      simp [gaussD, gaussX]
    rw [hsum, mul_inv_cancel₀ hp.ne']

theorem eq_gauss_of_expansion {d : ℕ → ℤ} {b : ℕ} {x : ℕ → ℝ}
    (hd : Alphabet d b) (hx : Expansion d x) :
    x = gaussX (x 0) ∧ d = gaussD (x 0) := by
  have hmain : ∀ i : ℕ, x i = gaussX (x 0) i ∧ d i = gaussD (x 0) i := by
    intro i
    induction i with
    | zero =>
      have hpos : 0 < x 0 := hx.positive 0
      have hstep := hx.step 0
      have hinv : (x 0)⁻¹ = (d 0 : ℝ) + x 1 := by
        rw [inv_eq_of_mul_eq_one_right hstep]
      have hr0 : 0 ≤ x 1 := (hx.range 1).1
      have hr1 : x 1 < 1 := hx.lt_one hd 1
      have hfl : ⌊(x 0)⁻¹⌋ = d 0 := by
        rw [hinv]
        exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      exact ⟨rfl, by simp [gaussD, gaussX, hfl]⟩
    | succ k ih =>
      rcases ih with ⟨hxk, hdk⟩
      have hpos : 0 < x k := hx.positive k
      have hinv : (x k)⁻¹ = (d k : ℝ) + x (k + 1) :=
        inv_eq_of_mul_eq_one_right (hx.step k)
      have hxk1 : x (k + 1) = gaussX (x 0) (k + 1) := by
        simp only [gaussX, ← hxk, gaussD] at *
        have hfl : ⌊(x k)⁻¹⌋ = d k := by
          rw [hinv]
          exact Int.floor_eq_iff.mpr ⟨by linarith [(hx.range (k + 1)).1],
            by linarith [hx.lt_one hd (k + 1)]⟩
        rw [hfl]
        linarith
      have hpos1 : 0 < x (k + 1) := hx.positive (k + 1)
      have hinv1 : (x (k + 1))⁻¹ = (d (k + 1) : ℝ) + x (k + 2) :=
        inv_eq_of_mul_eq_one_right (hx.step (k + 1))
      have hfl1 : ⌊(x (k + 1))⁻¹⌋ = d (k + 1) := by
        rw [hinv1]
        exact Int.floor_eq_iff.mpr ⟨by linarith [(hx.range (k + 2)).1],
          by linarith [hx.lt_one hd (k + 2)]⟩
      exact ⟨hxk1, by simp [gaussD, ← hxk1, hfl1]⟩
  exact ⟨funext fun i => (hmain i).1, funext fun i => (hmain i).2⟩

/-- Nonnegativity and positivity of continuant entries requiring only `∀ i, 1 ≤ d i`
(without an upper bound on `d`). -/
theorem word_nonneg_of_one_le {d : ℕ → ℤ} (hd : ∀ i, 1 ≤ d i) (i k : ℕ) :
    ∀ r s : Fin 2, 0 ≤ word d i k r s := by
  induction k with
  | zero =>
    intro r s
    fin_cases r <;> fin_cases s <;> simp
  | succ k ih =>
    intro r s
    fin_cases s
    · change 0 ≤ word d i (k + 1) r 0
      rw [word_left]
      exact add_nonneg (mul_nonneg (ih r 0) (zero_le_one.trans (hd _))) (ih r 1)
    · change 0 ≤ word d i (k + 1) r 1
      rw [word_right]
      exact ih r 0

theorem word_00_one_le_of_one_le {d : ℕ → ℤ} (hd : ∀ i, 1 ≤ d i) (i : ℕ) :
    ∀ k : ℕ, 1 ≤ word d i k 0 0
  | 0 => by simp
  | k + 1 => by
    rw [word_left]
    have h1 := word_00_one_le_of_one_le hd i k
    have h2 := hd (i + k)
    have h3 := word_nonneg_of_one_le hd i k 0 1
    nlinarith

/-- Exact one-step error identity `(x₀ · q_k - p_k) · (q_{k+1} + q_k · x_{k+1}) = (-1)^k`
valid for every `Expansion d x` without assuming bounded partial quotients. -/
theorem expansion_exact_error {d : ℕ → ℤ} {x : ℕ → ℝ} (hx : Expansion d x) (k : ℕ) :
    (x 0 * (word d 0 k 0 0 : ℝ) - (word d 0 k 1 0 : ℝ)) *
      ((word d 0 (k + 1) 0 0 : ℝ) + (word d 0 k 0 0 : ℝ) * x (k + 1)) = (-1 : ℝ) ^ k := by
  have he := hx.transfer 0 k
  rw [zero_add] at he
  have hstep := hx.step k
  have hdet : ((word d 0 k).det : ℝ) = (-1 : ℝ) ^ k := by
    rw [word_det]; push_cast; rfl
  rw [det_fin_two] at hdet
  push_cast at hdet
  have hl0 : (word d 0 (k + 1) 0 0 : ℝ) =
      (word d 0 k 0 0 : ℝ) * (d k : ℝ) + (word d 0 k 0 1 : ℝ) := by
    have h := word_left d 0 k 0
    rw [zero_add] at h
    exact_mod_cast h
  rw [hl0]
  apply mul_left_cancel₀ (hx.positive k).ne'
  linear_combination
    (x 0 * (word d 0 k 0 0 : ℝ) - (word d 0 k 1 0 : ℝ)) * (word d 0 k 0 0 : ℝ) * hstep +
    (word d 0 k 0 0 : ℝ) * he + x k * hdet

/-- Every bounded continued fraction `value d` (with `Alphabet d b`) yields a badly approximable
real number with explicit constant `1 / ((b + 1)(b + 2))`. -/
theorem isBadlyApproximable_of_alphabet {d : ℕ → ℤ} {b : ℕ} {α : ℝ}
    (hd : Alphabet d b) (hα : α - (⌊α⌋ : ℝ) = value d) :
    IsBadlyApproximable α := by
  rcases hd.exists_expansion with ⟨x, hx⟩
  have hx0 : x 0 = α - (⌊α⌋ : ℝ) := by
    rw [← hx.value_eq hd, hα]
  have hb1 : 1 ≤ b := by
    have := (hd 0).1.trans (hd 0).2
    omega
  refine ⟨1 / (((b : ℝ) + 1) * ((b : ℝ) + 2)), by positivity, fun q hq => ?_⟩
  have hdist_eq : nearestIntDist ((q : ℝ) * α) = nearestIntDist ((q : ℝ) * x 0) := by
    rw [hx0, mul_sub, show (q : ℝ) * (⌊α⌋ : ℝ) = (((q : ℤ) * ⌊α⌋ : ℤ) : ℝ) by push_cast; ring,
      nearestIntDist_sub_int]
  rw [hdist_eq]
  -- Find smallest m with q < word d 0 (m + 1) 0 0
  have hex : ∃ m : ℕ, (q : ℤ) < word d 0 (m + 1) 0 0 := by
    have ht := Expansion.q_tends hd 0
    rcases (Filter.tendsto_atTop.mp ht ((q : ℝ) + 1)).exists with ⟨K, hK⟩
    refine ⟨K, ?_⟩
    have hle : (ContinuedFractions.q d 0 K : ℝ) ≤ (word d 0 (K + 1) 0 0 : ℝ) := by
      have hm : word d 0 K 0 0 ≤ word d 0 (K + 1) 0 0 := hd.col_mono 0 K 0
      have hqeq : (ContinuedFractions.q d 0 K : ℝ) = (word d 0 K 0 0 : ℝ) := by
        simp [ContinuedFractions.q, product]
      rw [hqeq]
      exact_mod_cast hm
    have hlt : (q : ℝ) < (word d 0 (K + 1) 0 0 : ℝ) := by linarith
    exact_mod_cast hlt
  classical
  let m : ℕ := Nat.find hex
  have hm_gt : (q : ℤ) < word d 0 (m + 1) 0 0 := Nat.find_spec hex
  have hm_le : word d 0 m 0 0 ≤ (q : ℤ) := by
    cases hb_m : m with
    | zero =>
      simp only [word_zero, Matrix.one_apply_eq]
      exact_mod_cast hq
    | succ m' =>
      have hnot : ¬ (q : ℤ) < word d 0 (m' + 1) 0 0 :=
        Nat.find_min hex (by omega : m' < m)
      omega
  set p : ℤ := round ((q : ℝ) * x 0)
  set Q1 : ℤ := word d 0 (m + 1) 0 0
  set P1 : ℤ := word d 0 (m + 1) 1 0
  set Q0 : ℤ := word d 0 m 0 0
  set P0 : ℤ := word d 0 m 1 0
  set Q2 : ℤ := word d 0 (m + 2) 0 0
  have hQ0_pos : 0 < Q0 := word_00_one_le_of_one_le (fun i => (hd i).1) 0 m
  have hQ1_pos : 0 < Q1 := word_00_one_le_of_one_le (fun i => (hd i).1) 0 (m + 1)
  have hQ1_le : Q1 ≤ ((b : ℤ) + 1) * Q0 := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · have h0 : Q0 = 1 := by simp [Q0, hm0]
      have h1 : Q1 = d 0 := by simp [Q1, hm0, word, letter]
      have hd0 : d 0 ≤ (b : ℤ) := (hd 0).2
      rw [h1, h0]
      omega
    · have hl : Q1 = Q0 * d m + word d 0 m 0 1 := by
        simpa [Q1, Q0, zero_add] using word_left d 0 m 0
      have hr : word d 0 m 0 1 ≤ Q0 := hd.row_le 0 m 0 hmpos
      have hdm : d m ≤ (b : ℤ) := (hd m).2
      have hQ0_nn : 0 ≤ Q0 := hQ0_pos.le
      nlinarith
  -- Show q * P1 - p * Q1 ≠ 0
  have hdet1 : Q1 * word d 0 (m + 1) 1 1 - word d 0 (m + 1) 0 1 * P1 = (-1 : ℤ) ^ (m + 1) := by
    have hd1 := word_det d 0 (m + 1)
    rw [det_fin_two] at hd1
    exact hd1
  have hnz : (q : ℤ) * P1 - p * Q1 ≠ 0 := by
    intro hzero
    have heq : (q : ℤ) * P1 = p * Q1 := sub_eq_zero.mp hzero
    have hmul : (q : ℤ) * (-1 : ℤ) ^ (m + 1) =
        Q1 * ((q : ℤ) * word d 0 (m + 1) 1 1 - p * word d 0 (m + 1) 0 1) := by
      calc
        (q : ℤ) * (-1 : ℤ) ^ (m + 1)
            = (q : ℤ) * (Q1 * word d 0 (m + 1) 1 1 - word d 0 (m + 1) 0 1 * P1) := by rw [hdet1]
        _ = Q1 * ((q : ℤ) * word d 0 (m + 1) 1 1) - word d 0 (m + 1) 0 1 * ((q : ℤ) * P1) := by ring
        _ = Q1 * ((q : ℤ) * word d 0 (m + 1) 1 1 - p * word d 0 (m + 1) 0 1) := by
              rw [heq]; ring
    have hdvd : Q1 ∣ (q : ℤ) * (-1 : ℤ) ^ (m + 1) := ⟨_, hmul⟩
    have habs : Q1.natAbs ∣ ((q : ℤ) * (-1 : ℤ) ^ (m + 1)).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
    have hrhs : ((q : ℤ) * (-1 : ℤ) ^ (m + 1)).natAbs = q := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      simp
    rw [hrhs] at habs
    have hle_nat : Q1.natAbs ≤ q := Nat.le_of_dvd (by omega) habs
    have hle_int : Q1 ≤ (q : ℤ) := by omega
    omega
  have hone : (1 : ℝ) ≤ |((q : ℝ) * (P1 : ℝ) - (p : ℝ) * (Q1 : ℝ))| := by
    have h1z : (1 : ℤ) ≤ |(q : ℤ) * P1 - p * Q1| := Int.one_le_abs hnz
    have hcast : (((q : ℤ) * P1 - p * Q1 : ℤ) : ℝ) = (q : ℝ) * (P1 : ℝ) - (p : ℝ) * (Q1 : ℝ) := by
      push_cast; ring
    rw [← hcast, ← Int.cast_abs]
    exact_mod_cast h1z
  -- Bound |x 0 * Q1 - P1| ≤ 1 / (Q1 + Q0)
  have herr1 : |x 0 * (Q1 : ℝ) - (P1 : ℝ)| ≤ 1 / ((Q1 : ℝ) + (Q0 : ℝ)) := by
    have hexact := expansion_exact_error hx (m + 1)
    have hQ2 : Q2 = Q1 * d (m + 1) + Q0 := by
      have hl := word_left d 0 (m + 1) 0
      rw [zero_add] at hl
      have hr := word_right d 0 m 0
      simp only [Q2, Q1, Q0]
      rw [hl, hr]
    let Den : ℝ := (Q2 : ℝ) + (Q1 : ℝ) * x (m + 2)
    have hDen_ge : (Q1 : ℝ) + (Q0 : ℝ) ≤ Den := by
      have hd_ge : (1 : ℝ) ≤ (d (m + 1) : ℝ) := by exact_mod_cast (hd (m + 1)).1
      have hx_ge : 0 ≤ x (m + 2) := (hx.range (m + 2)).1
      have hQ1r : (0 : ℝ) ≤ (Q1 : ℝ) := by exact_mod_cast hQ1_pos.le
      have hQ2r : (Q2 : ℝ) = (Q1 : ℝ) * (d (m + 1) : ℝ) + (Q0 : ℝ) := by exact_mod_cast hQ2
      dsimp only [Den]
      nlinarith
    have hQp : (0 : ℝ) < (Q1 : ℝ) + (Q0 : ℝ) := by
      have : 0 < Q1 + Q0 := by omega
      exact_mod_cast this
    have hDen_pos : 0 < Den := hQp.trans_le hDen_ge
    have habs_ex : |x 0 * (Q1 : ℝ) - (P1 : ℝ)| * Den = 1 := by
      have h1 : |(x 0 * (Q1 : ℝ) - (P1 : ℝ)) * Den| = |(-1 : ℝ) ^ (m + 1)| :=
        congrArg abs hexact
      rw [abs_mul, abs_of_pos hDen_pos, abs_pow, abs_neg, abs_one, one_pow] at h1
      exact h1
    rw [show |x 0 * (Q1 : ℝ) - (P1 : ℝ)| = 1 / Den from
      eq_one_div_of_mul_eq_one_left habs_ex]
    exact one_div_le_one_div_of_le hQp hDen_ge
  have htri : |((q : ℝ) * (P1 : ℝ) - (p : ℝ) * (Q1 : ℝ))| ≤
      (q : ℝ) * |x 0 * (Q1 : ℝ) - (P1 : ℝ)| + (Q1 : ℝ) * nearestIntDist ((q : ℝ) * x 0) := by
    have hid : (q : ℝ) * (P1 : ℝ) - (p : ℝ) * (Q1 : ℝ) =
        -(q : ℝ) * (x 0 * (Q1 : ℝ) - (P1 : ℝ)) + (Q1 : ℝ) * ((q : ℝ) * x 0 - (p : ℝ)) := by ring
    have hnd : nearestIntDist ((q : ℝ) * x 0) = |(q : ℝ) * x 0 - (p : ℝ)| := rfl
    rw [hid, hnd]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg q),
      abs_mul, abs_of_pos (by exact_mod_cast hQ1_pos : (0 : ℝ) < (Q1 : ℝ))]
  have hQp_pos : (0 : ℝ) < (Q1 : ℝ) + (Q0 : ℝ) := by
    have : 0 < Q1 + Q0 := by omega
    exact_mod_cast this
  have hq_lt_Q1 : (q : ℝ) < (Q1 : ℝ) := by exact_mod_cast hm_gt
  have hQ0_le_q : (Q0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hm_le
  have hQ1_le_r : (Q1 : ℝ) ≤ ((b : ℝ) + 1) * (Q0 : ℝ) := by exact_mod_cast hQ1_le
  have hstep1 : (Q0 : ℝ) / ((Q1 : ℝ) + (Q0 : ℝ)) ≤ (Q1 : ℝ) * nearestIntDist ((q : ℝ) * x 0) := by
    have hq_err : (q : ℝ) * |x 0 * (Q1 : ℝ) - (P1 : ℝ)| ≤ (Q1 : ℝ) / ((Q1 : ℝ) + (Q0 : ℝ)) := by
      calc
        (q : ℝ) * |x 0 * (Q1 : ℝ) - (P1 : ℝ)|
            ≤ (q : ℝ) * (1 / ((Q1 : ℝ) + (Q0 : ℝ))) :=
              mul_le_mul_of_nonneg_left herr1 (Nat.cast_nonneg q)
        _ ≤ (Q1 : ℝ) * (1 / ((Q1 : ℝ) + (Q0 : ℝ))) :=
              mul_le_mul_of_nonneg_right hq_lt_Q1.le (by positivity)
        _ = (Q1 : ℝ) / ((Q1 : ℝ) + (Q0 : ℝ)) := mul_one_div _ _
    have h1 : 1 - (Q1 : ℝ) / ((Q1 : ℝ) + (Q0 : ℝ)) = (Q0 : ℝ) / ((Q1 : ℝ) + (Q0 : ℝ)) := by
      field_simp [hQp_pos.ne']
      ring
    linarith
  have hstep2 : 1 / ((b : ℝ) + 2) ≤ (Q0 : ℝ) / ((Q1 : ℝ) + (Q0 : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) hQp_pos]
    have hQ0p : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0_pos
    nlinarith
  have hQ1_le_bq : (Q1 : ℝ) ≤ ((b : ℝ) + 1) * (q : ℝ) := by
    calc
      (Q1 : ℝ) ≤ ((b : ℝ) + 1) * (Q0 : ℝ) := hQ1_le_r
      _ ≤ ((b : ℝ) + 1) * (q : ℝ) := mul_le_mul_of_nonneg_left hQ0_le_q (by positivity)
  have hstep3 : 1 / ((b : ℝ) + 2) ≤ ((b : ℝ) + 1) * ((q : ℝ) * nearestIntDist ((q : ℝ) * x 0)) := by
    calc
      1 / ((b : ℝ) + 2) ≤ (Q1 : ℝ) * nearestIntDist ((q : ℝ) * x 0) := hstep2.trans hstep1
      _ ≤ (((b : ℝ) + 1) * (q : ℝ)) * nearestIntDist ((q : ℝ) * x 0) :=
            mul_le_mul_of_nonneg_right hQ1_le_bq (nearestIntDist_nonneg _)
      _ = ((b : ℝ) + 1) * ((q : ℝ) * nearestIntDist ((q : ℝ) * x 0)) := by ring
  rw [div_le_iff₀ (by positivity)]
  have hb2 : (0 : ℝ) < (b : ℝ) + 2 := by positivity
  have hmul2 := (div_le_iff₀ hb2).mp hstep3
  linarith

/-- Every badly approximable real number has bounded Gauss-map partial quotients. -/
theorem alphabet_gaussD_of_isBadlyApproximable {α : ℝ} (hα : IsBadlyApproximable α) :
    ∃ b : ℕ, Alphabet (gaussD (α - (⌊α⌋ : ℝ))) b ∧
      α - (⌊α⌋ : ℝ) = value (gaussD (α - (⌊α⌋ : ℝ))) := by
  have hirr : Irrational α := hα.irrational
  set x₀ : ℝ := α - (⌊α⌋ : ℝ)
  have hmem := fract_mem_Ioo_of_irrational hirr
  have hx₀_irr : Irrational x₀ := irr_sub_int hirr ⌊α⌋
  have hx : Expansion (gaussD x₀) (gaussX x₀) := expansion_gauss hx₀_irr hmem.1 hmem.2
  have hd1 : ∀ i, 1 ≤ gaussD x₀ i := gaussD_one_le hx₀_irr hmem.1 hmem.2
  rcases hα with ⟨c, hc, hbound⟩
  let b : ℕ := ⌈1 / c⌉₊ + 1
  have hdb : Alphabet (gaussD x₀) b := by
    intro k
    refine ⟨hd1 k, ?_⟩
    set Qk : ℤ := word (gaussD x₀) 0 k 0 0
    set Pk : ℤ := word (gaussD x₀) 0 k 1 0
    set Qk1 : ℤ := word (gaussD x₀) 0 (k + 1) 0 0
    have hQk1_pos : 1 ≤ Qk := word_00_one_le_of_one_le hd1 0 k
    let qn : ℕ := Qk.toNat
    have hqn_eq : (qn : ℤ) = Qk := Int.toNat_of_nonneg (by omega)
    have hqn1 : 1 ≤ qn := by omega
    have hbc := hbound qn hqn1
    have hdist_eq : nearestIntDist ((qn : ℝ) * α) = nearestIntDist ((qn : ℝ) * x₀) := by
      have : α = x₀ + (⌊α⌋ : ℝ) := by simp [x₀]
      rw [this, mul_add,
        show (qn : ℝ) * (⌊α⌋ : ℝ) = (((qn : ℤ) * ⌊α⌋ : ℤ) : ℝ) by push_cast; ring,
        nearestIntDist_add_int]
    rw [hdist_eq] at hbc
    have hle_abs : nearestIntDist ((qn : ℝ) * x₀) ≤ |x₀ * (Qk : ℝ) - (Pk : ℝ)| := by
      have hcast : (qn : ℝ) = (Qk : ℝ) := by exact_mod_cast hqn_eq
      calc
        nearestIntDist ((qn : ℝ) * x₀) ≤ |(qn : ℝ) * x₀ - (Pk : ℝ)| :=
          nearestIntDist_le_abs_sub_int ((qn : ℝ) * x₀) Pk
        _ = |x₀ * (Qk : ℝ) - (Pk : ℝ)| := by rw [hcast, mul_comm]
    have hexact := expansion_exact_error hx k
    let Den : ℝ := (Qk1 : ℝ) + (Qk : ℝ) * gaussX x₀ (k + 1)
    have hQk1_ge : (Qk : ℝ) * (gaussD x₀ k : ℝ) ≤ Den := by
      have hl : Qk1 = Qk * gaussD x₀ k + word (gaussD x₀) 0 k 0 1 := by
        simpa [Qk1, Qk, zero_add] using word_left (gaussD x₀) 0 k 0
      have hr_nn : (0 : ℝ) ≤ (word (gaussD x₀) 0 k 0 1 : ℝ) := by
        exact_mod_cast word_nonneg_of_one_le hd1 0 k 0 1
      have hx_nn : 0 ≤ gaussX x₀ (k + 1) := (hx.range (k + 1)).1
      have hQkr : (0 : ℝ) ≤ (Qk : ℝ) := by exact_mod_cast (by omega : 0 ≤ Qk)
      have hlr : (Qk1 : ℝ) = (Qk : ℝ) * (gaussD x₀ k : ℝ) + (word (gaussD x₀) 0 k 0 1 : ℝ) := by
        exact_mod_cast hl
      dsimp only [Den]
      nlinarith
    have hdk_pos : (1 : ℝ) ≤ (gaussD x₀ k : ℝ) := by exact_mod_cast hd1 k
    have hQk_pos : (0 : ℝ) < (Qk : ℝ) := by exact_mod_cast (by omega : 0 < Qk)
    have hDen_pos : 0 < Den := by nlinarith
    have habs_ex : |x₀ * (Qk : ℝ) - (Pk : ℝ)| * Den = 1 := by
      have h1 : |(x₀ * (Qk : ℝ) - (Pk : ℝ)) * Den| = |(-1 : ℝ) ^ k| := congrArg abs hexact
      rw [abs_mul, abs_of_pos hDen_pos, abs_pow, abs_neg, abs_one, one_pow] at h1
      exact h1
    have hprod_le : (Qk : ℝ) * |x₀ * (Qk : ℝ) - (Pk : ℝ)| * (gaussD x₀ k : ℝ) ≤ 1 := by
      calc
        (Qk : ℝ) * |x₀ * (Qk : ℝ) - (Pk : ℝ)| * (gaussD x₀ k : ℝ)
            = |x₀ * (Qk : ℝ) - (Pk : ℝ)| * ((Qk : ℝ) * (gaussD x₀ k : ℝ)) := by ring
        _ ≤ |x₀ * (Qk : ℝ) - (Pk : ℝ)| * Den :=
              mul_le_mul_of_nonneg_left hQk1_ge (abs_nonneg _)
        _ = 1 := habs_ex
    have hc_dk : c * (gaussD x₀ k : ℝ) ≤ 1 := by
      have hcast : (qn : ℝ) = (Qk : ℝ) := by exact_mod_cast hqn_eq
      have h1 : c ≤ (Qk : ℝ) * |x₀ * (Qk : ℝ) - (Pk : ℝ)| := by
        calc
          c ≤ (qn : ℝ) * nearestIntDist ((qn : ℝ) * x₀) := hbc
          _ ≤ (qn : ℝ) * |x₀ * (Qk : ℝ) - (Pk : ℝ)| :=
                mul_le_mul_of_nonneg_left hle_abs (Nat.cast_nonneg qn)
          _ = (Qk : ℝ) * |x₀ * (Qk : ℝ) - (Pk : ℝ)| := by rw [hcast]
      calc
        c * (gaussD x₀ k : ℝ)
            ≤ ((Qk : ℝ) * |x₀ * (Qk : ℝ) - (Pk : ℝ)|) * (gaussD x₀ k : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (by linarith)
        _ ≤ 1 := hprod_le
    have hdk_le : (gaussD x₀ k : ℝ) ≤ (b : ℝ) := by
      have h1 : (gaussD x₀ k : ℝ) ≤ 1 / c := (le_div_iff₀' hc).mpr hc_dk
      have h2 : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil (1 / c)
      have hb_cast : (b : ℝ) = (⌈1 / c⌉₊ : ℝ) + 1 := by simp [b]
      linarith
    exact_mod_cast hdk_le
  refine ⟨b, hdb, ?_⟩
  have hval := hx.value_eq hdb
  simp [gaussX] at hval
  exact hval.symm

/-- **Exact Continued-Fraction Characterization of `Bad`**:
A real number `α` is badly approximable if and only if its fractional part `α - ⌊α⌋` is the value
of a simple continued fraction with bounded positive integer partial quotients. -/
theorem isBadlyApproximable_iff_bounded_expansion (α : ℝ) :
    IsBadlyApproximable α ↔
      ∃ b : ℕ, ∃ d : ℕ → ℤ, Alphabet d b ∧ α - (⌊α⌋ : ℝ) = value d := by
  constructor
  · intro hα
    rcases alphabet_gaussD_of_isBadlyApproximable hα with ⟨b, hdb, hval⟩
    exact ⟨b, gaussD (α - (⌊α⌋ : ℝ)), hdb, hval⟩
  · rintro ⟨b, d, hd, hval⟩
    exact isBadlyApproximable_of_alphabet hd hval

/-! ## Section 3: Reversed Continuant Matrices and Two-Sided Splitting Bounds -/

@[simp]
theorem letter_transpose (a : ℤ) : (letter a).transpose = letter a := by
  ext r s
  fin_cases r <;> fin_cases s <;> rfl

theorem word_congr {d₁ d₂ : ℕ → ℤ} {i₁ i₂ k : ℕ}
    (h : ∀ t < k, d₁ (i₁ + t) = d₂ (i₂ + t)) :
    word d₁ i₁ k = word d₂ i₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [word, ih (fun t ht => h t (Nat.lt_succ_of_lt ht)), h k (Nat.lt_succ_self k)]

/-- If `d'` reverses the length-`m` prefix of `d` (`∀ i < m, d' i = d (m - 1 - i)`), then
`word d' 0 m = (word d 0 m)ᵀ`. In particular `q_m(d') = q_m(d)` and `p_m(d') = q_{m-1}(d)`,
so `[0; d_{m-1}, …, d₀] = q_{m-1}(d) / q_m(d)`. -/
theorem word_rev_eq_transpose {d d' : ℕ → ℤ} {m : ℕ}
    (hrev : ∀ i < m, d' i = d (m - 1 - i)) :
    word d' 0 m = (word d 0 m).transpose := by
  induction m generalizing d' with
  | zero =>
    ext r s
    fin_cases r <;> fin_cases s <;> simp
  | succ m ih =>
    have hsplit : word d' 0 (1 + m) = word d' 0 1 * word d' 1 m := by
      simpa [zero_add] using word_add d' 0 1 m
    have hshift : word d' 1 m = word (fun i => d' (1 + i)) 0 m :=
      word_congr (fun t _ => by simp)
    have hih : word (fun i => d' (1 + i)) 0 m = (word d 0 m).transpose := by
      apply ih
      intro i hi
      rw [hrev (1 + i) (by omega)]
      congr 1
      omega
    have h1 : word d' 0 1 = letter (d m) := by
      simp [word, hrev 0 (Nat.succ_pos m)]
    rw [show m + 1 = 1 + m by omega, hsplit, h1, hshift, hih]
    rw [show 1 + m = m + 1 by omega, word, Matrix.transpose_mul, letter_transpose]
    simp

/-- Reversed-prefix rational identity `[0; d_{m-1}, …, d₀] = q_{m-1} / q_m`. -/
theorem center_rev_eq_ratio {d d' : ℕ → ℤ} {m : ℕ}
    (hrev : ∀ i < m, d' i = d (m - 1 - i)) :
    (center d' 0 m : ℝ) = (word d 0 m 0 1 : ℝ) / (word d 0 m 0 0 : ℝ) := by
  have htr := word_rev_eq_transpose hrev
  have h00 : word d' 0 m 0 0 = word d 0 m 0 0 := by
    have := congrFun (congrFun htr 0) 0
    simpa using this
  have h10 : word d' 0 m 1 0 = word d 0 m 0 1 := by
    have := congrFun (congrFun htr 1) 0
    simpa using this
  simp [center, norm_entry, ContinuedFractions.q, product, h00, h10]

/-- Upper continuant submultiplicativity (`K_{k+l} ≤ 2 · K_k · K_l`, Adamczewski–Bugeaud Lemma 3). -/
theorem word_00_add_le_two_mul {d : ℕ → ℤ} {b : ℕ} (hd : Alphabet d b) (i k l : ℕ) :
    word d i (k + l) 0 0 ≤ 2 * word d i k 0 0 * word d (i + k) l 0 0 := by
  rw [word_add, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : word d i k 0 1 ≤ word d i k 0 0 := hd.entry_le i k 0 1
  have h2 : word d (i + k) l 1 0 ≤ word d (i + k) l 0 0 := hd.entry_le (i + k) l 1 0
  have hnn1 : 0 ≤ word d i k 0 1 := hd.nonneg i k 0 1
  have hnn2 : 0 ≤ word d (i + k) l 0 0 := hd.nonneg (i + k) l 0 0
  have hmul : word d i k 0 1 * word d (i + k) l 1 0 ≤
      word d i k 0 0 * word d (i + k) l 0 0 :=
    mul_le_mul h1 h2 (hd.nonneg (i + k) l 1 0) (hd.nonneg i k 0 0)
  linarith

/-- If two bounded continued fractions `d, d'` agree on their first `n` partial quotients, then
`|value d - value d'| ≤ 2 / q_n(d)²` (and `|value d - center d' 0 m| ≤ 2 / q_n(d)²` whenever
`n ≤ m`). -/
theorem abs_value_sub_center_le_of_prefix_eq {d d' : ℕ → ℤ} {b b' n m : ℕ}
    (hd : Alphabet d b) (hd' : Alphabet d' b') (hnm : n ≤ m)
    (heq : ∀ i < n, d i = d' i) :
    |value d - (center d' 0 m : ℝ)| ≤ 2 / ((word d 0 n 0 0 : ℝ) ^ 2) := by
  rcases hd.exists_expansion with ⟨x, hx⟩
  have hv : value d = x 0 := hx.value_eq hd
  have hw_eq : word d 0 n = word d' 0 n :=
    word_congr (fun t ht => by simpa using heq t ht)
  have hc_eq : center d 0 n = center d' 0 n := by
    unfold center normalized ContinuedFractions.q product
    rw [hw_eq]
  have hq_eq : (q d 0 n : ℝ) = (word d 0 n 0 0 : ℝ) := by
    simp [ContinuedFractions.q, product]
  have hclose1 : |x 0 - (center d 0 n : ℝ)| ≤ ((word d 0 n 0 0 : ℝ)⁻¹) ^ 2 := by
    simpa [hq_eq] using hx.close hd 0 n
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have hsplit_p : word d' 0 (n + k) = word d' 0 n * word d' n k := by
    simpa [zero_add] using word_add d' 0 n k
  have hQnk_pos : (0 : ℝ) < (word d' 0 (n + k) 0 0 : ℝ) := by
    have := word_00_one_le_of_one_le (fun i => (hd' i).1) 0 (n + k)
    exact_mod_cast (by omega : 0 < word d' 0 (n + k) 0 0)
  have hQn_pos : (0 : ℝ) < (word d 0 n 0 0 : ℝ) := by
    have := word_00_one_le_of_one_le (fun i => (hd i).1) 0 n
    exact_mod_cast (by omega : 0 < word d 0 n 0 0)
  -- Compare center d' 0 n and center d' 0 (n + k) directly by determinant!
  have hcdiff : |(center d' 0 n : ℝ) - (center d' 0 (n + k) : ℝ)| ≤
      1 / ((word d 0 n 0 0 : ℝ) ^ 2) := by
    by_cases hk0 : k = 0
    · subst hk0; simp; positivity
    · have hUk0_pos : 1 ≤ word d' n k 0 0 :=
        word_00_one_le_of_one_le (fun i => (hd' i).1) n k
      have hQnk_eq : word d' 0 (n + k) 0 0 =
          word d' 0 n 0 0 * word d' n k 0 0 + word d' 0 n 0 1 * word d' n k 1 0 := by
        rw [hsplit_p, Matrix.mul_apply, Fin.sum_univ_two]
      have hPnk_eq : word d' 0 (n + k) 1 0 =
          word d' 0 n 1 0 * word d' n k 0 0 + word d' 0 n 1 1 * word d' n k 1 0 := by
        rw [hsplit_p, Matrix.mul_apply, Fin.sum_univ_two]
      have hnum : |((word d' 0 n 1 0 : ℝ) * (word d' 0 (n + k) 0 0 : ℝ) -
          (word d' 0 n 0 0 : ℝ) * (word d' 0 (n + k) 1 0 : ℝ))| = (word d' n k 1 0 : ℝ) := by
        have hdet : ((word d' 0 n).det : ℝ) = (-1 : ℝ) ^ n := by
          rw [word_det]; push_cast; rfl
        rw [det_fin_two] at hdet
        push_cast at hdet
        have halg : (word d' 0 n 1 0 : ℝ) * (word d' 0 (n + k) 0 0 : ℝ) -
            (word d' 0 n 0 0 : ℝ) * (word d' 0 (n + k) 1 0 : ℝ) =
            -(((word d' 0 n 0 0 : ℝ) * (word d' 0 n 1 1 : ℝ) -
              (word d' 0 n 0 1 : ℝ) * (word d' 0 n 1 0 : ℝ))) * (word d' n k 1 0 : ℝ) := by
          have h1 : (word d' 0 (n + k) 0 0 : ℝ) =
              (word d' 0 n 0 0 : ℝ) * (word d' n k 0 0 : ℝ) +
              (word d' 0 n 0 1 : ℝ) * (word d' n k 1 0 : ℝ) := by exact_mod_cast hQnk_eq
          have h2 : (word d' 0 (n + k) 1 0 : ℝ) =
              (word d' 0 n 1 0 : ℝ) * (word d' n k 0 0 : ℝ) +
              (word d' 0 n 1 1 : ℝ) * (word d' n k 1 0 : ℝ) := by exact_mod_cast hPnk_eq
          rw [h1, h2]; ring
        rw [halg, hdet, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact abs_of_nonneg (by exact_mod_cast hd'.nonneg n k 1 0)
      have hc1 : (center d' 0 n : ℝ) = (word d' 0 n 1 0 : ℝ) / (word d' 0 n 0 0 : ℝ) := by
        simp [center, norm_entry, ContinuedFractions.q, product]
      have hc2 : (center d' 0 (n + k) : ℝ) =
          (word d' 0 (n + k) 1 0 : ℝ) / (word d' 0 (n + k) 0 0 : ℝ) := by
        simp [center, norm_entry, ContinuedFractions.q, product]
      have hQn'_eq : (word d' 0 n 0 0 : ℝ) = (word d 0 n 0 0 : ℝ) := by
        rw [← hw_eq]
      rw [hc1, hc2, div_sub_div _ _ (by rw [hQn'_eq]; exact hQn_pos.ne') hQnk_pos.ne',
        abs_div, hnum, abs_of_pos (mul_pos (by rw [hQn'_eq]; exact hQn_pos) hQnk_pos), hQn'_eq]
      rw [div_le_div_iff₀ (mul_pos hQn_pos hQnk_pos) (sq_pos_of_pos hQn_pos)]
      have hle_u : (word d' n k 1 0 : ℝ) ≤ (word d' n k 0 0 : ℝ) := by
        exact_mod_cast hd'.col_le n k
      have hQnk_ge : (word d 0 n 0 0 : ℝ) * (word d' n k 0 0 : ℝ) ≤ (word d' 0 (n + k) 0 0 : ℝ) := by
        rw [← hQn'_eq]
        have : word d' 0 n 0 0 * word d' n k 0 0 ≤ word d' 0 (n + k) 0 0 := by
          simpa [zero_add] using hd'.mul_le 0 n k
        exact_mod_cast this
      nlinarith
  rw [hv]
  have htri : |x 0 - (center d' 0 (n + k) : ℝ)| ≤
      |x 0 - (center d 0 n : ℝ)| + |(center d' 0 n : ℝ) - (center d' 0 (n + k) : ℝ)| := by
    have hce : (center d 0 n : ℝ) = (center d' 0 n : ℝ) := by rw [hc_eq]
    rw [← hce]
    exact abs_sub_le (x 0) (center d 0 n : ℝ) (center d' 0 (n + k) : ℝ)
  have h1sq : ((word d 0 n 0 0 : ℝ)⁻¹) ^ 2 = 1 / ((word d 0 n 0 0 : ℝ) ^ 2) := by
    rw [inv_pow, one_div]
  have htwo : 2 / ((word d 0 n 0 0 : ℝ) ^ 2) =
      1 / ((word d 0 n 0 0 : ℝ) ^ 2) + 1 / ((word d 0 n 0 0 : ℝ) ^ 2) := by ring
  linarith

/-- `β` lies in the invertible rational-homography (`PGL₂(ℚ)`) orbit of `α`:
`β = (A α + B) / (C α + D)` for some `A, B, C, D : ℚ` with `A * D - B * C ≠ 0` and
`C α + D ≠ 0`. -/
def IsRationalHomographyOf (α β : ℝ) : Prop :=
  ∃ A B C D : ℚ, A * D - B * C ≠ 0 ∧ (C : ℝ) * α + (D : ℝ) ≠ 0 ∧
    β = ((A : ℝ) * α + (B : ℝ)) / ((C : ℝ) * α + (D : ℝ))

end TruthMines.QuadraticLittlewood
