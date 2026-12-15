/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.GoldbachConjecture.CesaroContourShiftBounds
public import TruthMines.GoldbachConjecture.PageTheoremAndUniformLogDeriv

/-!
# Unconditional Computable Polylogarithmic Bounds for `cesaroFullPsi`, `oddPrimeCountAP · 1 0`, `cesaroTwistedFullPsi`, and `nonExceptionalOddAPDiscrepancy`

This twenty-third module of the `GoldbachConjecture` flagship campaign combines the shifted-rectangle
Perron–Cesàro bounds of `CesaroContourShiftBounds.lean` (Module 22) with the full-height zero-free
strips and logarithmic-derivative bounds of `RiemannZetaFullHeightLogDeriv.lean` (Module 20) and
`PageTheoremAndUniformLogDeriv.lean` (Module 21), establishing unconditional computable
polylogarithmic bounds at every exponent `A, B : ℕ` for both the principal ($q = 1$) Chebyshev /
Cesàro prime-counting error and the non-exceptional odd-prime AP discrepancy
`nonExceptionalOddAPDiscrepancy`.
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset Filter MeasureTheory Metric
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical BigOperators Topology ArithmeticFunction.vonMangoldt

/-! ## 3. Unconditional Computable Polylogarithmic Bounds for $q = 1$ and Non-Exceptional Characters -/

/-- Explicit computable constant governing the Perron–Cesàro contour shift at modulus exponent `B`
and log-saving exponent `A + 1`. -/
def cesaroShiftPolylogConst (B A : ℕ) : ℝ :=
  let K : ℝ := ((2 * B + A + 7 : ℕ) : ℝ)
  let C_B : ℝ := 6 * (Nat.factorial 12 : ℝ) * (10 ^ 27 : ℝ) * K ^ 12
  let M_den : ℝ := 96 * (10 ^ 44 : ℝ) * (Nat.factorial 22 : ℝ) * K ^ 22
  6 + 2 * C_B + C_B * ((2 * A + 4).factorial : ℝ) * (2 * M_den) ^ (A + 2)

lemma cesaroShiftPolylogConst_pos (B A : ℕ) : 0 < cesaroShiftPolylogConst B A := by
  unfold cesaroShiftPolylogConst
  positivity

/-- Core double-logarithm / Taylor-decay algebraic lemma: for `Y ≥ 3`, `Q_star ≥ 1` with
`(Q_star : ℝ) ≤ (1 + log Y) ^ B`, choosing `T = (1 + log Y) ^ (A + 2)` makes the three shifted-contour
error terms sum to at most `cesaroShiftPolylogConst B A * Y^2 / (1 + log Y) ^ (A + 1)`. -/
private lemma contourShift_polylog_decay_bound {Y Q_star : ℕ} (hY : 3 ≤ Y) (hQs1 : 1 ≤ Q_star)
    (B A : ℕ) (hQs_le : (Q_star : ℝ) ≤ (1 + Real.log (Y : ℝ)) ^ B) :
    let L_Y : ℝ := 1 + Real.log (Y : ℝ)
    let T : ℝ := L_Y ^ (A + 2)
    let V_T : ℕ := Q_star ^ 2 * (Nat.ceil T + 14)
    let ℒ_T : ℝ := 1 + Real.log (V_T : ℝ)
    let δ_T : ℝ := (1 / (4 * (10 ^ 22 : ℝ))) / ℒ_T ^ 11
    let B_T : ℝ := (10 ^ 27 : ℝ) * ℒ_T ^ 12
    2 ≤ T ∧ 0 < δ_T ∧ δ_T ≤ 1 / 4 ∧ 0 ≤ B_T ∧
      6 * (Y : ℝ) ^ 2 * L_Y / T +
        2 * (Y : ℝ) ^ 2 * B_T / T ^ 2 +
        (Y : ℝ) ^ 2 * B_T * Real.exp (-δ_T * Real.log (Y : ℝ)) ≤
        cesaroShiftPolylogConst B A * (Y : ℝ) ^ 2 / L_Y ^ (A + 1) := by
  intro L_Y T V_T ℒ_T δ_T B_T
  have hlogY_gt1 : 1 < Real.log (Y : ℝ) := by
    have he : Real.exp 1 < (Y : ℝ) := lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3))
      (by exact_mod_cast hY : (3 : ℝ) ≤ (Y : ℝ))
    have hl := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at hl
  have hlogY_pos : 0 < Real.log (Y : ℝ) := lt_trans zero_lt_one hlogY_gt1
  have hLY_gt2 : 2 < L_Y := by dsimp [L_Y]; linarith
  have hLY_ge1 : 1 ≤ L_Y := by linarith
  have hLY_pos : 0 < L_Y := by linarith
  have hLY_le_2log : L_Y ≤ 2 * Real.log (Y : ℝ) := by dsimp [L_Y]; linarith
  have hT_ge4 : 4 ≤ T := by
    dsimp [T]
    calc
      (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ L_Y ^ 2 := pow_le_pow_left₀ (by norm_num) hLY_gt2.le 2
      _ ≤ L_Y ^ (A + 2) := pow_le_pow_right₀ hLY_ge1 (by omega)
  have hT_ge2 : 2 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hVT1 : 1 ≤ V_T := Nat.mul_pos (by nlinarith : 0 < Q_star ^ 2) (by omega)
  have hℒT_ge1 : 1 ≤ ℒ_T := by
    dsimp [ℒ_T]; linarith [Real.log_nonneg (Nat.one_le_cast.mpr hVT1)]
  have hℒT_pos : 0 < ℒ_T := lt_of_lt_of_le zero_lt_one hℒT_ge1
  have hℒT11_ge1 : 1 ≤ ℒ_T ^ 11 := one_le_pow₀ hℒT_ge1
  have hδT_pos : 0 < δ_T := by dsimp [δ_T]; positivity
  have hδT_le : δ_T ≤ 1 / 4 := by
    dsimp [δ_T]
    exact (div_le_self (by norm_num) hℒT11_ge1).trans (by norm_num)
  have hBT_nn : 0 ≤ B_T := by dsimp [B_T]; positivity
  refine ⟨hT_ge2, hδT_pos, hδT_le, hBT_nn, ?_⟩
  -- Upper bound `ℒ_T ≤ K * z` where `z = 1 + log L_Y` and `K = 2 * B + A + 7`.
  set K : ℝ := ((2 * B + A + 7 : ℕ) : ℝ)
  set z : ℝ := 1 + Real.log L_Y
  have hz_ge1 : 1 ≤ z := by dsimp [z]; linarith [Real.log_nonneg hLY_ge1]
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz_ge1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hVT_le : (V_T : ℝ) ≤ L_Y ^ (2 * B + A + 6) := by
    dsimp [V_T]; push_cast
    have hQ2 : (Q_star : ℝ) ^ 2 ≤ L_Y ^ (2 * B) := by
      calc
        (Q_star : ℝ) ^ 2 ≤ (L_Y ^ B) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQs_le 2
        _ = L_Y ^ (2 * B) := by rw [← pow_mul, mul_comm]
    have hceilT : (Nat.ceil T : ℝ) + 14 ≤ L_Y ^ (A + 6) := by
      have hc1 : (Nat.ceil T : ℝ) < T + 1 := Nat.ceil_lt_add_one hT_pos.le
      have h16T : T + 15 ≤ 16 * T := by linarith
      have h16_le : (16 : ℝ) ≤ L_Y ^ 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ L_Y ^ 4 := pow_le_pow_left₀ (by norm_num) hLY_gt2.le 4
      calc
        (Nat.ceil T : ℝ) + 14 ≤ T + 15 := by linarith
        _ ≤ 16 * T := h16T
        _ ≤ L_Y ^ 4 * L_Y ^ (A + 2) := mul_le_mul_of_nonneg_right h16_le hT_pos.le
        _ = L_Y ^ (A + 6) := by rw [← pow_add]; congr 1; omega
    calc
      (Q_star : ℝ) ^ 2 * ((Nat.ceil T : ℝ) + 14)
          ≤ L_Y ^ (2 * B) * L_Y ^ (A + 6) :=
            mul_le_mul hQ2 hceilT (by positivity) (by positivity)
      _ = L_Y ^ (2 * B + A + 6) := (pow_add L_Y (2 * B) (A + 6)).symm
  have hℒT_le : ℒ_T ≤ K * z := by
    have hlogV := Real.log_le_log (Nat.cast_pos.mpr hVT1) hVT_le
    rw [Real.log_pow] at hlogV
    dsimp [ℒ_T, K, z]
    have hlogLY_nn : 0 ≤ Real.log L_Y := Real.log_nonneg hLY_ge1
    push_cast at hlogV ⊢
    nlinarith
  -- Bound `exp z ≤ 6 * log Y`, hence `z ^ 12` and `z ^ 22` via `Real.pow_div_factorial_le_exp`.
  have hexp_z : Real.exp z ≤ 6 * Real.log (Y : ℝ) := by
    dsimp [z]
    rw [Real.exp_add, Real.exp_log hLY_pos]
    have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    nlinarith
  have hz12 : z ^ 12 ≤ 6 * (Nat.factorial 12 : ℝ) * L_Y := by
    have htay := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos 12))).mp
      (Real.pow_div_factorial_le_exp z hz_pos.le 12)
    have hlog_le_LY : Real.log (Y : ℝ) ≤ L_Y := by dsimp [L_Y]; linarith
    have hfac_nn : (0 : ℝ) ≤ (Nat.factorial 12 : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hz22 : z ^ 22 ≤ 6 * (Nat.factorial 22 : ℝ) * Real.log (Y : ℝ) := by
    have htay := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos 22))).mp
      (Real.pow_div_factorial_le_exp z hz_pos.le 22)
    have hfac_nn : (0 : ℝ) ≤ (Nat.factorial 22 : ℝ) := Nat.cast_nonneg _
    nlinarith
  set C_B : ℝ := 6 * (Nat.factorial 12 : ℝ) * (10 ^ 27 : ℝ) * K ^ 12
  have hCB_pos : 0 < C_B := by dsimp [C_B]; positivity
  have hBT_le : B_T ≤ C_B * L_Y := by
    dsimp [B_T]
    have hp12 : ℒ_T ^ 12 ≤ K ^ 12 * z ^ 12 := by
      calc
        ℒ_T ^ 12 ≤ (K * z) ^ 12 := pow_le_pow_left₀ hℒT_pos.le hℒT_le 12
        _ = K ^ 12 * z ^ 12 := mul_pow K z 12
    calc
      (10 ^ 27 : ℝ) * ℒ_T ^ 12
          ≤ (10 ^ 27 : ℝ) * (K ^ 12 * (6 * (Nat.factorial 12 : ℝ) * L_Y)) :=
            mul_le_mul_of_nonneg_left
              (hp12.trans (mul_le_mul_of_nonneg_left hz12 (by positivity))) (by norm_num)
      _ = C_B * L_Y := by dsimp [C_B]; ring
  -- Lower-bound `(δ_T * log Y) ^ 2 ≥ L_Y / (2 * M_den)` and apply Taylor bound of degree `2 * A + 4`.
  set M_den : ℝ := 96 * (10 ^ 44 : ℝ) * (Nat.factorial 22 : ℝ) * K ^ 22
  have hMden_pos : 0 < M_den := by dsimp [M_den]; positivity
  have hδlog_sq_ge : L_Y / (2 * M_den) ≤ (δ_T * Real.log (Y : ℝ)) ^ 2 := by
    have hℒ22 : (ℒ_T ^ 11) ^ 2 ≤ K ^ 22 * (6 * (Nat.factorial 22 : ℝ) * Real.log (Y : ℝ)) := by
      have hp11 : ℒ_T ^ 11 ≤ K ^ 11 * z ^ 11 :=
        (pow_le_pow_left₀ hℒT_pos.le hℒT_le 11).trans_eq (mul_pow K z 11)
      have hp22 : (ℒ_T ^ 11) ^ 2 ≤ (K ^ 11 * z ^ 11) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hp11 2
      have hrew : (K ^ 11 * z ^ 11) ^ 2 = K ^ 22 * z ^ 22 := by ring
      rw [hrew] at hp22
      exact hp22.trans (mul_le_mul_of_nonneg_left hz22 (by positivity))
    have hsq_eq : (δ_T * Real.log (Y : ℝ)) ^ 2 =
        (Real.log (Y : ℝ)) ^ 2 / (16 * (10 ^ 44 : ℝ) * (ℒ_T ^ 11) ^ 2) := by
      dsimp [δ_T]; field_simp [(pow_pos hℒT_pos 11).ne']; ring
    rw [hsq_eq]
    have hden_le : 16 * (10 ^ 44 : ℝ) * (ℒ_T ^ 11) ^ 2 ≤ M_den * Real.log (Y : ℝ) := by
      calc
        16 * (10 ^ 44 : ℝ) * (ℒ_T ^ 11) ^ 2
            ≤ 16 * (10 ^ 44 : ℝ) * (K ^ 22 * (6 * (Nat.factorial 22 : ℝ) * Real.log (Y : ℝ))) :=
              mul_le_mul_of_nonneg_left hℒ22 (by norm_num)
        _ = M_den * Real.log (Y : ℝ) := by dsimp [M_den]; ring
    calc
      L_Y / (2 * M_den) ≤ (2 * Real.log (Y : ℝ)) / (2 * M_den) :=
        div_le_div_of_nonneg_right hLY_le_2log (by positivity)
      _ = (Real.log (Y : ℝ)) ^ 2 / (M_den * Real.log (Y : ℝ)) := by
        field_simp [hMden_pos.ne', hlogY_pos.ne']
      _ ≤ (Real.log (Y : ℝ)) ^ 2 / (16 * (10 ^ 44 : ℝ) * (ℒ_T ^ 11) ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
  have hexp_decay :
      Real.exp (-δ_T * Real.log (Y : ℝ)) ≤
        ((2 * A + 4).factorial : ℝ) * (2 * M_den) ^ (A + 2) / L_Y ^ (A + 2) := by
    have hpow_ge :
        (L_Y / (2 * M_den)) ^ (A + 2) ≤ (δ_T * Real.log (Y : ℝ)) ^ (2 * A + 4) := by
      calc
        (L_Y / (2 * M_den)) ^ (A + 2)
            ≤ ((δ_T * Real.log (Y : ℝ)) ^ 2) ^ (A + 2) :=
              pow_le_pow_left₀ (by positivity) hδlog_sq_ge (A + 2)
        _ = (δ_T * Real.log (Y : ℝ)) ^ (2 * A + 4) := by rw [← pow_mul]; congr 1
    have htay := Real.pow_div_factorial_le_exp (δ_T * Real.log (Y : ℝ)) (by positivity) (2 * A + 4)
    have hexp_ge :
        L_Y ^ (A + 2) / (((2 * A + 4).factorial : ℝ) * (2 * M_den) ^ (A + 2)) ≤
          Real.exp (δ_T * Real.log (Y : ℝ)) := by
      have h1 : (L_Y / (2 * M_den)) ^ (A + 2) / ((2 * A + 4).factorial : ℝ) ≤
          Real.exp (δ_T * Real.log (Y : ℝ)) :=
        (div_le_div_of_nonneg_right hpow_ge (Nat.cast_nonneg _)).trans htay
      rwa [div_pow, div_div, mul_comm ((2 * M_den) ^ (A + 2))] at h1
    rw [show -δ_T * Real.log (Y : ℝ) = -(δ_T * Real.log (Y : ℝ)) by ring, Real.exp_neg]
    have hinv := (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr hexp_ge
    rwa [inv_div] at hinv
  -- Combine all three terms against `Y^2 / L_Y ^ (A + 1)`.
  have hterm1 : 6 * (Y : ℝ) ^ 2 * L_Y / T = 6 * (Y : ℝ) ^ 2 / L_Y ^ (A + 1) := by
    dsimp [T]; rw [pow_succ L_Y (A + 1)]; field_simp [hLY_pos.ne']
  have hterm2 : 2 * (Y : ℝ) ^ 2 * B_T / T ^ 2 ≤ (2 * C_B) * (Y : ℝ) ^ 2 / L_Y ^ (A + 1) := by
    have h1 : 2 * (Y : ℝ) ^ 2 * B_T / T ^ 2 ≤ 2 * (Y : ℝ) ^ 2 * (C_B * L_Y) / T ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hBT_le (by positivity)) (sq_nonneg T)
    refine h1.trans ?_
    have hT2_ge : L_Y * L_Y ^ (A + 1) ≤ T ^ 2 := by
      dsimp [T]; rw [← pow_mul, ← pow_succ']
      exact pow_le_pow_right₀ hLY_ge1 (by omega)
    have h2 : 2 * (Y : ℝ) ^ 2 * (C_B * L_Y) / T ^ 2 ≤
        2 * (Y : ℝ) ^ 2 * (C_B * L_Y) / (L_Y * L_Y ^ (A + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hT2_ge
    refine h2.trans_eq ?_
    field_simp [hLY_pos.ne']
  have hterm3 :
      (Y : ℝ) ^ 2 * B_T * Real.exp (-δ_T * Real.log (Y : ℝ)) ≤
        (C_B * ((2 * A + 4).factorial : ℝ) * (2 * M_den) ^ (A + 2)) *
          (Y : ℝ) ^ 2 / L_Y ^ (A + 1) := by
    calc
      (Y : ℝ) ^ 2 * B_T * Real.exp (-δ_T * Real.log (Y : ℝ))
          ≤ (Y : ℝ) ^ 2 * (C_B * L_Y) *
              (((2 * A + 4).factorial : ℝ) * (2 * M_den) ^ (A + 2) / L_Y ^ (A + 2)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hBT_le (sq_nonneg _))
              hexp_decay (Real.exp_nonneg _) (by positivity)
      _ = (C_B * ((2 * A + 4).factorial : ℝ) * (2 * M_den) ^ (A + 2)) *
            (Y : ℝ) ^ 2 / L_Y ^ (A + 1) := by
            rw [pow_succ L_Y (A + 1)]
            field_simp [hLY_pos.ne']
  have hsum_eq :
      6 * (Y : ℝ) ^ 2 / L_Y ^ (A + 1) +
        (2 * C_B) * (Y : ℝ) ^ 2 / L_Y ^ (A + 1) +
        (C_B * ((2 * A + 4).factorial : ℝ) * (2 * M_den) ^ (A + 2)) *
          (Y : ℝ) ^ 2 / L_Y ^ (A + 1) =
        cesaroShiftPolylogConst B A * (Y : ℝ) ^ 2 / L_Y ^ (A + 1) := by
    unfold cesaroShiftPolylogConst
    dsimp only; ring
  linarith

/-- Explicit computable constant for the unconditional principal ($q = 1$) Cesàro Prime Number
Theorem at log-saving exponent `A + 1`. -/
def cesaroPrincipalPolylogConst (A : ℕ) : ℝ :=
  cesaroShiftPolylogConst 0 A + 2 * ((A + 1).factorial : ℝ) + 2 ^ (A + 1)

lemma cesaroPrincipalPolylogConst_pos (A : ℕ) : 0 < cesaroPrincipalPolylogConst A := by
  unfold cesaroPrincipalPolylogConst
  linarith [cesaroShiftPolylogConst_pos 0 A,
    show (0 : ℝ) < 2 ^ (A + 1) by positivity,
    show (0 : ℝ) ≤ 2 * ((A + 1).factorial : ℝ) by positivity]

/-- **Unconditional Principal ($q = 1$) Cesàro Prime Number Theorem at Every Polylogarithmic Scale**:
for **every** `A : ℕ` and **every** `Y : ℕ`,
`|cesaroFullPsi Y - ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / 2| ≤
  cesaroPrincipalPolylogConst A * (Y : ℝ) ^ 2 / (1 + Real.log (Y : ℝ)) ^ (A + 1)`. -/
theorem abs_cesaroFullPsi_sub_quad_le_polylog (A Y : ℕ) :
    |cesaroFullPsi Y - ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / 2| ≤
      cesaroPrincipalPolylogConst A * (Y : ℝ) ^ 2 / (1 + Real.log (Y : ℝ)) ^ (A + 1) := by
  by_cases hY1 : Y ≤ 1
  · interval_cases Y
    · simp [cesaroFullPsi]
    · simp only [cesaroFullPsi, tsub_self, Icc_eq_empty (by decide : ¬1 ≤ 0), sum_empty,
        Nat.cast_zero, zero_div, sub_zero, abs_zero, Nat.cast_one, Real.log_one,
        add_zero, one_pow, mul_one, div_one]
      exact (cesaroPrincipalPolylogConst_pos A).le
  by_cases hY2 : Y = 2
  · subst hY2
    have hces2 : cesaroFullPsi 2 = 0 := by
      simp [cesaroFullPsi]
    rw [hces2]
    norm_num
    have hlog2_lt1 : Real.log 2 < 1 := by
      have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_one_gt_d9]
      have hl := Real.log_lt_log (by norm_num) h2e
      rwa [Real.log_exp] at hl
    have hL2_pos : 0 < 1 + Real.log 2 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    have hpow_le : (1 + Real.log 2) ^ (A + 1) ≤ (2 : ℝ) ^ (A + 1) :=
      pow_le_pow_left₀ hL2_pos.le (by linarith) (A + 1)
    rw [le_div_iff₀ (pow_pos hL2_pos (A + 1))]
    unfold cesaroPrincipalPolylogConst
    have h1 := cesaroShiftPolylogConst_pos 0 A
    have h2 : (0 : ℝ) ≤ 2 * ((A + 1).factorial : ℝ) := by positivity
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (A + 1) by positivity]
  have hY3 : 3 ≤ Y := by omega
  set L_Y : ℝ := 1 + Real.log (Y : ℝ)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLY_pos : 0 < L_Y := by
    dsimp [L_Y]; linarith [Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ Y))]
  set T : ℝ := L_Y ^ (A + 2)
  set V_T : ℕ := 1 ^ 2 * (Nat.ceil T + 14)
  set ℒ_T : ℝ := 1 + Real.log (V_T : ℝ)
  set δ_T : ℝ := (1 / (4 * (10 ^ 22 : ℝ))) / ℒ_T ^ 11
  set B_T : ℝ := (10 ^ 27 : ℝ) * ℒ_T ^ 12
  obtain ⟨hT_ge2, hδT_pos, hδT_le, hBT_nn, hdecay⟩ :=
    contourShift_polylog_decay_bound (Q_star := 1) hY3 le_rfl 0 A (by simp)
  change 2 ≤ T at hT_ge2
  change 0 < δ_T at hδT_pos
  change δ_T ≤ 1 / 4 at hδT_le
  change 0 ≤ B_T at hBT_nn
  change 6 * (Y : ℝ) ^ 2 * L_Y / T + 2 * (Y : ℝ) ^ 2 * B_T / T ^ 2 +
    (Y : ℝ) ^ 2 * B_T * Real.exp (-δ_T * Real.log (Y : ℝ)) ≤
    cesaroShiftPolylogConst 0 A * (Y : ℝ) ^ 2 / L_Y ^ (A + 1) at hdecay
  have hVT1_one : 1 ≤ V_T := by dsimp [V_T]; omega
  have hℒT_ge1 : 1 ≤ ℒ_T := by
    dsimp [ℒ_T]; linarith [Real.log_nonneg (Nat.one_le_cast.mpr hVT1_one)]
  have hℒT_pos : 0 < ℒ_T := lt_of_lt_of_le zero_lt_one hℒT_ge1
  -- Verify zero-freeness and shifted-edge bounds of `riemannZeta` via Module 20.
  have hzeta_nz :
      ∀ z ∈ Rectangle.closedRect (1 - δ_T) (1 + 1 / Real.log (Y : ℝ)) (-T) T,
        z ≠ 1 → riemannZeta z ≠ 0 := by
    intro z hz hz1
    obtain ⟨hx, hy⟩ := Complex.mem_reProdIm.mp hz
    have hlogY_gt1 : 1 < Real.log (Y : ℝ) := by
      have hl := Real.log_lt_log (Real.exp_pos 1)
        (lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)) (by exact_mod_cast hY3 : (3 : ℝ) ≤ (Y : ℝ)))
      rwa [Real.log_exp] at hl
    have ha_lt_c : 1 - δ_T ≤ 1 + 1 / Real.log (Y : ℝ) := by
      linarith [div_pos zero_lt_one (lt_trans zero_lt_one hlogY_gt1)]
    rw [Set.uIcc_of_le ha_lt_c] at hx
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hy
    have him_le : |z.im| ≤ T := abs_le.mpr hy
    have hceil_le : Nat.ceil |z.im| + 12 ≤ V_T := by
      dsimp [V_T]; simp only [one_mul]
      have hc : Nat.ceil |z.im| ≤ Nat.ceil T := Nat.ceil_mono him_le
      omega
    set L_z : ℝ := 1 + Real.log ((Nat.ceil |z.im| + 12 : ℕ) : ℝ)
    have hLz_pos : 0 < L_z := by
      dsimp [L_z]; linarith [Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ Nat.ceil |z.im| + 12))]
    have hLz_le : L_z ≤ ℒ_T := by
      dsimp [L_z, ℒ_T]
      linarith [Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < Nat.ceil |z.im| + 12))
        (Nat.cast_le.mpr hceil_le)]
    have hstrip_z : 1 - (1 / (10 ^ 20 : ℝ)) / L_z ^ 9 ≤ z.re := by
      have h1 : δ_T ≤ (1 / (10 ^ 20 : ℝ)) / L_z ^ 9 := by
        dsimp [δ_T]
        rw [div_le_div_iff₀ (pow_pos hℒT_pos 11) (pow_pos hLz_pos 9)]
        have hp : L_z ^ 9 ≤ ℒ_T ^ 11 :=
          (pow_le_pow_left₀ hLz_pos.le hLz_le 9).trans
            (pow_le_pow_right₀ hℒT_ge1 (by decide))
        exact mul_le_mul (by norm_num) hp (by positivity) (by norm_num)
      linarith [hx.1]
    exact riemannZeta_ne_zero_of_polylog_strip hz1 hstrip_z
  have hzeta_edge :
      ∀ z : ℂ, 1 - δ_T ≤ z.re → |z.im| ≤ T → δ_T ≤ ‖z - 1‖ →
        ‖-deriv riemannZeta z / riemannZeta z‖ ≤ B_T := by
    intro z hz_re hz_im hz_dist1
    have hz1 : z ≠ 1 := by
      intro h; rw [h, sub_self, norm_zero] at hz_dist1; linarith
    have hceil_le : Nat.ceil |z.im| + 14 ≤ V_T := by
      dsimp [V_T]; simp only [one_mul]
      exact Nat.add_le_add_right (Nat.ceil_mono hz_im) 14
    set L_z : ℝ := 1 + Real.log ((Nat.ceil |z.im| + 14 : ℕ) : ℝ)
    have hLz_ge1 : 1 ≤ L_z := by
      dsimp [L_z]; linarith [Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ Nat.ceil |z.im| + 14))]
    have hLz_pos : 0 < L_z := lt_of_lt_of_le zero_lt_one hLz_ge1
    have hLz_le : L_z ≤ ℒ_T := by
      dsimp [L_z, ℒ_T]
      linarith [Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < Nat.ceil |z.im| + 14))
        (Nat.cast_le.mpr hceil_le)]
    have hstrip_z : 1 - (1 / (4 * (10 ^ 20 : ℝ))) / L_z ^ 9 ≤ z.re := by
      have h1 : δ_T ≤ (1 / (4 * (10 ^ 20 : ℝ))) / L_z ^ 9 := by
        dsimp [δ_T]
        rw [div_le_div_iff₀ (pow_pos hℒT_pos 11) (pow_pos hLz_pos 9)]
        have hp : L_z ^ 9 ≤ ℒ_T ^ 11 :=
          (pow_le_pow_left₀ hLz_pos.le hLz_le 9).trans
            (pow_le_pow_right₀ hℒT_ge1 (by decide))
        exact mul_le_mul (by norm_num) hp (by positivity) (by norm_num)
      linarith
    have hsub_pole := norm_neg_logDeriv_riemannZeta_sub_pole_le_polylog_of_strip hz1 hstrip_z
    have hpole : ‖(z - 1)⁻¹‖ ≤ 4 * (10 ^ 22 : ℝ) * ℒ_T ^ 11 := by
      rw [norm_inv]
      have h1 : (‖z - 1‖)⁻¹ ≤ δ_T⁻¹ := (inv_le_inv₀ (lt_of_lt_of_le hδT_pos hz_dist1) hδT_pos).mpr hz_dist1
      have h2 : δ_T⁻¹ = 4 * (10 ^ 22 : ℝ) * ℒ_T ^ 11 := by
        dsimp [δ_T]; field_simp [(pow_pos hℒT_pos 11).ne']
      exact h1.trans_eq h2
    have htri : ‖-deriv riemannZeta z / riemannZeta z‖ ≤
        ‖(-deriv riemannZeta z / riemannZeta z) - (z - 1)⁻¹‖ + ‖(z - 1)⁻¹‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le ((-deriv riemannZeta z / riemannZeta z) - (z - 1)⁻¹) (z - 1)⁻¹
    have hL10_le12 : L_z ^ 10 ≤ ℒ_T ^ 12 :=
      (pow_le_pow_left₀ hLz_pos.le hLz_le 10).trans (pow_le_pow_right₀ hℒT_ge1 (by decide))
    have hℒ11_le12 : ℒ_T ^ 11 ≤ ℒ_T ^ 12 := pow_le_pow_right₀ hℒT_ge1 (by decide)
    dsimp [B_T]
    change ‖(-deriv riemannZeta z / riemannZeta z) - (z - 1)⁻¹‖ ≤ (10 ^ 25 : ℝ) * L_z ^ 10 at hsub_pole
    nlinarith
  have hshift := abs_cesaroFullPsi_sub_half_sq_le_of_strip_logDeriv hY3 hT_ge2 hδT_pos hδT_le hBT_nn
    hzeta_nz
    (fun t ht => hzeta_edge _ (by rw [Rectangle.xy_re]) (by rw [Rectangle.xy_im]; exact abs_le.mpr ht) (by
      have h := Complex.abs_re_le_norm (Rectangle.xy (1 - δ_T) t - 1)
      have hr : |(Rectangle.xy (1 - δ_T) t - 1).re| = δ_T := by
        have : (Rectangle.xy (1 - δ_T) t - 1).re = -δ_T := by simp [Rectangle.xy]
        rw [this, abs_neg, abs_of_pos hδT_pos]
      rwa [hr] at h))
    (fun x hx => hzeta_edge _ (by rw [Rectangle.xy_re]; exact hx.1)
      (by rw [Rectangle.xy_im, abs_neg, abs_of_pos (by linarith : 0 < T)]) (by
      have h := Complex.abs_im_le_norm (Rectangle.xy x (-T) - 1)
      have hi : |(Rectangle.xy x (-T) - 1).im| = T := by
        have : (Rectangle.xy x (-T) - 1).im = -T := by simp [Rectangle.xy]
        rw [this, abs_neg, abs_of_pos (by linarith : 0 < T)]
      rw [hi] at h; linarith))
    (fun x hx => hzeta_edge _ (by rw [Rectangle.xy_re]; exact hx.1)
      (by rw [Rectangle.xy_im, abs_of_pos (by linarith : 0 < T)]) (by
      have h := Complex.abs_im_le_norm (Rectangle.xy x T - 1)
      have hi : |(Rectangle.xy x T - 1).im| = T := by
        have : (Rectangle.xy x T - 1).im = T := by simp [Rectangle.xy]
        rw [this, abs_of_pos (by linarith : 0 < T)]
      rw [hi] at h; linarith))
  have hmain_shift : |cesaroFullPsi Y - (Y : ℝ) ^ 2 / 2| ≤
      cesaroShiftPolylogConst 0 A * (Y : ℝ) ^ 2 / L_Y ^ (A + 1) :=
    hshift.trans hdecay
  -- Bound the linear difference `|Y^2 / 2 - (Y - 1) Y / 2| = Y / 2 ≤ 2 * (A + 1)! * Y^2 / L_Y^(A + 1)`.
  have hlin_diff : |(Y : ℝ) ^ 2 / 2 - ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / 2| = (Y : ℝ) / 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Y), Nat.cast_one]
    have h : (Y : ℝ) ^ 2 / 2 - ((Y : ℝ) - 1) * (Y : ℝ) / 2 = (Y : ℝ) / 2 := by ring
    rw [h, abs_of_pos (by positivity)]
  have hY_div_le : (Y : ℝ) / 2 ≤ (2 * ((A + 1).factorial : ℝ)) * (Y : ℝ) ^ 2 / L_Y ^ (A + 1) := by
    have hexp_LY : Real.exp L_Y ≤ 3 * (Y : ℝ) := by
      dsimp [L_Y]; rw [Real.exp_add, Real.exp_log hY_pos]
      exact mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num)) hY_pos.le
    have htay := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (A + 1)))).mp
      (Real.pow_div_factorial_le_exp L_Y hLY_pos.le (A + 1))
    have hLY_pow : L_Y ^ (A + 1) ≤ 3 * ((A + 1).factorial : ℝ) * (Y : ℝ) := by
      have : (0 : ℝ) ≤ ((A + 1).factorial : ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [le_div_iff₀ (pow_pos hLY_pos (A + 1))]
    have hmul := mul_le_mul_of_nonneg_left hLY_pow (by positivity : 0 ≤ (Y : ℝ) / 2)
    have hfac_nn : (0 : ℝ) ≤ ((A + 1).factorial : ℝ) := Nat.cast_nonneg _
    nlinarith
  have htri : |cesaroFullPsi Y - ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / 2| ≤
      |cesaroFullPsi Y - (Y : ℝ) ^ 2 / 2| +
        |(Y : ℝ) ^ 2 / 2 - ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / 2| := by
    have heq : cesaroFullPsi Y - ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / 2 =
        (cesaroFullPsi Y - (Y : ℝ) ^ 2 / 2) +
          ((Y : ℝ) ^ 2 / 2 - ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / 2) := by ring
    rw [heq]
    exact abs_add_le _ _
  rw [hlin_diff] at htri
  have hextra_nn : 0 ≤ (2 ^ (A + 1) : ℝ) * (Y : ℝ) ^ 2 / L_Y ^ (A + 1) := by positivity
  have hcomb :
      cesaroShiftPolylogConst 0 A * (Y : ℝ) ^ 2 / L_Y ^ (A + 1) +
        (2 * ((A + 1).factorial : ℝ)) * (Y : ℝ) ^ 2 / L_Y ^ (A + 1) +
        (2 ^ (A + 1) : ℝ) * (Y : ℝ) ^ 2 / L_Y ^ (A + 1) =
        cesaroPrincipalPolylogConst A * (Y : ℝ) ^ 2 / L_Y ^ (A + 1) := by
    unfold cesaroPrincipalPolylogConst; ring
  linarith
/-- Scale-transfer inequality bounding `(Y : ℝ)^2 / (1 + log Y)^K` across `Y ≤ 5 * X` (`X ≥ 2`) in
terms of `(X : ℝ)^2 / (1 + log X)^K` using the integer dichotomy `Y^2 ≤ X` vs `X < Y^2`. -/
private lemma cesaroScaleBridge_le {X Y : ℕ} (hX : 2 ≤ X) (hY : Y ≤ 5 * X) (K : ℕ) :
    (Y : ℝ) ^ 2 / (1 + Real.log (Y : ℝ)) ^ K ≤
      (3 * (K.factorial : ℝ) + 25 * (2 ^ K : ℝ)) *
        (X : ℝ) ^ 2 / (1 + Real.log (X : ℝ)) ^ K := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  set L_X : ℝ := 1 + Real.log (X : ℝ)
  have hLX_ge1 : 1 ≤ L_X := by
    dsimp [L_X]; linarith [Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ X))]
  have hLX_pos : 0 < L_X := lt_of_lt_of_le zero_lt_one hLX_ge1
  by_cases hY0 : Y = 0
  · subst hY0; simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div]; positivity
  have hY1 : 1 ≤ Y := Nat.pos_of_ne_zero hY0
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY1
  set L_Y : ℝ := 1 + Real.log (Y : ℝ)
  have hLY_ge1 : 1 ≤ L_Y := by
    dsimp [L_Y]; linarith [Real.log_nonneg (Nat.one_le_cast.mpr hY1)]
  have hLY_pos : 0 < L_Y := lt_of_lt_of_le zero_lt_one hLY_ge1
  by_cases hsmall : Y ^ 2 ≤ X
  · have hY2_le_X : (Y : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast hsmall
    have h1 : (Y : ℝ) ^ 2 / L_Y ^ K ≤ (X : ℝ) :=
      (div_le_self (sq_nonneg _) (one_le_pow₀ hLY_ge1)).trans hY2_le_X
    have hexp_LX : Real.exp L_X ≤ 3 * (X : ℝ) := by
      dsimp [L_X]; rw [Real.exp_add, Real.exp_log hX_pos]
      exact mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num)) hX_pos.le
    have htay := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos K))).mp
      (Real.pow_div_factorial_le_exp L_X hLX_pos.le K)
    have hLX_pow : L_X ^ K ≤ 3 * (K.factorial : ℝ) * (X : ℝ) := by
      have : (0 : ℝ) ≤ (K.factorial : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2 : (X : ℝ) ≤ 3 * (K.factorial : ℝ) * (X : ℝ) ^ 2 / L_X ^ K := by
      rw [le_div_iff₀ (pow_pos hLX_pos K)]
      have hm := mul_le_mul_of_nonneg_left hLX_pow hX_pos.le
      linarith [show (X : ℝ) * (3 * (K.factorial : ℝ) * (X : ℝ)) =
        3 * (K.factorial : ℝ) * (X : ℝ) ^ 2 by ring]
    have hextra : 0 ≤ 25 * (2 ^ K : ℝ) * (X : ℝ) ^ 2 / L_X ^ K := by positivity
    calc
      (Y : ℝ) ^ 2 / L_Y ^ K ≤ 3 * (K.factorial : ℝ) * (X : ℝ) ^ 2 / L_X ^ K := h1.trans h2
      _ ≤ (3 * (K.factorial : ℝ) + 25 * (2 ^ K : ℝ)) * (X : ℝ) ^ 2 / L_X ^ K := by
        rw [add_mul, add_div]; linarith
  · push Not at hsmall
    have hX_lt_Y2 : (X : ℝ) ≤ (Y : ℝ) ^ 2 := by exact_mod_cast hsmall.le
    have hlogX_le : Real.log (X : ℝ) ≤ 2 * Real.log (Y : ℝ) := by
      have hl := Real.log_le_log hX_pos hX_lt_Y2
      rwa [Real.log_pow, Nat.cast_ofNat] at hl
    have hLX_le_2LY : L_X ≤ 2 * L_Y := by dsimp [L_X, L_Y]; linarith
    have hpow_le : L_X ^ K ≤ (2 ^ K : ℝ) * L_Y ^ K :=
      (pow_le_pow_left₀ hLX_pos.le hLX_le_2LY K).trans_eq (mul_pow 2 L_Y K)
    have hY_le_5X : (Y : ℝ) ^ 2 ≤ 25 * (X : ℝ) ^ 2 := by
      have h5 : (Y : ℝ) ≤ 5 * (X : ℝ) := by exact_mod_cast hY
      nlinarith
    have hmain : (Y : ℝ) ^ 2 / L_Y ^ K ≤ (25 * (2 ^ K : ℝ)) * (X : ℝ) ^ 2 / L_X ^ K := by
      rw [div_le_div_iff₀ (pow_pos hLY_pos K) (pow_pos hLX_pos K)]
      calc
        (Y : ℝ) ^ 2 * L_X ^ K ≤ (25 * (X : ℝ) ^ 2) * ((2 ^ K : ℝ) * L_Y ^ K) :=
          mul_le_mul hY_le_5X hpow_le (by positivity) (by positivity)
        _ = 25 * (2 ^ K : ℝ) * (X : ℝ) ^ 2 * L_Y ^ K := by ring
    have hextra : 0 ≤ 3 * (K.factorial : ℝ) * (X : ℝ) ^ 2 / L_X ^ K := by positivity
    calc
      (Y : ℝ) ^ 2 / L_Y ^ K ≤ 25 * (2 ^ K : ℝ) * (X : ℝ) ^ 2 / L_X ^ K := hmain
      _ ≤ (3 * (K.factorial : ℝ) + 25 * (2 ^ K : ℝ)) * (X : ℝ) ^ 2 / L_X ^ K := by
        rw [add_mul, add_div]; linarith

/-- Upper bound `((M : ℝ) * (Nat.log 2 M : ℝ) * Real.log 2) ≤ 30 * (K + 1)! * X^2 / (1 + log X)^K`
for every `M ≤ 5 * X` (`X ≥ 2`). -/
private lemma powers_of_two_cesaro_remainder_le_polylog {X M : ℕ} (hX : 2 ≤ X) (hM : M ≤ 5 * X)
    (K : ℕ) :
    (M : ℝ) * (Nat.log 2 M : ℝ) * Real.log 2 ≤
      30 * ((K + 1).factorial : ℝ) * (X : ℝ) ^ 2 / (1 + Real.log (X : ℝ)) ^ K := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  set L_X : ℝ := 1 + Real.log (X : ℝ)
  have hLX_ge1 : 1 ≤ L_X := by
    dsimp [L_X]; linarith [Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ X))]
  have hLX_pos : 0 < L_X := lt_of_lt_of_le zero_lt_one hLX_ge1
  by_cases hM0 : M = 0
  · subst hM0; simp only [Nat.cast_zero, Nat.log_zero_right, mul_zero, zero_mul]; positivity
  have hpow2 : ((2 ^ Nat.log 2 M : ℕ) : ℝ) ≤ (M : ℝ) :=
    Nat.cast_le.mpr (Nat.pow_log_le_self 2 hM0)
  have hlogM : (Nat.log 2 M : ℝ) * Real.log 2 ≤ Real.log (M : ℝ) := by
    have hl := Real.log_le_log (by positivity) hpow2
    rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hl
  have hlog5 : Real.log 5 ≤ 2 := by
    have h5_le_e2 : (5 : ℝ) ≤ Real.exp 2 := by
      have he1 : (2.71 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_d9.le.trans' (by norm_num)
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      rw [he2]; nlinarith
    have hl := Real.log_le_log (by norm_num) h5_le_e2
    rwa [Real.log_exp] at hl
  have hlogM_le : Real.log (M : ℝ) ≤ 2 * L_X := by
    have hl := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0))
      (show (M : ℝ) ≤ 5 * (X : ℝ) by exact_mod_cast hM)
    rw [Real.log_mul (by norm_num) hX_pos.ne'] at hl
    dsimp [L_X]
    linarith [Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ X))]
  have hprod_le : (M : ℝ) * (Nat.log 2 M : ℝ) * Real.log 2 ≤ 10 * (X : ℝ) * L_X := by
    have h1 : (M : ℝ) * ((Nat.log 2 M : ℝ) * Real.log 2) ≤ (5 * (X : ℝ)) * (2 * L_X) :=
      mul_le_mul (by exact_mod_cast hM) (hlogM.trans hlogM_le)
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) (by positivity)
    linarith
  have hexp_LX : Real.exp L_X ≤ 3 * (X : ℝ) := by
    dsimp [L_X]; rw [Real.exp_add, Real.exp_log hX_pos]
    exact mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num)) hX_pos.le
  have htay := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (K + 1)))).mp
    (Real.pow_div_factorial_le_exp L_X hLX_pos.le (K + 1))
  have hLX_K1 : L_X ^ (K + 1) ≤ 3 * ((K + 1).factorial : ℝ) * (X : ℝ) := by
    have : (0 : ℝ) ≤ ((K + 1).factorial : ℝ) := Nat.cast_nonneg _
    nlinarith
  refine hprod_le.trans ?_
  rw [le_div_iff₀ (pow_pos hLX_pos K)]
  have hrew : 10 * (X : ℝ) * L_X * L_X ^ K = 10 * (X : ℝ) * L_X ^ (K + 1) := by
    rw [pow_succ]; ring
  rw [hrew]
  calc
    10 * (X : ℝ) * L_X ^ (K + 1)
        ≤ 10 * (X : ℝ) * (3 * ((K + 1).factorial : ℝ) * (X : ℝ)) :=
          mul_le_mul_of_nonneg_left hLX_K1 (by positivity)
    _ = 30 * ((K + 1).factorial : ℝ) * (X : ℝ) ^ 2 := by ring

/-- Explicit computable constant for the unconditional pointwise odd-Chebyshev Prime Number Theorem
`|oddPrimeCountAP u 1 0 - u| ≤ oddPNTPolylogConst A * X / (1 + log X)^A`. -/
def oddPNTPolylogConst (A : ℕ) : ℝ :=
  let C_ces : ℝ :=
    cesaroPrincipalPolylogConst (2 * A + 1) *
      (3 * ((2 * A + 2).factorial : ℝ) + 25 * (2 ^ (2 * A + 2) : ℝ)) +
      30 * ((2 * A + 3).factorial : ℝ)
  2 * C_ces + 1 + 3 * ((A + 1).factorial : ℝ)

lemma oddPNTPolylogConst_pos (A : ℕ) : 0 < oddPNTPolylogConst A := by
  unfold oddPNTPolylogConst
  have h1 := cesaroPrincipalPolylogConst_pos (2 * A + 1)
  positivity

/-- **Unconditional Pointwise Odd-Chebyshev Prime Number Theorem at Every Polylogarithmic Scale**:
for **every** `A : ℕ`, **every** `X ≥ 2`, and **every** `u ∈ Icc 1 X`,
`|oddPrimeCountAP u 1 0 - (u : ℝ)| ≤ oddPNTPolylogConst A * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ A`. -/
theorem abs_oddPrimeCountAP_one_sub_le_polylog (A : ℕ) {X : ℕ} (hX : 2 ≤ X) :
    ∀ u ∈ Icc 1 X,
      |oddPrimeCountAP u 1 0 - (u : ℝ)| ≤
        oddPNTPolylogConst A * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  set L_X : ℝ := 1 + Real.log (X : ℝ)
  have hLX_ge1 : 1 ≤ L_X := by
    dsimp [L_X]; linarith [Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ X))]
  have hLX_pos : 0 < L_X := lt_of_lt_of_le zero_lt_one hLX_ge1
  set H : ℕ := Nat.floor ((X : ℝ) / L_X ^ (A + 1)) + 1
  have hH1 : 1 ≤ H := by dsimp [H]; omega
  have hH_gt : (X : ℝ) / L_X ^ (A + 1) < (H : ℝ) := by
    dsimp [H]; push_cast; exact Nat.lt_floor_add_one _
  have hHR_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1
  have hH_le_X1 : H ≤ X + 1 := by
    dsimp [H]
    have hfl : Nat.floor ((X : ℝ) / L_X ^ (A + 1)) ≤ X :=
      Nat.floor_le_of_le (div_le_self hX_pos.le (one_le_pow₀ hLX_ge1))
    omega
  have hXH_le_5X : (X + 1) + H ≤ 5 * X := by omega
  set C_ces : ℝ :=
    cesaroPrincipalPolylogConst (2 * A + 1) *
      (3 * ((2 * A + 2).factorial : ℝ) + 25 * (2 ^ (2 * A + 2) : ℝ)) +
      30 * ((2 * A + 3).factorial : ℝ)
  set E_ces : ℝ := C_ces * (X : ℝ) ^ 2 / L_X ^ (2 * A + 2)
  have hC_ces_pos : 0 < C_ces := by
    dsimp [C_ces]; have := cesaroPrincipalPolylogConst_pos (2 * A + 1); positivity
  have hE_ces_nn : 0 ≤ E_ces := by dsimp [E_ces]; positivity
  have hces_all : ∀ Y ∈ Icc 1 ((X + 1) + H),
      |cesaroOddPrimeCountAP Y 1 0 -
        ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / (2 * ((1 : ℕ).totient : ℝ))| ≤ E_ces := by
    intro Y hY
    have hY_le_5X : Y ≤ 5 * X := (mem_Icc.mp hY).2.trans hXH_le_5X
    have htot1 : ((1 : ℕ).totient : ℝ) = 1 := by simp
    rw [htot1, mul_one]
    have h1 := abs_cesaroOddPrimeCountAP_one_sub_fullPsi_le Y
    have h2 : |cesaroFullPsi Y - ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / 2| ≤
        cesaroPrincipalPolylogConst (2 * A + 1) *
          ((3 * ((2 * A + 2).factorial : ℝ) + 25 * (2 ^ (2 * A + 2) : ℝ)) *
            (X : ℝ) ^ 2 / L_X ^ (2 * A + 2)) := by
      have hsc : (Y : ℝ) ^ 2 / (1 + Real.log (Y : ℝ)) ^ (2 * A + 2) ≤
          (3 * ((2 * A + 2).factorial : ℝ) + 25 * (2 ^ (2 * A + 2) : ℝ)) *
            (X : ℝ) ^ 2 / L_X ^ (2 * A + 2) :=
        cesaroScaleBridge_le hX hY_le_5X (2 * A + 2)
      have hm := mul_le_mul_of_nonneg_left hsc (cesaroPrincipalPolylogConst_pos (2 * A + 1)).le
      have ha : cesaroPrincipalPolylogConst (2 * A + 1) * (Y : ℝ) ^ 2 /
          (1 + Real.log (Y : ℝ)) ^ ((2 * A + 1) + 1) =
          cesaroPrincipalPolylogConst (2 * A + 1) *
            ((Y : ℝ) ^ 2 / (1 + Real.log (Y : ℝ)) ^ (2 * A + 2)) := by ring
      exact (abs_cesaroFullPsi_sub_quad_le_polylog (2 * A + 1) Y).trans (ha.trans_le hm)
    have h3 : (Y : ℝ) * (Nat.log 2 (Y - 1) : ℝ) * Real.log 2 ≤
        30 * ((2 * A + 3).factorial : ℝ) * (X : ℝ) ^ 2 / L_X ^ (2 * A + 2) := by
      have hsub : (Y : ℝ) * (Nat.log 2 (Y - 1) : ℝ) * Real.log 2 ≤
          (Y : ℝ) * (Nat.log 2 Y : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (Nat.log_mono_right (Nat.sub_le Y 1))) (Nat.cast_nonneg _))
          (Real.log_nonneg (by norm_num))
      exact hsub.trans (powers_of_two_cesaro_remainder_le_polylog hX hY_le_5X (2 * A + 2))
    have hsum :
        cesaroPrincipalPolylogConst (2 * A + 1) *
            ((3 * ((2 * A + 2).factorial : ℝ) + 25 * (2 ^ (2 * A + 2) : ℝ)) *
              (X : ℝ) ^ 2 / L_X ^ (2 * A + 2)) +
          30 * ((2 * A + 3).factorial : ℝ) * (X : ℝ) ^ 2 / L_X ^ (2 * A + 2) = E_ces := by
      dsimp [E_ces, C_ces]; ring
    linarith
  have hraw := abs_oddPrimeCountAP_sub_div_le_of_cesaro
    (X := X + 1) (H := H) (q := 1) (b := 0) le_rfl hH1 hE_ces_nn hces_all
  -- Bound `2 * E_ces / H + H ≤ oddPNTPolylogConst A * X / L_X^A`.
  have h2E_div_H : 2 * E_ces / (H : ℝ) ≤ (2 * C_ces) * (X : ℝ) / L_X ^ A := by
    have h1 : 2 * E_ces / (H : ℝ) ≤ 2 * E_ces / ((X : ℝ) / L_X ^ (A + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hH_gt.le
    refine h1.trans ?_
    have hpow_split : L_X ^ (2 * A + 2) = L_X ^ (A + 1) * L_X ^ (A + 1) := by
      rw [← pow_add]; congr 1; ring
    have hrew : 2 * E_ces / ((X : ℝ) / L_X ^ (A + 1)) = (2 * C_ces) * (X : ℝ) / L_X ^ (A + 1) := by
      dsimp [E_ces]; rw [hpow_split]; field_simp [hX_pos.ne', hLX_pos.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hLX_pos A)
      (pow_le_pow_right₀ hLX_ge1 (by omega))
  have hH_upper : (H : ℝ) ≤ (1 + 3 * ((A + 1).factorial : ℝ)) * (X : ℝ) / L_X ^ A := by
    have hfl_le : (H : ℝ) ≤ (X : ℝ) / L_X ^ (A + 1) + 1 := by
      dsimp [H]; push_cast
      linarith [Nat.floor_le (div_nonneg hX_pos.le (pow_nonneg hLX_pos.le (A + 1)))]
    have hexp_LX : Real.exp L_X ≤ 3 * (X : ℝ) := by
      dsimp [L_X]; rw [Real.exp_add, Real.exp_log hX_pos]
      exact mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num)) hX_pos.le
    have htay := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (A + 1)))).mp
      (Real.pow_div_factorial_le_exp L_X hLX_pos.le (A + 1))
    have h1_le : (1 : ℝ) ≤ 3 * ((A + 1).factorial : ℝ) * (X : ℝ) / L_X ^ (A + 1) := by
      rw [le_div_iff₀ (pow_pos hLX_pos (A + 1)), one_mul]
      have : (0 : ℝ) ≤ ((A + 1).factorial : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hH_A1 : (H : ℝ) ≤ (1 + 3 * ((A + 1).factorial : ℝ)) * (X : ℝ) / L_X ^ (A + 1) := by
      calc
        (H : ℝ) ≤ (X : ℝ) / L_X ^ (A + 1) + 3 * ((A + 1).factorial : ℝ) * (X : ℝ) / L_X ^ (A + 1) :=
          by linarith
        _ = (1 + 3 * ((A + 1).factorial : ℝ)) * (X : ℝ) / L_X ^ (A + 1) := by ring
    exact hH_A1.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hLX_pos A)
      (pow_le_pow_right₀ hLX_ge1 (by omega)))
  intro u hu
  have hu' : u ∈ Icc 1 (X + 1 - 1) := by simpa using hu
  have htot1 : ((1 : ℕ).totient : ℝ) = 1 := by simp
  have hu_bound : |oddPrimeCountAP u 1 0 - (u : ℝ)| ≤ 2 * E_ces / (H : ℝ) + (H : ℝ) := by
    simpa [htot1] using hraw u hu'
  have hsum_const :
      (2 * C_ces) * (X : ℝ) / L_X ^ A +
        (1 + 3 * ((A + 1).factorial : ℝ)) * (X : ℝ) / L_X ^ A =
        oddPNTPolylogConst A * (X : ℝ) / L_X ^ A := by
    unfold oddPNTPolylogConst; dsimp only; ring
  linarith

/-- Explicit computable constant for the non-exceptional twisted Cesàro sum
`‖cesaroTwistedFullPsi Y χ‖` across `Y ≤ 5 * X` when `Q_star ≤ (1 + log X) ^ B`. -/
def cesaroNonExceptionalPolylogConst (B A : ℕ) : ℝ :=
  6 * ((2 * A + 2).factorial : ℝ) +
    25 * (2 ^ (2 * A + 2) : ℝ) * cesaroShiftPolylogConst (2 * B) (2 * A + 1)

lemma cesaroNonExceptionalPolylogConst_pos (B A : ℕ) :
    0 < cesaroNonExceptionalPolylogConst B A := by
  unfold cesaroNonExceptionalPolylogConst
  have := cesaroShiftPolylogConst_pos (2 * B) (2 * A + 1)
  positivity

/-- Explicit computable constant for the unconditional pointwise non-exceptional odd-AP discrepancy
`|nonExceptionalOddAPDiscrepancy t q b χ_exc| ≤ pointwiseNonExceptionalPolylogConst B A * X / (1 + log X)^A`. -/
def pointwiseNonExceptionalPolylogConst (B A : ℕ) : ℝ :=
  let C_R2 : ℝ := 30 * ((2 * A + 3).factorial : ℝ)
  let C_ces₁ : ℝ :=
    cesaroPrincipalPolylogConst (2 * A + 1) *
      (3 * ((2 * A + 2).factorial : ℝ) + 25 * (2 ^ (2 * A + 2) : ℝ))
  let C_H : ℝ := 1 + 3 * ((A + 1).factorial : ℝ)
  let C_E1 : ℝ := 2 * (C_ces₁ + C_R2) + C_H
  2 * (cesaroNonExceptionalPolylogConst B A + C_R2) + 2 * (C_H + 2 * C_E1)

lemma pointwiseNonExceptionalPolylogConst_pos (B A : ℕ) :
    0 < pointwiseNonExceptionalPolylogConst B A := by
  unfold pointwiseNonExceptionalPolylogConst
  have h1 := cesaroPrincipalPolylogConst_pos (2 * A + 1)
  have h2 := cesaroNonExceptionalPolylogConst_pos B A
  positivity

/-- **Unconditional Page–Siegel–Walfisz Theorem for `cesaroTwistedFullPsi` and
`nonExceptionalOddAPDiscrepancy` at Every Polylogarithmic Scale**:
for **every** `B A : ℕ`, **every** `X ≥ 2`, and **every** `Q_star ≥ 2` with
`(Q_star : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ B`, there exist a conductor `r ≥ 5` (`NeZero r`) and a
primitive real quadratic character `χ_exc : DirichletCharacter ℂ r` (`χ_exc.IsPrimitive`,
`χ_exc ^ 2 = 1`) such that:
1. for every `q ∈ Icc 1 Q_star` (`[NeZero q]`), every non-exceptional `χ` (`χ ≠ 1`,
   `χ ≠ if hdvd : r ∣ q then changeLevel hdvd χ_exc else 1`), and every `Y ∈ Icc 1 (5 * X)`,
   `‖cesaroTwistedFullPsi Y χ‖ ≤ cesaroNonExceptionalPolylogConst B A * X^2 / (1 + log X)^(2*A + 2)`,
   and
2. for every `q ∈ Icc 1 Q_star` (`[NeZero q]`), every `b < q` with `q.Coprime b`, and every
   `t ∈ Icc 1 (X - 1)`,
   `|nonExceptionalOddAPDiscrepancy t q b χ_exc| ≤
     pointwiseNonExceptionalPolylogConst B A * X / (1 + log X)^A`. -/
theorem exists_exceptionalCharacter_cesaro_and_pointwise_polylog
    (B A : ℕ) {X Q_star : ℕ} (hX : 2 ≤ X) (hQs : 2 ≤ Q_star)
    (hQs_poly : (Q_star : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ B) :
    ∃ (r : ℕ) (_ : NeZero r) (χ_exc : DirichletCharacter ℂ r),
      5 ≤ r ∧ χ_exc.IsPrimitive ∧ χ_exc ^ 2 = 1 ∧
      (∀ (q : ℕ) [NeZero q], q ∈ Icc 1 Q_star →
        ∀ (χ : DirichletCharacter ℂ q),
          χ ≠ 1 →
          χ ≠ (if hdvd : r ∣ q then DirichletCharacter.changeLevel hdvd χ_exc else 1) →
          ∀ Y ∈ Icc 1 (5 * X),
            ‖cesaroTwistedFullPsi Y χ‖ ≤
              cesaroNonExceptionalPolylogConst B A * (X : ℝ) ^ 2 /
                (1 + Real.log (X : ℝ)) ^ (2 * A + 2)) ∧
      (∀ (q : ℕ) [NeZero q], q ∈ Icc 1 Q_star →
        ∀ (b : ℕ), b < q → q.Coprime b →
          ∀ t ∈ Icc 1 (X - 1),
            |nonExceptionalOddAPDiscrepancy t q b χ_exc| ≤
              pointwiseNonExceptionalPolylogConst B A * (X : ℝ) /
                (1 + Real.log (X : ℝ)) ^ A) := by
  obtain ⟨r, hnz_r, χ_exc, hr5, hprim_exc, hsq_exc, hstrip_all⟩ :=
    exists_exceptionalCharacter_uniform_logDeriv_strip Q_star hQs
  let _ : NeZero r := hnz_r
  have hχ_exc_ne1 : χ_exc ≠ 1 := by
    intro h1
    have hc := hprim_exc
    rw [DirichletCharacter.IsPrimitive, h1, DirichletCharacter.conductor_one] at hc
    omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  set L_X : ℝ := 1 + Real.log (X : ℝ)
  have hLX_ge1 : 1 ≤ L_X := by
    dsimp [L_X]; linarith [Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ X))]
  have hLX_pos : 0 < L_X := lt_of_lt_of_le zero_lt_one hLX_ge1
  have hexp_LX : Real.exp L_X ≤ 3 * (X : ℝ) := by
    dsimp [L_X]; rw [Real.exp_add, Real.exp_log hX_pos]
    exact mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num)) hX_pos.le
  -- Part 1: Uniform Cesàro bound across `Y ∈ Icc 1 (5 * X)`.
  have hces_part :
      ∀ (q : ℕ) [NeZero q], q ∈ Icc 1 Q_star →
        ∀ (χ : DirichletCharacter ℂ q),
          χ ≠ 1 →
          χ ≠ (if hdvd : r ∣ q then DirichletCharacter.changeLevel hdvd χ_exc else 1) →
          ∀ Y ∈ Icc 1 (5 * X),
            ‖cesaroTwistedFullPsi Y χ‖ ≤
              cesaroNonExceptionalPolylogConst B A * (X : ℝ) ^ 2 / L_X ^ (2 * A + 2) := by
    intro q _ hq χ hχ hne_exc Y hYIcc
    rcases mem_Icc.mp hYIcc with ⟨hY1, hY_le_5X⟩
    by_cases hY_small : Y ≤ 2 ∨ Y ^ 2 ≤ X
    · -- Small `Y`: trivial triangle-inequality bound `‖cesaroTwistedFullPsi Y χ‖ ≤ (15/8) * Y^2 ≤ 2 * X`.
      have htriv : ‖cesaroTwistedFullPsi Y χ‖ ≤ 2 * (X : ℝ) := by
        rcases hY_small with hY2 | hY2_X
        · interval_cases Y <;> simp [cesaroTwistedFullPsi, hX_pos.le]
        · unfold cesaroTwistedFullPsi
          have h1 :
              ‖∑ n ∈ Icc 1 (Y - 1), (((Y - n : ℕ) : ℝ) : ℂ) * (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
                (Y : ℝ) * ∑ n ∈ Icc 1 (Y - 1), Λ n := by
            calc
              _ ≤ ∑ n ∈ Icc 1 (Y - 1),
                    ‖(((Y - n : ℕ) : ℝ) : ℂ) * (Λ n : ℂ) * χ (n : ZMod q)‖ := norm_sum_le _ _
              _ ≤ ∑ n ∈ Icc 1 (Y - 1), (Y : ℝ) * Λ n := by
                    refine sum_le_sum fun n _ => ?_
                    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                      Real.norm_of_nonneg (Nat.cast_nonneg _),
                      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                    have hYn : ((Y - n : ℕ) : ℝ) ≤ (Y : ℝ) := Nat.cast_le.mpr (Nat.sub_le Y n)
                    have hχ1 : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ n
                    calc
                      ((Y - n : ℕ) : ℝ) * Λ n * ‖χ (n : ZMod q)‖
                          ≤ ((Y - n : ℕ) : ℝ) * Λ n * 1 :=
                            mul_le_mul_of_nonneg_left hχ1
                              (mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)
                      _ ≤ (Y : ℝ) * Λ n := by
                            rw [mul_one]
                            exact mul_le_mul_of_nonneg_right hYn ArithmeticFunction.vonMangoldt_nonneg
              _ = (Y : ℝ) * ∑ n ∈ Icc 1 (Y - 1), Λ n := (mul_sum _ _ _).symm
          have hpsi : ∑ n ∈ Icc 1 (Y - 1), Λ n ≤ (15 / 8 : ℝ) * (Y : ℝ) := by
            have heq : ∑ n ∈ Icc 1 (Y - 1), Λ n = Chebyshev.psi ((Y - 1 : ℕ) : ℝ) := by
              rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
              have hsp : Icc 0 (Y - 1) = insert 0 (Icc 1 (Y - 1)) := by
                ext m; simp only [mem_Icc, mem_insert]; omega
              rw [hsp, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
            rw [heq]
            exact (chebyshev_psi_nat_le_fifteen_eighths (Y - 1)).trans
              (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le Y 1)) (by norm_num))
          have hY2R : (Y : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast hY2_X
          nlinarith [show (0 : ℝ) ≤ (Y : ℝ) by positivity]
      have htay := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (2 * A + 2)))).mp
        (Real.pow_div_factorial_le_exp L_X hLX_pos.le (2 * A + 2))
      have hLX_pow : L_X ^ (2 * A + 2) ≤ 3 * ((2 * A + 2).factorial : ℝ) * (X : ℝ) := by
        have : (0 : ℝ) ≤ ((2 * A + 2).factorial : ℝ) := Nat.cast_nonneg _
        nlinarith
      have h2X_le : 2 * (X : ℝ) ≤
          6 * ((2 * A + 2).factorial : ℝ) * (X : ℝ) ^ 2 / L_X ^ (2 * A + 2) := by
        rw [le_div_iff₀ (pow_pos hLX_pos (2 * A + 2))]
        have hm := mul_le_mul_of_nonneg_left hLX_pow (by positivity : 0 ≤ 2 * (X : ℝ))
        linarith [show 2 * (X : ℝ) * (3 * ((2 * A + 2).factorial : ℝ) * (X : ℝ)) =
          6 * ((2 * A + 2).factorial : ℝ) * (X : ℝ) ^ 2 by ring]
      have hextra :
          0 ≤ 25 * (2 ^ (2 * A + 2) : ℝ) * cesaroShiftPolylogConst (2 * B) (2 * A + 1) *
            (X : ℝ) ^ 2 / L_X ^ (2 * A + 2) := by
        have := cesaroShiftPolylogConst_pos (2 * B) (2 * A + 1); positivity
      calc
        ‖cesaroTwistedFullPsi Y χ‖ ≤ 6 * ((2 * A + 2).factorial : ℝ) * (X : ℝ) ^ 2 / L_X ^ (2 * A + 2) :=
          htriv.trans h2X_le
        _ ≤ cesaroNonExceptionalPolylogConst B A * (X : ℝ) ^ 2 / L_X ^ (2 * A + 2) := by
          unfold cesaroNonExceptionalPolylogConst; rw [add_mul, add_div]; linarith
    · -- Large `Y`: `3 ≤ Y` and `X < Y^2`, so `L_X ≤ 2 * L_Y ≤ L_Y^2` and `Q_star ≤ L_Y^(2*B)`.
      push Not at hY_small
      rcases hY_small with ⟨hY_gt2, hX_lt_Y2⟩
      have hY3 : 3 ≤ Y := by omega
      set L_Y : ℝ := 1 + Real.log (Y : ℝ)
      have hlogY_gt1 : 1 < Real.log (Y : ℝ) := by
        have hl := Real.log_lt_log (Real.exp_pos 1)
          (lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)) (by exact_mod_cast hY3 : (3 : ℝ) ≤ (Y : ℝ)))
        rwa [Real.log_exp] at hl
      have hLY_gt2 : 2 < L_Y := by dsimp [L_Y]; linarith
      have hLY_pos : 0 < L_Y := by linarith
      have hLX_le_2LY : L_X ≤ 2 * L_Y := by
        have hl := Real.log_le_log hX_pos (show (X : ℝ) ≤ (Y : ℝ) ^ 2 by exact_mod_cast hX_lt_Y2.le)
        rw [Real.log_pow, Nat.cast_ofNat] at hl
        dsimp [L_X, L_Y]; linarith
      have hLX_le_LY2 : L_X ≤ L_Y ^ 2 := by nlinarith
      have hQs_LY : (Q_star : ℝ) ≤ L_Y ^ (2 * B) := by
        calc
          (Q_star : ℝ) ≤ L_X ^ B := hQs_poly
          _ ≤ (L_Y ^ 2) ^ B := pow_le_pow_left₀ hLX_pos.le hLX_le_LY2 B
          _ = L_Y ^ (2 * B) := (pow_mul L_Y 2 B).symm
      set T : ℝ := L_Y ^ ((2 * A + 1) + 2)
      set V_T : ℕ := Q_star ^ 2 * (Nat.ceil T + 14)
      set ℒ_T : ℝ := 1 + Real.log (V_T : ℝ)
      set δ_T : ℝ := (1 / (4 * (10 ^ 22 : ℝ))) / ℒ_T ^ 11
      set B_T : ℝ := (10 ^ 27 : ℝ) * ℒ_T ^ 12
      obtain ⟨hT_ge2, hδT_pos, hδT_le, hBT_nn, hdecay⟩ :=
        contourShift_polylog_decay_bound hY3 (by omega : 1 ≤ Q_star) (2 * B) (2 * A + 1) hQs_LY
      change 2 ≤ T at hT_ge2
      change 0 < δ_T at hδT_pos
      change δ_T ≤ 1 / 4 at hδT_le
      change 0 ≤ B_T at hBT_nn
      change 6 * (Y : ℝ) ^ 2 * L_Y / T + 2 * (Y : ℝ) ^ 2 * B_T / T ^ 2 +
        (Y : ℝ) ^ 2 * B_T * Real.exp (-δ_T * Real.log (Y : ℝ)) ≤
        cesaroShiftPolylogConst (2 * B) (2 * A + 1) * (Y : ℝ) ^ 2 / L_Y ^ ((2 * A + 1) + 1) at hdecay
      have hVT1 : 1 ≤ V_T := Nat.mul_pos (by nlinarith : 0 < Q_star ^ 2) (by omega)
      have hℒT_ge1 : 1 ≤ ℒ_T := by
        dsimp [ℒ_T]; linarith [Real.log_nonneg (Nat.one_le_cast.mpr hVT1)]
      have hℒT_pos : 0 < ℒ_T := lt_of_lt_of_le zero_lt_one hℒT_ge1
      have hrect_both :
          ∀ z ∈ Rectangle.closedRect (1 - δ_T) (1 + 1 / Real.log (Y : ℝ)) (-T) T,
            DirichletCharacter.LFunction χ z ≠ 0 ∧
              ‖deriv (DirichletCharacter.LFunction χ) z / DirichletCharacter.LFunction χ z‖ ≤ B_T := by
        intro z hz
        obtain ⟨hx, hy⟩ := Complex.mem_reProdIm.mp hz
        have ha_lt_c : 1 - δ_T ≤ 1 + 1 / Real.log (Y : ℝ) := by
          linarith [div_pos zero_lt_one (lt_trans zero_lt_one hlogY_gt1)]
        rw [Set.uIcc_of_le ha_lt_c] at hx
        rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hy
        have hVz_le : Q_star ^ 2 * (Nat.ceil |z.im| + 14) ≤ V_T :=
          Nat.mul_le_mul_left (Q_star ^ 2)
            (Nat.add_le_add_right (Nat.ceil_mono (abs_le.mpr hy)) 14)
        have hVz1 : 1 ≤ Q_star ^ 2 * (Nat.ceil |z.im| + 14) :=
          Nat.mul_pos (by nlinarith : 0 < Q_star ^ 2) (by omega)
        set L_z : ℝ := 1 + Real.log ((Q_star ^ 2 * (Nat.ceil |z.im| + 14) : ℕ) : ℝ)
        have hLz_pos : 0 < L_z := by
          dsimp [L_z]; linarith [Real.log_nonneg (Nat.one_le_cast.mpr hVz1)]
        have hLz_le : L_z ≤ ℒ_T := by
          dsimp [L_z, ℒ_T]
          linarith [Real.log_le_log (Nat.cast_pos.mpr hVz1) (Nat.cast_le.mpr hVz_le)]
        have hstrip_z : 1 - (1 / (4 * (10 ^ 22 : ℝ))) / L_z ^ 11 ≤ z.re := by
          have h1 : δ_T ≤ (1 / (4 * (10 ^ 22 : ℝ))) / L_z ^ 11 :=
            div_le_div_of_nonneg_left (by norm_num) (pow_pos hLz_pos 11)
              (pow_le_pow_left₀ hLz_pos.le hLz_le 11)
          linarith [hx.1]
        obtain ⟨hnz_z, hlogD_z⟩ := hstrip_all q hq χ hχ hne_exc z hstrip_z
        refine ⟨hnz_z, hlogD_z.trans ?_⟩
        dsimp [B_T]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLz_pos.le hLz_le 12) (by norm_num)
      have hshift := (norm_cesaroTwistedFullPsi_le_of_strip_logDeriv hY3 hχ hT_ge2 hδT_pos hδT_le hBT_nn
        (fun z hz => (hrect_both z hz).1) (fun z hz => (hrect_both z hz).2)).trans hdecay
      have hY_le_25 : (Y : ℝ) ^ 2 ≤ 25 * (X : ℝ) ^ 2 := by
        have h5 : (Y : ℝ) ≤ 5 * (X : ℝ) := by exact_mod_cast hY_le_5X
        nlinarith
      have hpow_LX : L_X ^ (2 * A + 2) ≤ (2 ^ (2 * A + 2) : ℝ) * L_Y ^ (2 * A + 2) :=
        (pow_le_pow_left₀ hLX_pos.le hLX_le_2LY (2 * A + 2)).trans_eq (mul_pow 2 L_Y (2 * A + 2))
      have hscale :
          cesaroShiftPolylogConst (2 * B) (2 * A + 1) * (Y : ℝ) ^ 2 / L_Y ^ ((2 * A + 1) + 1) ≤
            (25 * (2 ^ (2 * A + 2) : ℝ) * cesaroShiftPolylogConst (2 * B) (2 * A + 1)) *
              (X : ℝ) ^ 2 / L_X ^ (2 * A + 2) := by
        have hc_pos := cesaroShiftPolylogConst_pos (2 * B) (2 * A + 1)
        have h2A : (2 * A + 1) + 1 = 2 * A + 2 := by ring
        rw [h2A, div_le_div_iff₀ (pow_pos hLY_pos (2 * A + 2)) (pow_pos hLX_pos (2 * A + 2))]
        calc
          cesaroShiftPolylogConst (2 * B) (2 * A + 1) * (Y : ℝ) ^ 2 * L_X ^ (2 * A + 2)
              ≤ (cesaroShiftPolylogConst (2 * B) (2 * A + 1) * (25 * (X : ℝ) ^ 2)) *
                  ((2 ^ (2 * A + 2) : ℝ) * L_Y ^ (2 * A + 2)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hY_le_25 hc_pos.le) hpow_LX
                  (by positivity) (by positivity)
          _ = 25 * (2 ^ (2 * A + 2) : ℝ) * cesaroShiftPolylogConst (2 * B) (2 * A + 1) *
                (X : ℝ) ^ 2 * L_Y ^ (2 * A + 2) := by ring
      have hextra : 0 ≤ 6 * ((2 * A + 2).factorial : ℝ) * (X : ℝ) ^ 2 / L_X ^ (2 * A + 2) := by
        positivity
      calc
        ‖cesaroTwistedFullPsi Y χ‖ ≤
            (25 * (2 ^ (2 * A + 2) : ℝ) * cesaroShiftPolylogConst (2 * B) (2 * A + 1)) *
              (X : ℝ) ^ 2 / L_X ^ (2 * A + 2) := hshift.trans hscale
        _ ≤ cesaroNonExceptionalPolylogConst B A * (X : ℝ) ^ 2 / L_X ^ (2 * A + 2) := by
            unfold cesaroNonExceptionalPolylogConst; rw [add_mul, add_div]; linarith
  refine ⟨r, inferInstance, χ_exc, hr5, hprim_exc, hsq_exc, hces_part, ?_⟩
  -- Part 2: Pointwise `nonExceptionalOddAPDiscrepancy` bound via Module 18 unsmoothing!
  intro q _ hq b hb_lt hcop_b t ht
  set H : ℕ := Nat.floor ((X : ℝ) / L_X ^ (A + 1)) + 1
  have hH1 : 1 ≤ H := by dsimp [H]; omega
  have hH_gt : (X : ℝ) / L_X ^ (A + 1) < (H : ℝ) := by
    dsimp [H]; push_cast; exact Nat.lt_floor_add_one _
  have hH_le_X1 : H ≤ X + 1 := by
    dsimp [H]
    have hfl : Nat.floor ((X : ℝ) / L_X ^ (A + 1)) ≤ X :=
      Nat.floor_le_of_le (div_le_self hX_pos.le (one_le_pow₀ hLX_ge1))
    omega
  have hM_le_5X : X + 2 * H + 1 ≤ 5 * X := by omega
  set C_R2 : ℝ := 30 * ((2 * A + 3).factorial : ℝ)
  set C_ces₁ : ℝ :=
    cesaroPrincipalPolylogConst (2 * A + 1) *
      (3 * ((2 * A + 2).factorial : ℝ) + 25 * (2 ^ (2 * A + 2) : ℝ))
  set C_H : ℝ := 1 + 3 * ((A + 1).factorial : ℝ)
  set E_ces₁ : ℝ := C_ces₁ * (X : ℝ) ^ 2 / L_X ^ (2 * A + 2)
  set E_ces_char : ℝ := cesaroNonExceptionalPolylogConst B A * (X : ℝ) ^ 2 / L_X ^ (2 * A + 2)
  have hC_ces₁_pos : 0 < C_ces₁ := by
    dsimp [C_ces₁]; have := cesaroPrincipalPolylogConst_pos (2 * A + 1); positivity
  have hE₁_nn : 0 ≤ E_ces₁ := by dsimp [E_ces₁]; positivity
  have hE_ch_nn : 0 ≤ E_ces_char := by
    dsimp [E_ces_char]; have := cesaroNonExceptionalPolylogConst_pos B A; positivity
  have hces₁_in : ∀ Y ∈ Icc 1 (X + 2 * H + 1),
      |cesaroFullPsi Y - ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / 2| ≤ E_ces₁ := by
    intro Y hY
    have hY_5X : Y ≤ 5 * X := (mem_Icc.mp hY).2.trans hM_le_5X
    have hsc : (Y : ℝ) ^ 2 / (1 + Real.log (Y : ℝ)) ^ (2 * A + 2) ≤
        (3 * ((2 * A + 2).factorial : ℝ) + 25 * (2 ^ (2 * A + 2) : ℝ)) *
          (X : ℝ) ^ 2 / L_X ^ (2 * A + 2) :=
      cesaroScaleBridge_le hX hY_5X (2 * A + 2)
    have hm := mul_le_mul_of_nonneg_left hsc (cesaroPrincipalPolylogConst_pos (2 * A + 1)).le
    have ha : cesaroPrincipalPolylogConst (2 * A + 1) * (Y : ℝ) ^ 2 /
        (1 + Real.log (Y : ℝ)) ^ ((2 * A + 1) + 1) =
        cesaroPrincipalPolylogConst (2 * A + 1) *
          ((Y : ℝ) ^ 2 / (1 + Real.log (Y : ℝ)) ^ (2 * A + 2)) := by ring
    have hb : cesaroPrincipalPolylogConst (2 * A + 1) *
        ((3 * ((2 * A + 2).factorial : ℝ) + 25 * (2 ^ (2 * A + 2) : ℝ)) *
          (X : ℝ) ^ 2 / L_X ^ (2 * A + 2)) = E_ces₁ := by
      dsimp [E_ces₁, C_ces₁]; ring
    exact (abs_cesaroFullPsi_sub_quad_le_polylog (2 * A + 1) Y).trans ((ha.trans_le hm).trans_eq hb)
  have hces_char_in : ∀ Y ∈ Icc 1 (X + H),
      (1 / (q.totient : ℝ)) *
        (∑ χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ q)).erase
            (if hdvd : r ∣ q then DirichletCharacter.changeLevel hdvd χ_exc else 1),
          ‖cesaroTwistedFullPsi Y χ‖) ≤ E_ces_char := by
    intro Y hY
    have hYI5 : Y ∈ Icc 1 (5 * X) :=
      mem_Icc.mpr ⟨(mem_Icc.mp hY).1, (mem_Icc.mp hY).2.trans (by omega)⟩
    let S_ne := (Finset.univ.erase (1 : DirichletCharacter ℂ q)).erase
      (if hdvd : r ∣ q then DirichletCharacter.changeLevel hdvd χ_exc else 1)
    have htot_pos : (0 : ℝ) < (q.totient : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr (mem_Icc.mp hq).1)
    have hcard_le : (S_ne.card : ℝ) ≤ (q.totient : ℝ) := by
      have hc1 : S_ne.card ≤ (Finset.univ : Finset (DirichletCharacter ℂ q)).card :=
        card_le_card (subset_univ S_ne)
      have huniv : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
      exact_mod_cast (hc1.trans_eq huniv)
    have hsum_le : ∑ χ ∈ S_ne, ‖cesaroTwistedFullPsi Y χ‖ ≤ (S_ne.card : ℝ) * E_ces_char := by
      calc
        ∑ χ ∈ S_ne, ‖cesaroTwistedFullPsi Y χ‖
            ≤ ∑ _χ ∈ S_ne, E_ces_char := sum_le_sum fun χ hχS => by
              have hne_exc : χ ≠ (if hdvd : r ∣ q then DirichletCharacter.changeLevel hdvd χ_exc else 1) :=
                (Finset.mem_erase.mp hχS).1
              have hne_1 : χ ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hχS).2).1
              exact hces_part q hq χ hne_1 hne_exc Y hYI5
        _ = (S_ne.card : ℝ) * E_ces_char := by rw [sum_const, nsmul_eq_mul]
    calc
      (1 / (q.totient : ℝ)) * (∑ χ ∈ S_ne, ‖cesaroTwistedFullPsi Y χ‖)
          ≤ ((S_ne.card : ℝ) / (q.totient : ℝ)) * E_ces_char := by
            have := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (q.totient : ℝ))
            linarith [show (1 / (q.totient : ℝ)) * ((S_ne.card : ℝ) * E_ces_char) =
              ((S_ne.card : ℝ) / (q.totient : ℝ)) * E_ces_char by ring]
      _ ≤ 1 * E_ces_char :=
            mul_le_mul_of_nonneg_right ((div_le_one htot_pos).mpr hcard_le) hE_ch_nn
      _ = E_ces_char := one_mul _
  have hbridge := abs_nonExceptionalOddAPDiscrepancy_le_of_cesaroFullPsi
    hb_lt hcop_b hH1 hχ_exc_ne1 hsq_exc hE₁_nn hE_ch_nn hces₁_in hces_char_in t ht
  set R₂ : ℝ := ((X + 2 * H + 1 : ℕ) : ℝ) * (Nat.log 2 (X + 2 * H + 1) : ℝ) * Real.log 2
  have hR₂_le : R₂ ≤ C_R2 * (X : ℝ) ^ 2 / L_X ^ (2 * A + 2) :=
    powers_of_two_cesaro_remainder_le_polylog hX hM_le_5X (2 * A + 2)
  have hpow_split : L_X ^ (2 * A + 2) = L_X ^ (A + 1) * L_X ^ (A + 1) := by
    rw [← pow_add]; congr 1; ring
  have hdiv_H_helper : ∀ C : ℝ, 0 ≤ C →
      2 * (C * (X : ℝ) ^ 2 / L_X ^ (2 * A + 2)) / (H : ℝ) ≤ (2 * C) * (X : ℝ) / L_X ^ (A + 1) := by
    intro C hC
    have h1 : 2 * (C * (X : ℝ) ^ 2 / L_X ^ (2 * A + 2)) / (H : ℝ) ≤
        2 * (C * (X : ℝ) ^ 2 / L_X ^ (2 * A + 2)) / ((X : ℝ) / L_X ^ (A + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hH_gt.le
    refine h1.trans_eq ?_
    rw [hpow_split]; field_simp [hX_pos.ne', hLX_pos.ne']
  have hH_A1 : (H : ℝ) ≤ C_H * (X : ℝ) / L_X ^ (A + 1) := by
    have hfl_le : (H : ℝ) ≤ (X : ℝ) / L_X ^ (A + 1) + 1 := by
      dsimp [H]; push_cast
      linarith [Nat.floor_le (div_nonneg hX_pos.le (pow_nonneg hLX_pos.le (A + 1)))]
    have htay := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (A + 1)))).mp
      (Real.pow_div_factorial_le_exp L_X hLX_pos.le (A + 1))
    have h1_le : (1 : ℝ) ≤ 3 * ((A + 1).factorial : ℝ) * (X : ℝ) / L_X ^ (A + 1) := by
      rw [le_div_iff₀ (pow_pos hLX_pos (A + 1)), one_mul]
      have : (0 : ℝ) ≤ ((A + 1).factorial : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc
      (H : ℝ) ≤ (X : ℝ) / L_X ^ (A + 1) + 3 * ((A + 1).factorial : ℝ) * (X : ℝ) / L_X ^ (A + 1) :=
        by linarith
      _ = C_H * (X : ℝ) / L_X ^ (A + 1) := by dsimp [C_H]; ring
  set E₁_b : ℝ := 2 * (E_ces₁ + R₂) / (H : ℝ) + (H : ℝ)
  have hE₁_le : E₁_b ≤ (2 * (C_ces₁ + C_R2) + C_H) * (X : ℝ) / L_X ^ (A + 1) := by
    have hsum1 : E_ces₁ + R₂ ≤ (C_ces₁ + C_R2) * (X : ℝ) ^ 2 / L_X ^ (2 * A + 2) := by
      dsimp [E_ces₁]; rw [add_mul, add_div]; linarith
    have hd1 : 2 * (E_ces₁ + R₂) / (H : ℝ) ≤
        (2 * (C_ces₁ + C_R2)) * (X : ℝ) / L_X ^ (A + 1) := by
      have h0 : 2 * (E_ces₁ + R₂) / (H : ℝ) ≤
          2 * ((C_ces₁ + C_R2) * (X : ℝ) ^ 2 / L_X ^ (2 * A + 2)) / (H : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg H)
      exact h0.trans (hdiv_H_helper (C_ces₁ + C_R2) (by dsimp [C_R2]; positivity))
    dsimp [E₁_b]
    calc
      2 * (E_ces₁ + R₂) / (H : ℝ) + (H : ℝ)
          ≤ (2 * (C_ces₁ + C_R2)) * (X : ℝ) / L_X ^ (A + 1) + C_H * (X : ℝ) / L_X ^ (A + 1) :=
            add_le_add hd1 hH_A1
      _ = (2 * (C_ces₁ + C_R2) + C_H) * (X : ℝ) / L_X ^ (A + 1) := by ring
  have hne_div_H :
      2 * (E_ces_char + R₂) / (H : ℝ) ≤
        (2 * (cesaroNonExceptionalPolylogConst B A + C_R2)) * (X : ℝ) / L_X ^ (A + 1) := by
    have hsum2 :
        E_ces_char + R₂ ≤
          (cesaroNonExceptionalPolylogConst B A + C_R2) * (X : ℝ) ^ 2 / L_X ^ (2 * A + 2) := by
      dsimp [E_ces_char]; rw [add_mul, add_div]; linarith
    have h0 : 2 * (E_ces_char + R₂) / (H : ℝ) ≤
        2 * ((cesaroNonExceptionalPolylogConst B A + C_R2) * (X : ℝ) ^ 2 / L_X ^ (2 * A + 2)) /
          (H : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg H)
    exact h0.trans (hdiv_H_helper (cesaroNonExceptionalPolylogConst B A + C_R2)
      (by have := cesaroNonExceptionalPolylogConst_pos B A; dsimp [C_R2]; positivity))
  have htot_ge1 : (1 : ℝ) ≤ (q.totient : ℝ) :=
    Nat.one_le_cast.mpr (Nat.totient_pos.mpr (mem_Icc.mp hq).1)
  have hsecond_term :
      2 * ((H : ℝ) + 2 * E₁_b) / (q.totient : ℝ) ≤
        (2 * (C_H + 2 * (2 * (C_ces₁ + C_R2) + C_H))) * (X : ℝ) / L_X ^ (A + 1) := by
    have h1 : 2 * ((H : ℝ) + 2 * E₁_b) / (q.totient : ℝ) ≤ 2 * ((H : ℝ) + 2 * E₁_b) :=
      div_le_self (by dsimp [E₁_b]; positivity) htot_ge1
    refine h1.trans ?_
    calc
      2 * ((H : ℝ) + 2 * E₁_b)
          ≤ 2 * (C_H * (X : ℝ) / L_X ^ (A + 1) +
              2 * ((2 * (C_ces₁ + C_R2) + C_H) * (X : ℝ) / L_X ^ (A + 1))) := by linarith
      _ = (2 * (C_H + 2 * (2 * (C_ces₁ + C_R2) + C_H))) * (X : ℝ) / L_X ^ (A + 1) := by ring
  have htotal_A1 :
      |nonExceptionalOddAPDiscrepancy t q b χ_exc| ≤
        pointwiseNonExceptionalPolylogConst B A * (X : ℝ) / L_X ^ (A + 1) := by
    have hcomb :
        (2 * (cesaroNonExceptionalPolylogConst B A + C_R2)) * (X : ℝ) / L_X ^ (A + 1) +
          (2 * (C_H + 2 * (2 * (C_ces₁ + C_R2) + C_H))) * (X : ℝ) / L_X ^ (A + 1) =
          pointwiseNonExceptionalPolylogConst B A * (X : ℝ) / L_X ^ (A + 1) := by
      unfold pointwiseNonExceptionalPolylogConst; dsimp only; ring
    change |nonExceptionalOddAPDiscrepancy t q b χ_exc| ≤
      2 * (E_ces_char + R₂) / (H : ℝ) + 2 * ((H : ℝ) + 2 * E₁_b) / (q.totient : ℝ) at hbridge
    linarith
  exact htotal_A1.trans (div_le_div_of_nonneg_left
    (by have := pointwiseNonExceptionalPolylogConst_pos B A; positivity)
    (pow_pos hLX_pos A) (pow_le_pow_right₀ hLX_ge1 (by omega)))

end TruthMines.GoldbachConjecture

end
