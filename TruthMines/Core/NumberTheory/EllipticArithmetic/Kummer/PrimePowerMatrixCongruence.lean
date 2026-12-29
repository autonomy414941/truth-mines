/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.FiniteLevelLifting
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Module.NatInt

/-!
# Odd prime-power matrix congruence

The existing prime-power lift of the negative identity in a compatible
family of actual two-by-two matrices. At a successive level the matrix
difference lies in the reduction kernel, whose square and prime multiple
vanish. The original Kummer arguments can use this matrix calculation
without relying on another regulator proof.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open Matrix

private theorem neg_one_add_sq_zero_pow {R : Type*} [Ring R] {C : R} (hC2 : C * C = 0) :
    ∀ m : ℕ, (-1 + C) ^ m = (-1 : R) ^ m * (1 - (m : R) * C)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, neg_one_add_sq_zero_pow hC2 m, mul_assoc]
    have hstep : (1 - (m : R) * C) * (-1 + C) = (-1 : R) * (1 - ((m + 1 : ℕ) : R) * C) := by
      rw [mul_add, mul_neg, mul_one, sub_mul, one_mul, mul_assoc, hC2, mul_zero, sub_zero,
        neg_one_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      abel
    rw [hstep, ← mul_assoc, ← pow_succ]

/-- Odd-prime-power `-I₂` lift in `Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ n))`:
if `M 0 = -1` mod `ℓ` and `M (n + 1)` reduces to `M n` mod `ellLvl ℓ n`, then
`(M n) ^ (ℓ ^ n) = -1` for every `n : ℕ`. -/
theorem neg_one_pow_lift_prime_pow {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ_odd : 2 < ℓ)
    (M : ∀ n : ℕ, Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ n)))
    (hM0 : M 0 = -1)
    (hM_compat : ∀ n : ℕ,
      (M (n + 1)).map (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) = M n) :
    ∀ n : ℕ, (M n) ^ (ℓ ^ n) = -1
  | 0 => by rw [pow_zero, pow_one, hM0]
  | n + 1 => by
    have ih := neg_one_pow_lift_prime_pow hℓ hℓ_odd M hM0 hM_compat n
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    let φ := ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))
    set B : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ (n + 1))) := (M (n + 1)) ^ (ℓ ^ n)
    set C : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ (n + 1))) := B + 1
    have hB_map : B.map φ = -1 := by
      dsimp [B]
      rw [Matrix.map_pow, hM_compat n, ih]
    have hC_map : C.map φ = 0 := by
      change φ.mapMatrix (B + 1) = 0
      rw [map_add, map_one]
      change B.map φ + 1 = 0
      rw [hB_map, neg_add_cancel]
    have hC_factor : ∃ D : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ (n + 1))),
        C = ((ellLvl ℓ n : ℕ) : ZMod (ellLvl ℓ (n + 1))) • D := by
      have hdvd : ∀ i j : Fin 2, ellLvl ℓ n ∣ (C i j).val := by
        intro i j
        have hij : φ (C i j) = 0 := congrFun (congrFun hC_map i) j
        change (C i j).cast = (0 : ZMod (ellLvl ℓ n)) at hij
        rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hij
        exact hij
      refine ⟨fun i j ↦ (((C i j).val / ellLvl ℓ n : ℕ) : ZMod (ellLvl ℓ (n + 1))), ?_⟩
      ext i j
      change C i j = ((ellLvl ℓ n : ℕ) : ZMod (ellLvl ℓ (n + 1))) *
        (((C i j).val / ellLvl ℓ n : ℕ) : ZMod (ellLvl ℓ (n + 1)))
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (hdvd i j), ZMod.natCast_zmod_val]
    obtain ⟨D, hCD⟩ := hC_factor
    have hC2 : C * C = 0 := by
      rw [hCD, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Nat.cast_mul]
      have hzero : ((ellLvl ℓ n * ellLvl ℓ n : ℕ) : ZMod (ellLvl ℓ (n + 1))) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (ellLvl_dvd_sq ℓ n)
      rw [hzero, zero_smul]
    have hℓC : ((ℓ : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ (n + 1)))) * C = 0 := by
      rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod (ellLvl ℓ (n + 1))),
        hCD, smul_smul, ← Nat.cast_mul, mul_comm ℓ (ellLvl ℓ n), ← ellLvl_succ]
      have hzero : ((ellLvl ℓ (n + 1) : ℕ) : ZMod (ellLvl ℓ (n + 1))) = 0 := ZMod.natCast_self _
      rw [hzero, zero_smul]
    have hB_eq : B = -1 + C := by dsimp [C]; abel
    have hpow_split : (M (n + 1)) ^ (ℓ ^ (n + 1)) = B ^ ℓ := by
      dsimp [B]
      rw [pow_succ, pow_mul]
    rw [hpow_split, hB_eq, neg_one_add_sq_zero_pow hC2 ℓ, hℓC, sub_zero, mul_one]
    exact (hℓ.odd_of_ne_two (by omega)).neg_one_pow

end TruthMines.Core.NumberTheory.EllipticArithmetic
