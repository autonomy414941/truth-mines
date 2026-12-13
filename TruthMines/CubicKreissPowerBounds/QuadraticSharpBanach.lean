import Mathlib.Analysis.Normed.Module.FiniteDimension
import TruthMines.CubicKreissPowerBounds.Defs
import TruthMines.CubicKreissPowerBounds.NilpotentLowerBounds
import TruthMines.CubicKreissPowerBounds.QuadraticSharpBanachCert
import TruthMines.QuadraticKreissPowerBounds.ScalarBounds

/-!
# Sharp Arbitrary-Norm Quadratic Kreiss Theorem (`C(2) = 4`)

Resolves the exact arbitrary-norm two-dimensional Kreiss constant:

- **`norm_pow_le_four_mul_banach_quadratic`**: every bounded linear operator `A` on an arbitrary
  complex Banach space `E` annihilated by a nonzero polynomial of degree at most `2` with
  `IsKreissBounded A K` (`1 ≤ K`) satisfies `‖A ^ k‖ ≤ 4 * K` for all `k : ℕ`.
- **`normKreissMultiplier_le_four_of_finrank_le_two`**: `C_{‖·‖}(E) ≤ 4` for every complex normed
  space `E` of dimension at most `2`.
- **`normKreissMultiplier_eq_four_of_finrank_eq_two`**: `C_{‖·‖}(E) = 4` for every two-dimensional
  complex normed space `E` (closing the `4 ≤ C(2) ≤ 128599 / 25920` gap left open in
  `TruthMines.QuadraticKreissPowerBounds`).
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open TruthMines.QuadraticKreissPowerBounds

namespace TruthMines.CubicKreissPowerBounds

/-! ### Fixed-Point Stream Soundness and Ceiling Division Helpers -/

section StreamSoundness

private theorem quadScale_pos : (0 : ℝ) < (quadScale : ℝ) := by
  dsimp [quadScale]; norm_num

private theorem div_le_ceilDivNat {a b : ℕ} (hb : 1 ≤ b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDivNat a b : ℝ) := by
  have hmul : a ≤ ceilDivNat a b * b := by
    unfold ceilDivNat
    have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 : (a + b - 1) % b < b := Nat.mod_lt _ (by omega)
    rw [Nat.mul_comm]
    omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  rw [div_le_iff₀ hb_pos]
  exact_mod_cast hmul

private theorem nat_sub_cast_ge (a b : ℕ) :
    (a : ℝ) - (b : ℝ) ≤ ((a - b : ℕ) : ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · have hlt : a < b := by omega
    have h0 : a - b = 0 := Nat.sub_eq_zero_of_le hlt.le
    rw [h0, Nat.cast_zero]
    have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hlt
    linarith

private theorem nat_ble_true_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b :=
  Iff.of_eq Nat.ble_eq

private theorem bool_not_ble_true_iff {a b : ℕ} :
    Bool.not (Nat.ble a b) = true ↔ b < a := by
  cases h : Nat.ble a b
  · have hnot : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
    simp; omega
  · have hle : a ≤ b := Nat.ble_eq.mp h
    simp; omega

/-- Generic soundness of `verifyQuadStream`: if `verifyQuadStream leafFn fuel st u0 u1 v0 v1 d0 d1`
returns `some st'`, and `leafFn` implies `Goal` on every box containing `(u, v, d)` at scale `S`,
then `Goal` holds whenever `(u, v, d)` lies in `[u0/S, u1/S] × [v0/S, v1/S] × [d0/S, d1/S]`. -/
private theorem verifyQuadStream_sound
    {leafFn : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
    {Goal : Prop} {u v d : ℝ}
    (hleaf : ∀ u0 u1 v0 v1 d0 d1 tag p1 p2 p3 p4 fl,
      leafFn u0 u1 v0 v1 d0 d1 tag p1 p2 p3 p4 fl = true →
      (u0 : ℝ) / (quadScale : ℝ) ≤ u → u ≤ (u1 : ℝ) / (quadScale : ℝ) →
      (v0 : ℝ) / (quadScale : ℝ) ≤ v → v ≤ (v1 : ℝ) / (quadScale : ℝ) →
      (d0 : ℝ) / (quadScale : ℝ) ≤ d → d ≤ (d1 : ℝ) / (quadScale : ℝ) → Goal) :
    ∀ (fuel st u0 u1 v0 v1 d0 d1 st' : ℕ),
      verifyQuadStream leafFn fuel st u0 u1 v0 v1 d0 d1 = some st' →
      (u0 : ℝ) / (quadScale : ℝ) ≤ u → u ≤ (u1 : ℝ) / (quadScale : ℝ) →
      (v0 : ℝ) / (quadScale : ℝ) ≤ v → v ≤ (v1 : ℝ) / (quadScale : ℝ) →
      (d0 : ℝ) / (quadScale : ℝ) ≤ d → d ≤ (d1 : ℝ) / (quadScale : ℝ) → Goal
  | 0, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by
      simp [verifyQuadStream] at h
  | fuel + 1, st, u0, u1, v0, v1, d0, d1, st', h, hu0, hu1, hv0, hv1, hd0, hd1 => by
      unfold verifyQuadStream at h
      by_cases ht0 : Nat.beq (Nat.land st 7) 0 = true
      · simp only [ht0, ↓reduceIte] at h
        by_cases hm : Nat.beq (Nat.mod (u0 + u1) 2) 0 = true
        · simp only [hm, ↓reduceIte] at h
          cases hL : verifyQuadStream leafFn fuel (Nat.shiftRight st 3)
              u0 ((u0 + u1) / 2) v0 v1 d0 d1 with
          | none => rw [hL] at h; simp at h
          | some st2 =>
            rw [hL] at h
            rcases le_total u ((((u0 + u1) / 2 : ℕ) : ℝ) / (quadScale : ℝ)) with hle | hge
            · exact verifyQuadStream_sound hleaf fuel _ _ _ _ _ _ _ _ hL hu0 hle hv0 hv1 hd0 hd1
            · exact verifyQuadStream_sound hleaf fuel _ _ _ _ _ _ _ _ h hge hu1 hv0 hv1 hd0 hd1
        · simp [Bool.eq_false_iff.mpr hm] at h
      · simp only [Bool.eq_false_iff.mpr ht0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases ht1 : Nat.beq (Nat.land st 7) 1 = true
        · simp only [ht1, ↓reduceIte] at h
          by_cases hm : Nat.beq (Nat.mod (v0 + v1) 2) 0 = true
          · simp only [hm, ↓reduceIte] at h
            cases hL : verifyQuadStream leafFn fuel (Nat.shiftRight st 3)
                u0 u1 v0 ((v0 + v1) / 2) d0 d1 with
            | none => rw [hL] at h; simp at h
            | some st2 =>
              rw [hL] at h
              rcases le_total v ((((v0 + v1) / 2 : ℕ) : ℝ) / (quadScale : ℝ)) with hle | hge
              · exact verifyQuadStream_sound hleaf fuel _ _ _ _ _ _ _ _ hL hu0 hu1 hv0 hle hd0 hd1
              · exact verifyQuadStream_sound hleaf fuel _ _ _ _ _ _ _ _ h hu0 hu1 hge hv1 hd0 hd1
          · simp [Bool.eq_false_iff.mpr hm] at h
        · simp only [Bool.eq_false_iff.mpr ht1, Bool.false_eq_true, ↓reduceIte] at h
          by_cases ht2 : Nat.beq (Nat.land st 7) 2 = true
          · simp only [ht2, ↓reduceIte] at h
            by_cases hm : Nat.beq (Nat.mod (d0 + d1) 2) 0 = true
            · simp only [hm, ↓reduceIte] at h
              cases hL : verifyQuadStream leafFn fuel (Nat.shiftRight st 3)
                  u0 u1 v0 v1 d0 ((d0 + d1) / 2) with
              | none => rw [hL] at h; simp at h
              | some st2 =>
                rw [hL] at h
                rcases le_total d ((((d0 + d1) / 2 : ℕ) : ℝ) / (quadScale : ℝ)) with hle | hge
                · exact verifyQuadStream_sound hleaf fuel _ _ _ _ _ _ _ _ hL hu0 hu1 hv0 hv1 hd0 hle
                · exact verifyQuadStream_sound hleaf fuel _ _ _ _ _ _ _ _ h hu0 hu1 hv0 hv1 hge hd1
            · simp [Bool.eq_false_iff.mpr hm] at h
          · simp only [Bool.eq_false_iff.mpr ht2, Bool.false_eq_true, ↓reduceIte] at h
            by_cases ht3 : Nat.beq (Nat.land st 7) 3 = true
            · simp only [ht3, ↓reduceIte] at h
              split_ifs at h with hok
              exact hleaf _ _ _ _ _ _ _ _ _ _ _ _ hok hu0 hu1 hv0 hv1 hd0 hd1
            · simp only [Bool.eq_false_iff.mpr ht3, Bool.false_eq_true, ↓reduceIte] at h
              by_cases ht4 : Nat.beq (Nat.land st 7) 4 = true
              · simp only [ht4, ↓reduceIte] at h
                split_ifs at h with hok
                exact hleaf _ _ _ _ _ _ _ _ _ _ _ _ hok hu0 hu1 hv0 hv1 hd0 hd1
              · simp only [Bool.eq_false_iff.mpr ht4, Bool.false_eq_true, ↓reduceIte] at h
                by_cases ht5 : Nat.beq (Nat.land st 7) 5 = true
                · simp only [ht5, ↓reduceIte] at h
                  split_ifs at h with hok
                  exact hleaf _ _ _ _ _ _ _ _ _ _ _ _ hok hu0 hu1 hv0 hv1 hd0 hd1
                · simp only [Bool.eq_false_iff.mpr ht5, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases ht6 : Nat.beq (Nat.land st 7) 6 = true
                  · simp only [ht6, ↓reduceIte] at h
                    split_ifs at h with hok
                    exact hleaf _ _ _ _ _ _ _ _ _ _ _ _ hok hu0 hu1 hv0 hv1 hd0 hd1
                  · rw [Bool.eq_false_iff.mpr ht6] at h; simp at h

end StreamSoundness

/-! ### Complex-Geometric, Binomial, and Operator Identities -/

section AlgebraicIdentities

/-- Radial-ray norm-squared identity in `ℂ` (exact algebraic form of the Law of Cosines). -/
private theorem norm_one_add_mul_sub_sq (a c : ℂ) (α : ℝ) :
    ‖((1 + α : ℝ) : ℂ) * a - c‖ ^ 2 =
      (1 + α) * ‖a - c‖ ^ 2 + α * ((1 + α) * ‖a‖ ^ 2 - ‖c‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Parallelogram identity on `ℂ`. -/
private theorem complex_parallelogram_sq (x y : ℂ) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- Midpoint-form parallelogram identity on `ℂ`:
`‖z - a‖ ^ 2 + ‖z - c‖ ^ 2 = 2 * ‖z - (a + c) / 2‖ ^ 2 + ‖a - c‖ ^ 2 / 2`. -/
private theorem complex_midpoint_parallelogram (z a c : ℂ) :
    ‖z - a‖ ^ 2 + ‖z - c‖ ^ 2 = 2 * ‖z - (a + c) / 2‖ ^ 2 + ‖a - c‖ ^ 2 / 2 := by
  have h := complex_parallelogram_sq (z - a) (z - c)
  have h1 : (z - a) + (z - c) = (2 : ℂ) * (z - (a + c) / 2) := by ring
  have h2 : (z - a) - (z - c) = c - a := by ring
  rw [h1, h2, norm_mul, Complex.norm_ofNat, mul_pow, norm_sub_rev c a] at h
  linarith

/-- Cubic binomial lower bound `(1 + x) ^ k ≥ 1 + k x + k(k-1)/2 x^2 + k(k-1)(k-2)/6 x^3`
for all `x ≥ 0` and `k : ℕ`. -/
private theorem one_add_pow_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
    ∀ k : ℕ, 1 + (k : ℝ) * x + ((k : ℝ) * ((k : ℝ) - 1) / 2) * x ^ 2 +
      ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6) * x ^ 3 ≤ (1 + x) ^ k
  | 0 => by simp
  | m + 1 => by
      have ih := one_add_pow_ge_cubic hx m
      have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + x)
      have hcoeff_nn : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 := by
        rcases m with _ | _ | n
        · norm_num
        · norm_num
        · push_cast
          exact div_nonneg
            (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
            (by norm_num)
      have hrem_nn : 0 ≤ ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6) * x ^ 4 :=
        mul_nonneg hcoeff_nn (by positivity)
      rw [pow_succ (1 + x) m, Nat.cast_add, Nat.cast_one]
      linarith [show (1 + (m : ℝ) * x + ((m : ℝ) * ((m : ℝ) - 1) / 2) * x ^ 2 +
          ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6) * x ^ 3) * (1 + x) =
        (1 + ((m : ℝ) + 1) * x + ((((m : ℝ) + 1) * (((m : ℝ) + 1) - 1)) / 2) * x ^ 2 +
          ((((m : ℝ) + 1) * (((m : ℝ) + 1) - 1) * (((m : ℝ) + 1) - 2)) / 6) * x ^ 3) +
          ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6) * x ^ 4 by ring]

/-- For `k ≥ 3`, `0 < ρ < 1`, and `u = k * (1 - ρ) / ρ`, `ρ ^ k ≤ 27 / (3 + u) ^ 3`. -/
private theorem pow_le_twentySeven_div_cube {k : ℕ} {ρ : ℝ}
    (hk : 3 ≤ k) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ρ ^ k ≤ 27 / (3 + (k : ℝ) * (1 - ρ) / ρ) ^ 3 := by
  set u : ℝ := (k : ℝ) * (1 - ρ) / ρ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have hρ_inv : ρ⁻¹ = 1 + u / (k : ℝ) := by
    dsimp [u]; field_simp [hρ0.ne', hk_pos.ne']; ring
  have hbin := one_add_pow_ge_cubic (div_nonneg hu_nn hk_pos.le) k
  have hc2 : (1 : ℝ) / 3 ≤ ((k : ℝ) - 1) / (2 * (k : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hc3 : (1 : ℝ) / 27 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (k : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ((k : ℝ) - 3)]
  have hcube_le : (1 + u / 3) ^ 3 ≤ (1 + u / (k : ℝ)) ^ k := by
    have h1 : (1 + u / 3) ^ 3 = 1 + u + (1 / 3) * u ^ 2 + (1 / 27) * u ^ 3 := by ring
    have h2 : 1 + (k : ℝ) * (u / (k : ℝ)) +
        ((k : ℝ) * ((k : ℝ) - 1) / 2) * (u / (k : ℝ)) ^ 2 +
        ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6) * (u / (k : ℝ)) ^ 3 =
        1 + u + (((k : ℝ) - 1) / (2 * (k : ℝ))) * u ^ 2 +
          (((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (k : ℝ) ^ 2)) * u ^ 3 := by
      field_simp [hk_pos.ne']
    rw [h1]
    have hle2 : (1 / 3) * u ^ 2 ≤ (((k : ℝ) - 1) / (2 * (k : ℝ))) * u ^ 2 :=
      mul_le_mul_of_nonneg_right hc2 (sq_nonneg u)
    have hle3 : (1 / 27) * u ^ 3 ≤
        (((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (k : ℝ) ^ 2)) * u ^ 3 :=
      mul_le_mul_of_nonneg_right hc3 (by positivity)
    linarith
  have h3u_pos : 0 < 3 + u := by linarith
  have hrew : (1 + u / 3) ^ 3 = (3 + u) ^ 3 / 27 := by ring
  rw [hrew] at hcube_le
  have hinv_pow : (1 + u / (k : ℝ)) ^ k = (ρ ^ k)⁻¹ := by
    rw [← hρ_inv, inv_pow]
  rw [hinv_pow] at hcube_le
  have hρk_pos : 0 < ρ ^ k := pow_pos hρ0 k
  rw [le_div_iff₀ (pow_pos h3u_pos 3)]
  have hmul := (div_le_iff₀ (by norm_num : (0 : ℝ) < 27)).mp hcube_le
  have hprod : ρ ^ k * ((ρ ^ k)⁻¹ * 27) = 27 := by field_simp [hρk_pos.ne']
  nlinarith

/-- Trinomial power lower bound `(1 + t + t ^ 2) ^ k ≥ 1 + k t + k(k+1)/2 t^2 + k(k-1)(k+4)/6 t^3`
for all `t ≥ 0` and `k : ℕ`. -/
private theorem one_add_trinomial_pow_ge {t : ℝ} (ht : 0 ≤ t) :
    ∀ k : ℕ, 1 + (k : ℝ) * t + ((k : ℝ) * ((k : ℝ) + 1) / 2) * t ^ 2 +
      ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 4) / 6) * t ^ 3 ≤ (1 + t + t ^ 2) ^ k
  | 0 => by simp
  | m + 1 => by
      have ih := one_add_trinomial_pow_ge ht m
      have hmul := mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1 + t + t ^ 2)
      have hc_nn : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 4) / 6 := by
        rcases m with _ | n
        · norm_num
        · push_cast
          exact div_nonneg
            (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity))
            (by norm_num)
      have hrem4 : 0 ≤ ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 4) / 6 +
          (m : ℝ) * ((m : ℝ) + 1) / 2) * t ^ 4 :=
        mul_nonneg (by positivity) (by positivity)
      have hrem5 : 0 ≤ ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 4) / 6) * t ^ 5 :=
        mul_nonneg hc_nn (by positivity)
      rw [pow_succ (1 + t + t ^ 2) m, Nat.cast_add, Nat.cast_one]
      linarith [show (1 + (m : ℝ) * t + ((m : ℝ) * ((m : ℝ) + 1) / 2) * t ^ 2 +
          ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 4) / 6) * t ^ 3) * (1 + t + t ^ 2) =
        (1 + ((m : ℝ) + 1) * t + ((((m : ℝ) + 1) * (((m : ℝ) + 1) + 1)) / 2) * t ^ 2 +
          ((((m : ℝ) + 1) * (((m : ℝ) + 1) - 1) * (((m : ℝ) + 1) + 4)) / 6) * t ^ 3) +
          ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 4) / 6 +
            (m : ℝ) * ((m : ℝ) + 1) / 2) * t ^ 4 +
          ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 4) / 6) * t ^ 5 by ring]

/-- For `k ≥ 2` and `0 ≤ v ≤ k`, `(1 - v / k) ^ k ≤ 1 / (1 + v + v ^ 2 / 2 + v ^ 3 / 6)`. -/
private theorem one_sub_div_pow_le_inv_cubic {k : ℕ} {v : ℝ}
    (hk : 2 ≤ k) (hv0 : 0 ≤ v) (hvk : v ≤ (k : ℝ)) :
    (1 - v / (k : ℝ)) ^ k ≤ 1 / (1 + v + v ^ 2 / 2 + v ^ 3 / 6) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set t : ℝ := v / (k : ℝ)
  have ht0 : 0 ≤ t := div_nonneg hv0 hk_pos.le
  have ht1 : t ≤ 1 := (div_le_one hk_pos).mpr hvk
  have hprod1 : (1 - t) * (1 + t + t ^ 2) ≤ 1 := by
    have : (1 - t) * (1 + t + t ^ 2) = 1 - t ^ 3 := by ring
    rw [this]; nlinarith [pow_nonneg ht0 3]
  have hpow_prod : (1 - t) ^ k * (1 + t + t ^ 2) ^ k ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by positivity)) hprod1
  have htri := one_add_trinomial_pow_ge ht0 k
  have hpoly_le : 1 + v + v ^ 2 / 2 + v ^ 3 / 6 ≤ (1 + t + t ^ 2) ^ k := by
    have hv_eq : (k : ℝ) * t = v := mul_div_cancel₀ v hk_pos.ne'
    have hc2 : (1 : ℝ) / 2 ≤ ((k : ℝ) + 1) / (2 * (k : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hc3 : (1 : ℝ) / 6 ≤ ((k : ℝ) - 1) * ((k : ℝ) + 4) / (6 * (k : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have hrew : 1 + (k : ℝ) * t + ((k : ℝ) * ((k : ℝ) + 1) / 2) * t ^ 2 +
        ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 4) / 6) * t ^ 3 =
        1 + v + (((k : ℝ) + 1) / (2 * (k : ℝ))) * v ^ 2 +
          (((k : ℝ) - 1) * ((k : ℝ) + 4) / (6 * (k : ℝ) ^ 2)) * v ^ 3 := by
      dsimp [t]; field_simp [hk_pos.ne']
    rw [hrew] at htri
    have h2 : v ^ 2 / 2 ≤ (((k : ℝ) + 1) / (2 * (k : ℝ))) * v ^ 2 := by
      have := mul_le_mul_of_nonneg_right hc2 (sq_nonneg v); linarith
    have h3 : v ^ 3 / 6 ≤ (((k : ℝ) - 1) * ((k : ℝ) + 4) / (6 * (k : ℝ) ^ 2)) * v ^ 3 := by
      have := mul_le_mul_of_nonneg_right hc3 (by positivity : 0 ≤ v ^ 3); linarith
    linarith
  have hden_pos : 0 < 1 + v + v ^ 2 / 2 + v ^ 3 / 6 := by positivity
  rw [le_div_iff₀ hden_pos]
  calc (1 - t) ^ k * (1 + v + v ^ 2 / 2 + v ^ 3 / 6)
      ≤ (1 - t) ^ k * (1 + t + t ^ 2) ^ k :=
        mul_le_mul_of_nonneg_left hpoly_le (pow_nonneg (by linarith) k)
    _ ≤ 1 := hpow_prod

/-- Pairing bound for divided differences when `k ≥ 3`:
`(ρ / k) * ‖dividedDiff a c k‖ ≤ ρ ^ k * (1 + 1 / (1 + (2 / 3) * v)) / 2`. -/
private theorem dividedDiff_pairing_bound {a c : ℂ} {k : ℕ}
    (hk : 3 ≤ k) (hρ0 : 0 < ‖a‖) (hca : ‖c‖ ≤ ‖a‖) :
    (‖a‖ / (k : ℝ)) * ‖dividedDiff a c k‖ ≤
      ‖a‖ ^ k * (1 + 1 / (1 + (2 / 3) * ((k : ℝ) * (‖a‖ - ‖c‖) / ‖a‖))) / 2 := by
  set ρ : ℝ := ‖a‖
  set v : ℝ := (k : ℝ) * (ρ - ‖c‖) / ρ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hv_nn : 0 ≤ v := div_nonneg (mul_nonneg hk_pos.le (by linarith)) hρ0.le
  set x : ℝ := ‖c‖ / ρ
  have hx0 : 0 ≤ x := div_nonneg (norm_nonneg c) hρ0.le
  have hx1 : x ≤ 1 := (div_le_one hρ0).mpr hca
  have hxv : x = 1 - v / (k : ℝ) := by
    dsimp [x, v]; field_simp [hρ0.ne', hk_pos.ne']; ring
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm2 : 2 ≤ m := by omega
  have hdd_le : ‖dividedDiff a c (m + 1)‖ ≤ ρ ^ m * ∑ j ∈ Finset.range (m + 1), x ^ j := by
    unfold dividedDiff
    calc ‖∑ j ∈ Finset.range (m + 1), a ^ (m + 1 - 1 - j) * c ^ j‖
        ≤ ∑ j ∈ Finset.range (m + 1), ‖a ^ (m - j) * c ^ j‖ := by
          simpa using norm_sum_le (Finset.range (m + 1)) (fun j => a ^ (m - j) * c ^ j)
      _ = ∑ j ∈ Finset.range (m + 1), ρ ^ m * x ^ j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≤ m := by simp only [Finset.mem_range] at hj; omega
          rw [norm_mul, norm_pow, norm_pow]
          dsimp [x, ρ]
          rw [div_pow]
          have hpow_split : ‖a‖ ^ m = ‖a‖ ^ (m - j) * ‖a‖ ^ j := by
            rw [← pow_add, Nat.sub_add_cancel hjm]
          rw [hpow_split]
          have hpos_j : 0 < ‖a‖ ^ j := pow_pos hρ0 j
          field_simp [hpos_j.ne']
      _ = ρ ^ m * ∑ j ∈ Finset.range (m + 1), x ^ j := by
          rw [← Finset.mul_sum]
  have hpair : 2 * ∑ j ∈ Finset.range (m + 1), x ^ j ≤ ((m + 1 : ℕ) : ℝ) * (1 + x ^ m) := by
    have href := Finset.sum_range_reflect (fun j => x ^ j) (m + 1)
    have h2 : 2 * ∑ j ∈ Finset.range (m + 1), x ^ j =
        ∑ j ∈ Finset.range (m + 1), (x ^ j + x ^ (m - j)) := by
      rw [Finset.sum_add_distrib]
      have href' : ∑ j ∈ Finset.range (m + 1), x ^ (m - j) =
          ∑ j ∈ Finset.range (m + 1), x ^ j := by
        simpa using href
      linarith
    rw [h2]
    calc ∑ j ∈ Finset.range (m + 1), (x ^ j + x ^ (m - j))
        ≤ ∑ _j ∈ Finset.range (m + 1), (1 + x ^ m) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjm : j ≤ m := by simp only [Finset.mem_range] at hj; omega
          have hprod : 0 ≤ (1 - x ^ j) * (1 - x ^ (m - j)) :=
            mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hx0 hx1))
              (sub_nonneg.mpr (pow_le_one₀ hx0 hx1))
          have hexp : x ^ j * x ^ (m - j) = x ^ m := by
            rw [← pow_add, Nat.add_sub_of_le hjm]
          nlinarith
      _ = ((m + 1 : ℕ) : ℝ) * (1 + x ^ m) := by simp; ring
  have hxm_le : x ^ m ≤ 1 / (1 + (2 / 3) * v) := by
    have hprod1 : x * (1 + v / ((m + 1 : ℕ) : ℝ)) ≤ 1 := by
      rw [hxv]
      have : (1 - v / ((m + 1 : ℕ) : ℝ)) * (1 + v / ((m + 1 : ℕ) : ℝ)) =
          1 - (v / ((m + 1 : ℕ) : ℝ)) ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg (v / ((m + 1 : ℕ) : ℝ))]
    have hpow_m : x ^ m * (1 + v / ((m + 1 : ℕ) : ℝ)) ^ m ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg hx0 (by positivity)) hprod1
    have hbin_m := one_add_pow_ge_cubic (div_nonneg hv_nn hk_pos.le) m
    have hlin_m : 1 + (2 / 3) * v ≤ (1 + v / ((m + 1 : ℕ) : ℝ)) ^ m := by
      have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have hratio : (2 : ℝ) / 3 ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hk_pos]
        push_cast; linarith
      have ht1 : (2 / 3) * v ≤ (m : ℝ) * (v / ((m + 1 : ℕ) : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hratio hv_nn
        calc (2 / 3) * v ≤ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * v := this
          _ = (m : ℝ) * (v / ((m + 1 : ℕ) : ℝ)) := by ring
      have hc2_nn : 0 ≤ ((m : ℝ) * ((m : ℝ) - 1) / 2) * (v / ((m + 1 : ℕ) : ℝ)) ^ 2 :=
        mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num))
          (sq_nonneg _)
      have hc3_nn : 0 ≤
          ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6) * (v / ((m + 1 : ℕ) : ℝ)) ^ 3 :=
        mul_nonneg
          (div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
            (by norm_num))
          (by positivity)
      linarith
    rw [le_div_iff₀ (by positivity)]
    calc x ^ m * (1 + (2 / 3) * v)
        ≤ x ^ m * (1 + v / ((m + 1 : ℕ) : ℝ)) ^ m :=
          mul_le_mul_of_nonneg_left hlin_m (pow_nonneg hx0 m)
      _ ≤ 1 := hpow_m
  have hsum_le : (1 / ((m + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range (m + 1), x ^ j ≤
      (1 + 1 / (1 + (2 / 3) * v)) / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hk_pos (by norm_num)]
    nlinarith
  calc (ρ / ((m + 1 : ℕ) : ℝ)) * ‖dividedDiff a c (m + 1)‖
      ≤ (ρ / ((m + 1 : ℕ) : ℝ)) * (ρ ^ m * ∑ j ∈ Finset.range (m + 1), x ^ j) :=
        mul_le_mul_of_nonneg_left hdd_le (div_nonneg hρ0.le hk_pos.le)
    _ = ρ ^ (m + 1) * ((1 / ((m + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range (m + 1), x ^ j) := by
        rw [pow_succ]; ring
    _ ≤ ρ ^ (m + 1) * ((1 + 1 / (1 + (2 / 3) * v)) / 2) :=
        mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hρ0.le (m + 1))
    _ = ρ ^ (m + 1) * (1 + 1 / (1 + (2 / 3) * v)) / 2 := by ring

end AlgebraicIdentities

/-! ### Quadratic Operator and Resolvent Probe Identities -/

section OperatorProbes

private theorem quadratic_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (a c : ℂ) :
    (A - c • (1 : E →L[ℂ] E)) * (A - a • (1 : E →L[ℂ] E)) =
      (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) := by
  ext x
  simp only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul,
    smul_sub, smul_smul, mul_comm c a]
  abel

private theorem pow_eq_smul_one_add_dividedDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {A : E →L[ℂ] E} {a c : ℂ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0) (n : ℕ) :
    A ^ n = c ^ n • (1 : E →L[ℂ] E) + dividedDiff a c n • (A - c • (1 : E →L[ℂ] E)) := by
  have hmul : A * (A - c • (1 : E →L[ℂ] E)) = a • (A - c • (1 : E →L[ℂ] E)) := by
    have h1 : A * (A - c • (1 : E →L[ℂ] E)) - a • (A - c • (1 : E →L[ℂ] E)) = 0 := by
      simpa [sub_mul, smul_mul_assoc, one_mul] using hfac
    exact sub_eq_zero.mp h1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, mul_add, mul_smul_comm, mul_one, mul_smul_comm, hmul, smul_smul,
      dividedDiff_succ, add_smul, pow_succ']
    have hA : c ^ n • A = (c * c ^ n) • (1 : E →L[ℂ] E) + c ^ n • (A - c • (1 : E →L[ℂ] E)) := by
      rw [smul_sub, smul_smul, mul_comm c (c ^ n), add_sub_cancel]
    rw [hA, mul_comm (dividedDiff a c n) a]
    abel

private theorem sub_smul_eq_resolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a c z : ℂ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0)
    (hz : z ∈ resolventSet ℂ A) :
    A - c • (1 : E →L[ℂ] E) =
      ((z - a) * (z - c)) • resolvent A z - (z - a) • (1 : E →L[ℂ] E) := by
  have hident :
      (algebraMap ℂ (E →L[ℂ] E) z - A) * (A - c • (1 : E →L[ℂ] E)) =
        ((z - a) * (z - c)) • (1 : E →L[ℂ] E) -
          (z - a) • (algebraMap ℂ (E →L[ℂ] E) z - A) := by
    have h1 : algebraMap ℂ (E →L[ℂ] E) z - A =
        (z - a) • (1 : E →L[ℂ] E) - (A - a • (1 : E →L[ℂ] E)) := by
      rw [Algebra.algebraMap_eq_smul_one, sub_smul]
      abel
    rw [h1, sub_mul, hfac, sub_zero, smul_mul_assoc, one_mul, ← h1,
      Algebra.algebraMap_eq_smul_one, mul_smul, smul_sub, smul_sub, sub_smul z c, smul_sub]
    abel
  have hmul := congrArg (resolvent A z * ·) hident
  rw [← mul_assoc, TruthMines.Core.resolvent_mul_eq_one hz, one_mul, mul_sub, mul_smul_comm,
    mul_one, mul_smul_comm, TruthMines.Core.resolvent_mul_eq_one hz] at hmul
  exact hmul

private theorem dividedDiff_sub_mul (a c : ℂ) :
    ∀ n : ℕ, (a - c) * dividedDiff a c n = a ^ n - c ^ n
  | 0 => by simp
  | m + 1 => by
      rw [dividedDiff_succ]
      calc (a - c) * (a * dividedDiff a c m + c ^ m)
          = a * ((a - c) * dividedDiff a c m) + (a - c) * c ^ m := by ring
        _ = a * (a ^ m - c ^ m) + (a - c) * c ^ m := by rw [dividedDiff_sub_mul a c m]
        _ = a ^ (m + 1) - c ^ (m + 1) := by rw [pow_succ', pow_succ']; ring

/-- Two-ray spectral projection identity:
`(a - c) • A ^ n = a ^ n • (A - c • 1) - c ^ n • (A - a • 1)`. -/
private theorem sub_smul_pow_eq_two_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a c : ℂ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0) (n : ℕ) :
    (a - c) • A ^ n =
      a ^ n • (A - c • (1 : E →L[ℂ] E)) - c ^ n • (A - a • (1 : E →L[ℂ] E)) := by
  rw [pow_eq_smul_one_add_dividedDiff hfac n, smul_add, smul_smul, smul_smul,
    dividedDiff_sub_mul a c n]
  ext x
  simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self, smul_sub, sub_smul, mul_smul]
  module

/-- Symmetrized midpoint power identity:
`A ^ n = ((a ^ n + c ^ n) / 2) • 1 + dividedDiff a c n • (A - ((a + c) / 2) • 1)`. -/
private theorem pow_eq_midpoint_add_dividedDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {A : E →L[ℂ] E} {a c : ℂ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0) (n : ℕ) :
    A ^ n = ((a ^ n + c ^ n) / 2) • (1 : E →L[ℂ] E) +
      dividedDiff a c n • (A - ((a + c) / 2) • (1 : E →L[ℂ] E)) := by
  have hfac_sw : (A - c • (1 : E →L[ℂ] E)) * (A - a • (1 : E →L[ℂ] E)) = 0 := by
    rw [quadratic_comm, hfac]
  have h1 := pow_eq_smul_one_add_dividedDiff hfac n
  have h2 := pow_eq_smul_one_add_dividedDiff hfac_sw n
  have hdd_symm : dividedDiff c a n = dividedDiff a c n := by
    unfold dividedDiff
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n - 1 := by
      rcases n with _ | m
      · simp at hj
      · simp only [Finset.mem_range] at hj; omega
    have hsub : n - 1 - (n - 1 - j) = j := by omega
    rw [hsub, mul_comm]
  rw [hdd_symm] at h2
  ext x
  have hx1 := congrArg (fun (L : E →L[ℂ] E) => L x) h1
  have hx2 := congrArg (fun (L : E →L[ℂ] E) => L x) h2
  simp only [add_apply, smul_apply, sub_apply, one_apply_eq_self] at hx1 hx2 ⊢
  calc (A ^ n) x = ((2 : ℂ)⁻¹ : ℂ) • ((A ^ n) x + (A ^ n) x) := by
        rw [← two_smul ℂ ((A ^ n) x), smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    _ = ((2 : ℂ)⁻¹ : ℂ) • ((c ^ n • x + dividedDiff a c n • (A x - c • x)) +
          (a ^ n • x + dividedDiff a c n • (A x - a • x))) := by
        rw [← hx1, ← hx2]
    _ = ((a ^ n + c ^ n) / 2) • x +
          dividedDiff a c n • (A x - ((a + c) / 2) • x) := by
        simp only [div_eq_inv_mul, smul_add, smul_sub, smul_smul]
        module

/-- Symmetrized midpoint resolvent identity:
`A - ((a + c) / 2) • 1 = ((z - a) * (z - c)) • resolvent A z - (z - (a + c) / 2) • 1`. -/
private theorem sub_midpoint_eq_resolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a c z : ℂ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0)
    (hz : z ∈ resolventSet ℂ A) :
    A - ((a + c) / 2) • (1 : E →L[ℂ] E) =
      ((z - a) * (z - c)) • resolvent A z - (z - (a + c) / 2) • (1 : E →L[ℂ] E) := by
  have hfac_sw : (A - c • (1 : E →L[ℂ] E)) * (A - a • (1 : E →L[ℂ] E)) = 0 := by
    rw [quadratic_comm, hfac]
  have h1 := sub_smul_eq_resolvent hfac hz
  have h2 := sub_smul_eq_resolvent hfac_sw hz
  rw [mul_comm (z - c) (z - a)] at h2
  ext x
  have hx1 := congrArg (fun (L : E →L[ℂ] E) => L x) h1
  have hx2 := congrArg (fun (L : E →L[ℂ] E) => L x) h2
  simp only [sub_apply, smul_apply, one_apply_eq_self] at hx1 hx2 ⊢
  have havg : A x - ((a + c) / 2) • x = ((2 : ℂ)⁻¹ : ℂ) • ((A x - c • x) + (A x - a • x)) := by
    simp only [div_eq_inv_mul, smul_add, smul_sub, smul_smul]
    module
  rw [havg, hx1, hx2]
  simp only [div_eq_inv_mul, smul_add, smul_sub, smul_smul]
  module

/-- Scaled Probe 1 (radial-`a` ray): for `z = (1 + (u + σ) / k) * a` with `σ > 0`,
`(k / ρ) * (‖A - c • 1‖ / K) ≤ (u + σ) * (((k / ρ) * ‖z - c‖) / σ + 1)` and
`((k / ρ) * ‖z - c‖) ^ 2 = (1 + (u + σ) / k) * d ^ 2 + (u + σ) * (2 * v - v ^ 2 / k + u + σ)`. -/
private theorem radial_a_probe_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a c : ℂ} {K : ℝ} {k : ℕ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K)
    (hρpos : 0 < ‖a‖) (ha1 : ‖a‖ < 1) (hk : 2 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    let ρ := ‖a‖
    let u := (k : ℝ) * (1 - ρ) / ρ
    let v := (k : ℝ) * (ρ - ‖c‖) / ρ
    let d := (k : ℝ) * ‖a - c‖ / ρ
    ∃ zcScaled : ℝ, 0 ≤ zcScaled ∧
      zcScaled ^ 2 = (1 + (u + σ) / (k : ℝ)) * d ^ 2 +
        (u + σ) * (2 * v - v ^ 2 / (k : ℝ) + u + σ) ∧
      ((k : ℝ) / ρ) * (‖A - c • (1 : E →L[ℂ] E)‖ / K) ≤ (u + σ) * (zcScaled / σ + 1) := by
  have hKpos : 0 < K := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set ρ : ℝ := ‖a‖
  set u : ℝ := (k : ℝ) * (1 - ρ) / ρ
  set v : ℝ := (k : ℝ) * (ρ - ‖c‖) / ρ
  set d : ℝ := (k : ℝ) * ‖a - c‖ / ρ
  have hu_pos : 0 < u := div_pos (mul_pos hk_pos (by linarith)) hρpos
  set α : ℝ := (u + σ) / (k : ℝ)
  have hα_pos : 0 < α := div_pos (by linarith) hk_pos
  set s : ℝ := ρ * σ / (k : ℝ)
  have hs_pos : 0 < s := div_pos (mul_pos hρpos hσ) hk_pos
  have h1α_ρ : (1 + α) * ρ = 1 + s := by
    dsimp [α, u, s]; field_simp [hρpos.ne', hk_pos.ne']; ring
  let z : ℂ := ((1 + α : ℝ) : ℂ) * a
  have hz_norm : ‖z‖ = 1 + s := by
    dsimp [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), h1α_ρ]
  have hz1 : 1 < ‖z‖ := by rw [hz_norm]; linarith
  have hza_norm : ‖z - a‖ = (ρ / (k : ℝ)) * (u + σ) := by
    have hza : z - a = (α : ℂ) * a := by dsimp [z]; push_cast; ring
    rw [hza, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
    dsimp [α, ρ]; ring
  obtain ⟨hres, hbound⟩ := hA z hz1
  rw [hz_norm, add_sub_cancel_left] at hbound
  have hres_le : ‖resolvent A z‖ ≤ K / s := (le_div_iff₀ hs_pos).mpr (by linarith)
  have hid1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  set zcScaled : ℝ := ((k : ℝ) / ρ) * ‖z - c‖
  refine ⟨zcScaled, by positivity, ?_, ?_⟩
  · have hcos := norm_one_add_mul_sub_sq a c α
    have hc_eq : ‖c‖ = ρ * (1 - v / (k : ℝ)) := by
      dsimp [v]; field_simp [hρpos.ne', hk_pos.ne']; ring
    have hd_eq : ‖a - c‖ = (ρ / (k : ℝ)) * d := by
      dsimp [d]; field_simp [hρpos.ne', hk_pos.ne']
    dsimp [zcScaled, z]
    calc (((k : ℝ) / ρ) * ‖((1 + α : ℝ) : ℂ) * a - c‖) ^ 2
        = ((k : ℝ) / ρ) ^ 2 * ‖((1 + α : ℝ) : ℂ) * a - c‖ ^ 2 := by ring
      _ = ((k : ℝ) / ρ) ^ 2 * ((1 + α) * ‖a - c‖ ^ 2 + α * ((1 + α) * ρ ^ 2 - ‖c‖ ^ 2)) := by
          rw [hcos]
      _ = (1 + (u + σ) / (k : ℝ)) * d ^ 2 +
            (u + σ) * (2 * v - v ^ 2 / (k : ℝ) + u + σ) := by
          rw [hc_eq, hd_eq]; dsimp [α]
          field_simp [hρpos.ne', hk_pos.ne']
          ring
  · have hnorm : ‖A - c • (1 : E →L[ℂ] E)‖ ≤
        ‖z - a‖ * ‖z - c‖ * (K / s) + ‖z - a‖ * K := by
      rw [sub_smul_eq_resolvent hfac hres]
      calc ‖((z - a) * (z - c)) • resolvent A z - (z - a) • (1 : E →L[ℂ] E)‖
          ≤ ‖((z - a) * (z - c)) • resolvent A z‖ + ‖(z - a) • (1 : E →L[ℂ] E)‖ :=
            norm_sub_le _ _
        _ = ‖z - a‖ * ‖z - c‖ * ‖resolvent A z‖ + ‖z - a‖ * ‖(1 : E →L[ℂ] E)‖ := by
            rw [norm_smul, norm_mul, norm_smul]
        _ ≤ ‖z - a‖ * ‖z - c‖ * (K / s) + ‖z - a‖ * 1 := by
            have h1 := mul_le_mul_of_nonneg_left hres_le
              (mul_nonneg (norm_nonneg (z - a)) (norm_nonneg (z - c)))
            have h2 := mul_le_mul_of_nonneg_left hid1 (norm_nonneg (z - a))
            linarith
        _ ≤ ‖z - a‖ * ‖z - c‖ * (K / s) + ‖z - a‖ * K := by
            nlinarith [norm_nonneg (z - a)]
    have hzc_eq : ‖z - c‖ = (ρ / (k : ℝ)) * zcScaled := by
      dsimp [zcScaled]; field_simp [hρpos.ne', hk_pos.ne']
    have hrhs_eq : ((k : ℝ) / ρ) * ((‖z - a‖ * ‖z - c‖ * (K / s) + ‖z - a‖ * K) / K) =
        (u + σ) * (zcScaled / σ + 1) := by
      rw [hza_norm, hzc_eq]; dsimp [s]
      field_simp [hρpos.ne', hk_pos.ne', hKpos.ne', hσ.ne']
    calc ((k : ℝ) / ρ) * (‖A - c • (1 : E →L[ℂ] E)‖ / K)
        ≤ ((k : ℝ) / ρ) * ((‖z - a‖ * ‖z - c‖ * (K / s) + ‖z - a‖ * K) / K) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnorm hKpos.le) (by positivity)
      _ = (u + σ) * (zcScaled / σ + 1) := hrhs_eq

/-- Scaled Probe 2 (radial-`c` ray when `v < k`): for `z₂ = (1 + (u + v + σ₂) / (k - v)) * c`,
`(k / ρ) * (‖A - a • 1‖ / K) ≤ (u + v + σ₂) * (zaScaled / σ₂ + 1)` with
`zaScaled ^ 2 ≤ (1 + β) * d ^ 2 + (k * β) * (u + σ₂ - v)` where `β = (u + v + σ₂) / (k - v)`. -/
private theorem radial_c_probe_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a c : ℂ} {K : ℝ} {k : ℕ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K)
    (hca : ‖c‖ ≤ ‖a‖) (hρpos : 0 < ‖a‖) (ha1 : ‖a‖ < 1) (hk : 2 ≤ k)
    (hvk : (k : ℝ) * (‖a‖ - ‖c‖) / ‖a‖ < (k : ℝ)) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) :
    let ρ := ‖a‖
    let u := (k : ℝ) * (1 - ρ) / ρ
    let v := (k : ℝ) * (ρ - ‖c‖) / ρ
    let d := (k : ℝ) * ‖a - c‖ / ρ
    let β := (u + v + σ₂) / ((k : ℝ) - v)
    ∃ zaScaled : ℝ, 0 ≤ zaScaled ∧
      zaScaled ^ 2 ≤ (1 + β) * d ^ 2 + ((k : ℝ) * β) * (u + σ₂ - v) ∧
      ((k : ℝ) / ρ) * (‖A - a • (1 : E →L[ℂ] E)‖ / K) ≤ (u + v + σ₂) * (zaScaled / σ₂ + 1) := by
  have hKpos : 0 < K := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set ρ : ℝ := ‖a‖
  set u : ℝ := (k : ℝ) * (1 - ρ) / ρ
  set v : ℝ := (k : ℝ) * (ρ - ‖c‖) / ρ
  set d : ℝ := (k : ℝ) * ‖a - c‖ / ρ
  have hu_pos : 0 < u := div_pos (mul_pos hk_pos (by linarith)) hρpos
  have hv_nn : 0 ≤ v := div_nonneg (mul_nonneg hk_pos.le (by linarith)) hρpos.le
  have hkv_pos : 0 < (k : ℝ) - v := by linarith
  have hc_eq : ‖c‖ = ρ * ((k : ℝ) - v) / (k : ℝ) := by
    dsimp [v]; field_simp [hρpos.ne', hk_pos.ne']; ring
  set β : ℝ := (u + v + σ₂) / ((k : ℝ) - v)
  have hβ_pos : 0 < β := div_pos (by linarith) hkv_pos
  set s₂ : ℝ := ρ * σ₂ / (k : ℝ)
  have hs₂_pos : 0 < s₂ := div_pos (mul_pos hρpos hσ₂) hk_pos
  have hc_pos : 0 < ‖c‖ := by rw [hc_eq]; positivity
  have hkv_eq : (k : ℝ) - v = (k : ℝ) * ‖c‖ / ρ := by
    dsimp [v]; field_simp [hρpos.ne']; ring
  have h1β_c : (1 + β) * ‖c‖ = 1 + s₂ := by
    dsimp [β]
    rw [hkv_eq]
    dsimp [u, v, s₂]
    field_simp [hρpos.ne', hk_pos.ne', hc_pos.ne']; ring
  let z₂ : ℂ := ((1 + β : ℝ) : ℂ) * c
  have hz₂_norm : ‖z₂‖ = 1 + s₂ := by
    dsimp [z₂]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), h1β_c]
  have hz₂1 : 1 < ‖z₂‖ := by rw [hz₂_norm]; linarith
  have hzc_norm : ‖z₂ - c‖ = (ρ / (k : ℝ)) * (u + v + σ₂) := by
    have hzc : z₂ - c = (β : ℂ) * c := by dsimp [z₂]; push_cast; ring
    rw [hzc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ_pos.le]
    dsimp [β]
    rw [hkv_eq]
    field_simp [hρpos.ne', hk_pos.ne', hc_pos.ne']
  obtain ⟨hres, hbound⟩ := hA z₂ hz₂1
  rw [hz₂_norm, add_sub_cancel_left] at hbound
  have hres_le : ‖resolvent A z₂‖ ≤ K / s₂ := (le_div_iff₀ hs₂_pos).mpr (by linarith)
  have hid1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hfac_sw : (A - c • (1 : E →L[ℂ] E)) * (A - a • (1 : E →L[ℂ] E)) = 0 := by
    rw [quadratic_comm, hfac]
  set zaScaled : ℝ := ((k : ℝ) / ρ) * ‖z₂ - a‖
  refine ⟨zaScaled, by positivity, ?_, ?_⟩
  · have hcos := norm_one_add_mul_sub_sq c a β
    rw [norm_sub_rev c a] at hcos
    have hd_eq : ‖a - c‖ = (ρ / (k : ℝ)) * d := by
      dsimp [d]; field_simp [hρpos.ne', hk_pos.ne']
    have hdiff_c : (1 + β) * ‖c‖ ^ 2 - ρ ^ 2 =
        (ρ ^ 2 / (k : ℝ)) * (u + σ₂ - v - (u + σ₂) * v / (k : ℝ)) := by
      have hmul_c : (1 + β) * ‖c‖ ^ 2 = (1 + s₂) * ‖c‖ := by
        calc (1 + β) * ‖c‖ ^ 2 = ((1 + β) * ‖c‖) * ‖c‖ := by ring
          _ = (1 + s₂) * ‖c‖ := by rw [h1β_c]
      rw [hmul_c, hc_eq]
      dsimp [s₂, u]
      field_simp [hρpos.ne', hk_pos.ne']
      ring
    have hdiff_le : (1 + β) * ‖c‖ ^ 2 - ρ ^ 2 ≤ (ρ ^ 2 / (k : ℝ)) * (u + σ₂ - v) := by
      rw [hdiff_c]
      have hnn : 0 ≤ (ρ ^ 2 / (k : ℝ)) * ((u + σ₂) * v / (k : ℝ)) := by positivity
      linarith
    have heq_sq : zaScaled ^ 2 =
        ((k : ℝ) / ρ) ^ 2 * ((1 + β) * ‖a - c‖ ^ 2 + β * ((1 + β) * ‖c‖ ^ 2 - ρ ^ 2)) := by
      dsimp [zaScaled, z₂, ρ]
      rw [mul_pow, hcos]
    have hmul_le : ((k : ℝ) / ρ) ^ 2 * (β * ((1 + β) * ‖c‖ ^ 2 - ρ ^ 2)) ≤
        ((k : ℝ) * β) * (u + σ₂ - v) := by
      calc ((k : ℝ) / ρ) ^ 2 * (β * ((1 + β) * ‖c‖ ^ 2 - ρ ^ 2))
          ≤ ((k : ℝ) / ρ) ^ 2 * (β * ((ρ ^ 2 / (k : ℝ)) * (u + σ₂ - v))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_le hβ_pos.le) (by positivity)
        _ = ((k : ℝ) * β) * (u + σ₂ - v) := by field_simp [hρpos.ne', hk_pos.ne']
    have hterm1 : ((k : ℝ) / ρ) ^ 2 * ((1 + β) * ‖a - c‖ ^ 2) = (1 + β) * d ^ 2 := by
      rw [hd_eq]; field_simp [hρpos.ne', hk_pos.ne']
    linarith
  · have hnorm : ‖A - a • (1 : E →L[ℂ] E)‖ ≤
        ‖z₂ - c‖ * ‖z₂ - a‖ * (K / s₂) + ‖z₂ - c‖ * K := by
      rw [sub_smul_eq_resolvent hfac_sw hres]
      calc ‖((z₂ - c) * (z₂ - a)) • resolvent A z₂ - (z₂ - c) • (1 : E →L[ℂ] E)‖
          ≤ ‖((z₂ - c) * (z₂ - a)) • resolvent A z₂‖ + ‖(z₂ - c) • (1 : E →L[ℂ] E)‖ :=
            norm_sub_le _ _
        _ = ‖z₂ - c‖ * ‖z₂ - a‖ * ‖resolvent A z₂‖ + ‖z₂ - c‖ * ‖(1 : E →L[ℂ] E)‖ := by
            rw [norm_smul, norm_mul, norm_smul]
        _ ≤ ‖z₂ - c‖ * ‖z₂ - a‖ * (K / s₂) + ‖z₂ - c‖ * 1 := by
            have h1 := mul_le_mul_of_nonneg_left hres_le
              (mul_nonneg (norm_nonneg (z₂ - c)) (norm_nonneg (z₂ - a)))
            have h2 := mul_le_mul_of_nonneg_left hid1 (norm_nonneg (z₂ - c))
            linarith
        _ ≤ ‖z₂ - c‖ * ‖z₂ - a‖ * (K / s₂) + ‖z₂ - c‖ * K := by
            nlinarith [norm_nonneg (z₂ - c)]
    have hza_eq : ‖z₂ - a‖ = (ρ / (k : ℝ)) * zaScaled := by
      dsimp [zaScaled]; field_simp [hρpos.ne', hk_pos.ne']
    have hrhs_eq : ((k : ℝ) / ρ) * ((‖z₂ - c‖ * ‖z₂ - a‖ * (K / s₂) + ‖z₂ - c‖ * K) / K) =
        (u + v + σ₂) * (zaScaled / σ₂ + 1) := by
      rw [hzc_norm, hza_eq]; dsimp [s₂]
      field_simp [hρpos.ne', hk_pos.ne', hKpos.ne', hσ₂.ne']
    calc ((k : ℝ) / ρ) * (‖A - a • (1 : E →L[ℂ] E)‖ / K)
        ≤ ((k : ℝ) / ρ) * ((‖z₂ - c‖ * ‖z₂ - a‖ * (K / s₂) + ‖z₂ - c‖ * K) / K) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnorm hKpos.le) (by positivity)
      _ = (u + v + σ₂) * (zaScaled / σ₂ + 1) := hrhs_eq

/-- Scaled Probe 3 (midpoint ray when `‖(a + c) / 2‖ > 0`):
`(‖(a + c) / 2‖ / ρ) ^ 2 = (1 + (1 - v / k) ^ 2) / 2 - d ^ 2 / (4 * k ^ 2)`,
`k * (1 - (‖(a + c) / 2‖ / ρ) ^ 2) = v - v ^ 2 / (2 * k) + d ^ 2 / (4 * k)`, and for any `σₘ > 0`,
`(k / ρ) * (‖A - ((a + c) / 2) • 1‖ / K) ≤ (hm ^ 2 + d ^ 2 / 4) / σₘ + hm`
where `hm = u + k * (1 - ‖(a + c) / 2‖ / ρ) + σₘ`. -/
private theorem midpoint_probe_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a c : ℂ} {K : ℝ} {k : ℕ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K)
    (hca : ‖c‖ ≤ ‖a‖) (hρpos : 0 < ‖a‖) (ha1 : ‖a‖ < 1) (hk : 2 ≤ k)
    (hm_pos : 0 < ‖(a + c) / 2‖) {σₘ : ℝ} (hσₘ : 0 < σₘ) :
    let ρ := ‖a‖
    let m := (a + c) / 2
    let u := (k : ℝ) * (1 - ρ) / ρ
    let v := (k : ℝ) * (ρ - ‖c‖) / ρ
    let d := (k : ℝ) * ‖a - c‖ / ρ
    let hm := u + (k : ℝ) * (1 - ‖m‖ / ρ) + σₘ
    (‖m‖ / ρ) ^ 2 = (1 + (1 - v / (k : ℝ)) ^ 2) / 2 - d ^ 2 / (4 * (k : ℝ) ^ 2) ∧
    (k : ℝ) * (1 - (‖m‖ / ρ) ^ 2) = v - v ^ 2 / (2 * (k : ℝ)) + d ^ 2 / (4 * (k : ℝ)) ∧
    ((k : ℝ) / ρ) * (‖A - m • (1 : E →L[ℂ] E)‖ / K) ≤ (hm ^ 2 + d ^ 2 / 4) / σₘ + hm := by
  have hKpos : 0 < K := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set ρ : ℝ := ‖a‖
  set m : ℂ := (a + c) / 2
  set u : ℝ := (k : ℝ) * (1 - ρ) / ρ
  set v : ℝ := (k : ℝ) * (ρ - ‖c‖) / ρ
  set d : ℝ := (k : ℝ) * ‖a - c‖ / ρ
  set hm : ℝ := u + (k : ℝ) * (1 - ‖m‖ / ρ) + σₘ
  have hc_eq : ‖c‖ = ρ * (1 - v / (k : ℝ)) := by
    dsimp [v]; field_simp [hρpos.ne', hk_pos.ne']; ring
  have hd_eq : ‖a - c‖ = (ρ / (k : ℝ)) * d := by
    dsimp [d]; field_simp [hρpos.ne', hk_pos.ne']
  have hmsq : (‖m‖ / ρ) ^ 2 = (1 + (1 - v / (k : ℝ)) ^ 2) / 2 - d ^ 2 / (4 * (k : ℝ) ^ 2) := by
    have hpar := complex_parallelogram_sq a c
    have hm2 : a + c = (2 : ℂ) * m := by dsimp [m]; ring
    change ‖a + c‖ ^ 2 + ‖a - c‖ ^ 2 = 2 * (ρ ^ 2 + ‖c‖ ^ 2) at hpar
    rw [hm2, norm_mul, Complex.norm_ofNat, mul_pow, hc_eq, hd_eq] at hpar
    have h4m : 4 * ‖m‖ ^ 2 = 2 * (ρ ^ 2 + (ρ * (1 - v / (k : ℝ))) ^ 2) - (ρ / (k : ℝ) * d) ^ 2 := by
      linarith
    have hdiv : (‖m‖ / ρ) ^ 2 = 4 * ‖m‖ ^ 2 / (4 * ρ ^ 2) := by
      field_simp [hρpos.ne']
    rw [hdiv, h4m]
    field_simp [hρpos.ne', hk_pos.ne']
    ring
  have hm_gap : (k : ℝ) * (1 - (‖m‖ / ρ) ^ 2) =
      v - v ^ 2 / (2 * (k : ℝ)) + d ^ 2 / (4 * (k : ℝ)) := by
    rw [hmsq]
    field_simp [hk_pos.ne']
    ring
  refine ⟨hmsq, hm_gap, ?_⟩
  have hm_le_ρ : ‖m‖ ≤ ρ := by
    dsimp [m]
    rw [norm_div, Complex.norm_ofNat]
    linarith [norm_add_le a c]
  have hm_div_le1 : ‖m‖ / ρ ≤ 1 := (div_le_one hρpos).mpr hm_le_ρ
  have hu_pos : 0 < u := div_pos (mul_pos hk_pos (by linarith)) hρpos
  have hhm_pos : 0 < hm := by
    dsimp [hm]
    have : 0 ≤ (k : ℝ) * (1 - ‖m‖ / ρ) := mul_nonneg hk_pos.le (by linarith)
    linarith
  set sm : ℝ := ρ * σₘ / (k : ℝ)
  have hsm_pos : 0 < sm := div_pos (mul_pos hρpos hσₘ) hk_pos
  set γ : ℝ := (1 + sm - ‖m‖) / ‖m‖
  have hγ_pos : 0 < γ := div_pos (by linarith) hm_pos
  have h1γ_m : (1 + γ) * ‖m‖ = 1 + sm := by
    dsimp [γ]; field_simp [hm_pos.ne']; ring
  let zm : ℂ := ((1 + γ : ℝ) : ℂ) * m
  have hzm_norm : ‖zm‖ = 1 + sm := by
    dsimp [zm]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), h1γ_m]
  have hzm1 : 1 < ‖zm‖ := by rw [hzm_norm]; linarith
  have hzm_sub_norm : ‖zm - m‖ = (ρ / (k : ℝ)) * hm := by
    have hsub : zm - m = (γ : ℂ) * m := by dsimp [zm]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le]
    have hγm : γ * ‖m‖ = 1 + sm - ‖m‖ := by dsimp [γ]; exact div_mul_cancel₀ _ hm_pos.ne'
    rw [hγm]
    dsimp [hm, u, sm]
    field_simp [hρpos.ne', hk_pos.ne']
    ring
  have hprod_le : ‖zm - a‖ * ‖zm - c‖ ≤ (ρ / (k : ℝ)) ^ 2 * (hm ^ 2 + d ^ 2 / 4) := by
    have hamgm : ‖zm - a‖ * ‖zm - c‖ ≤ (‖zm - a‖ ^ 2 + ‖zm - c‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖zm - a‖ - ‖zm - c‖)]
    have hmid := complex_midpoint_parallelogram zm a c
    have hmid' : (‖zm - a‖ ^ 2 + ‖zm - c‖ ^ 2) / 2 = ‖zm - m‖ ^ 2 + ‖a - c‖ ^ 2 / 4 := by
      dsimp [m] at *; linarith
    rw [hmid', hzm_sub_norm, hd_eq] at hamgm
    calc ‖zm - a‖ * ‖zm - c‖ ≤ ((ρ / (k : ℝ)) * hm) ^ 2 + ((ρ / (k : ℝ)) * d) ^ 2 / 4 := hamgm
      _ = (ρ / (k : ℝ)) ^ 2 * (hm ^ 2 + d ^ 2 / 4) := by ring
  obtain ⟨hres, hbound⟩ := hA zm hzm1
  rw [hzm_norm, add_sub_cancel_left] at hbound
  have hres_le : ‖resolvent A zm‖ ≤ K / sm := (le_div_iff₀ hsm_pos).mpr (by linarith)
  have hid1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hnorm : ‖A - m • (1 : E →L[ℂ] E)‖ ≤
      ((ρ / (k : ℝ)) ^ 2 * (hm ^ 2 + d ^ 2 / 4)) * (K / sm) + ((ρ / (k : ℝ)) * hm) * K := by
    dsimp [m]
    rw [sub_midpoint_eq_resolvent hfac hres]
    calc ‖((zm - a) * (zm - c)) • resolvent A zm - (zm - (a + c) / 2) • (1 : E →L[ℂ] E)‖
        ≤ ‖((zm - a) * (zm - c)) • resolvent A zm‖ +
            ‖(zm - (a + c) / 2) • (1 : E →L[ℂ] E)‖ := norm_sub_le _ _
      _ = (‖zm - a‖ * ‖zm - c‖) * ‖resolvent A zm‖ + ‖zm - m‖ * ‖(1 : E →L[ℂ] E)‖ := by
          rw [norm_smul, norm_mul, norm_smul]
      _ ≤ ((ρ / (k : ℝ)) ^ 2 * (hm ^ 2 + d ^ 2 / 4)) * (K / sm) + ‖zm - m‖ * 1 := by
          have h1 := mul_le_mul hprod_le hres_le (norm_nonneg _) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left hid1 (norm_nonneg (zm - m))
          linarith
      _ ≤ ((ρ / (k : ℝ)) ^ 2 * (hm ^ 2 + d ^ 2 / 4)) * (K / sm) + ‖zm - m‖ * K := by
          nlinarith [norm_nonneg (zm - m)]
      _ = ((ρ / (k : ℝ)) ^ 2 * (hm ^ 2 + d ^ 2 / 4)) * (K / sm) + ((ρ / (k : ℝ)) * hm) * K := by
          rw [hzm_sub_norm]
  have hrhs_eq : ((k : ℝ) / ρ) *
      ((((ρ / (k : ℝ)) ^ 2 * (hm ^ 2 + d ^ 2 / 4)) * (K / sm) + ((ρ / (k : ℝ)) * hm) * K) / K) =
      (hm ^ 2 + d ^ 2 / 4) / σₘ + hm := by
    dsimp [sm]
    field_simp [hρpos.ne', hk_pos.ne', hKpos.ne', hσₘ.ne']
  calc ((k : ℝ) / ρ) * (‖A - m • (1 : E →L[ℂ] E)‖ / K)
      ≤ ((k : ℝ) / ρ) *
          ((((ρ / (k : ℝ)) ^ 2 * (hm ^ 2 + d ^ 2 / 4)) * (K / sm) +
            ((ρ / (k : ℝ)) * hm) * K) / K) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnorm hKpos.le) (by positivity)
    _ = (hm ^ 2 + d ^ 2 / 4) / σₘ + hm := hrhs_eq

end OperatorProbes

/-! ### Analytic Exterior Tails (`u ≥ 3` and `d ≥ 4`) for All `k ≥ 2` -/

section AnalyticTails

/-- Analytic tail for `u ≥ 3` (all `k ≥ 2`): probing at `σ = u` yields `‖A ^ k‖ ≤ 4 * K`. -/
private theorem norm_pow_le_four_of_u_ge_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a c : ℂ} {K : ℝ} {k : ℕ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K)
    (hca : ‖c‖ ≤ ‖a‖) (hρpos : 0 < ‖a‖) (ha1 : ‖a‖ < 1) (hk : 2 ≤ k)
    (hu3 : 3 ≤ (k : ℝ) * (1 - ‖a‖) / ‖a‖) :
    ‖A ^ k‖ ≤ 4 * K := by
  have hKpos : 0 < K := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set ρ : ℝ := ‖a‖
  set h : ℝ := 1 - ρ
  have hh : 0 < h := by linarith
  set D : ℝ := ‖a - c‖
  have hD : 0 ≤ D := norm_nonneg _
  set u : ℝ := (k : ℝ) * h / ρ
  set d : ℝ := (k : ℝ) * D / ρ
  have hd_nn : 0 ≤ d := by positivity
  -- Probe at z = (1 + h) * (a / ρ) (i.e. s = h):
  let ω : ℂ := a / (ρ : ℂ)
  have hω : ‖ω‖ = 1 := by
    dsimp [ω]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρpos.le, div_self hρpos.ne']
  let z : ℂ := ((1 + h : ℝ) : ℂ) * ω
  have hz_norm : ‖z‖ = 1 + h := by
    dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hω, mul_one]
  have hz1 : 1 < ‖z‖ := by rw [hz_norm]; linarith
  have hza_norm : ‖z - a‖ = 2 * h := by
    have ha_eq : a = (ρ : ℂ) * ω := by
      dsimp [ω]; field_simp [Complex.ofReal_ne_zero.mpr hρpos.ne']
    have hsub : z - a = ((2 * h : ℝ) : ℂ) * ω := by
      conv_lhs => rw [ha_eq]
      dsimp [z, h]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hω, mul_one]
  have hzc_le : ‖z - c‖ ≤ 2 * h + D := by
    calc ‖z - c‖ = ‖(z - a) + (a - c)‖ := by congr 1; ring
      _ ≤ ‖z - a‖ + ‖a - c‖ := norm_add_le _ _
      _ = 2 * h + D := by rw [hza_norm]
  obtain ⟨hres, hbound⟩ := hA z hz1
  rw [hz_norm, add_sub_cancel_left] at hbound
  have hres_le : ‖resolvent A z‖ ≤ K / h := (le_div_iff₀ hh).mpr (by linarith)
  have hid1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hX_le : ‖A - c • (1 : E →L[ℂ] E)‖ / K ≤ 6 * h + 2 * D := by
    rw [div_le_iff₀ hKpos, sub_smul_eq_resolvent hfac hres]
    calc ‖((z - a) * (z - c)) • resolvent A z - (z - a) • (1 : E →L[ℂ] E)‖
        ≤ ‖z - a‖ * ‖z - c‖ * ‖resolvent A z‖ + ‖z - a‖ * ‖(1 : E →L[ℂ] E)‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, norm_mul, norm_smul]
      _ ≤ (2 * h) * (2 * h + D) * (K / h) + (2 * h) * 1 := by
          rw [hza_norm]
          have h1 : (2 * h) * ‖z - c‖ * ‖resolvent A z‖ ≤ (2 * h) * (2 * h + D) * (K / h) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hzc_le (by linarith))
              hres_le (norm_nonneg (resolvent A z)) (by positivity)
          have h2 : (2 * h) * ‖(1 : E →L[ℂ] E)‖ ≤ (2 * h) * 1 :=
            mul_le_mul_of_nonneg_left hid1 (by linarith : 0 ≤ 2 * h)
          linarith
      _ ≤ (2 * h) * (2 * h + D) * (K / h) + (2 * h) * K := by nlinarith
      _ = (6 * h + 2 * D) * K := by field_simp [hh.ne']; ring
  have hy_bin : ρ ^ k ≤ 1 / (1 + u / 2) ^ 2 := pow_le_inv_sq_of_ge_two hk hρpos ha1
  have hprod_le : (‖A - c • (1 : E →L[ℂ] E)‖ / K) * ‖dividedDiff a c k‖ ≤
      ρ ^ k * (4 + 6 * u) := by
    by_cases hd2 : d ≤ 2
    · have hq1 : ‖dividedDiff a c k‖ ≤ (k : ℝ) * ρ ^ (k - 1) :=
        norm_dividedDiff_le_mul le_rfl hca k
      have hkρ : (k : ℝ) * ρ ^ (k - 1) = ((k : ℝ) / ρ) * ρ ^ k := by
        have h1 : ρ ^ k = ρ ^ (k - 1) * ρ := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
        rw [h1]; field_simp [hρpos.ne']
      calc (‖A - c • (1 : E →L[ℂ] E)‖ / K) * ‖dividedDiff a c k‖
          ≤ (6 * h + 2 * D) * (((k : ℝ) / ρ) * ρ ^ k) := by
            rw [← hkρ]
            exact mul_le_mul hX_le hq1 (norm_nonneg _) (by positivity)
        _ = ρ ^ k * (6 * u + 2 * d) := by dsimp [u, d]; field_simp [hρpos.ne']
        _ ≤ ρ ^ k * (4 + 6 * u) :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hρpos.le k)
    · push Not at hd2
      have hD_pos : 0 < D := by
        by_contra h0
        have hD0 : D = 0 := le_antisymm (not_lt.mp h0) hD
        have : d = 0 := by dsimp [d]; rw [hD0]; simp
        linarith
      have hne : a ≠ c := fun heq => hD_pos.ne' (by simp [D, heq])
      have hq2 : ‖dividedDiff a c k‖ ≤ 2 * ρ ^ k / D := norm_dividedDiff_le_div le_rfl hca hne k
      have hud : 2 * h / D = 2 * u / d := by
        dsimp [u, d]; field_simp [hρpos.ne', hk_pos.ne', hD_pos.ne']
      have hfrac : 12 * u / d ≤ 6 * u := by
        rw [div_le_iff₀ (by linarith : 0 < d)]
        nlinarith [show 0 ≤ u by linarith]
      calc (‖A - c • (1 : E →L[ℂ] E)‖ / K) * ‖dividedDiff a c k‖
          ≤ (6 * h + 2 * D) * (2 * ρ ^ k / D) :=
            mul_le_mul hX_le hq2 (norm_nonneg _) (by positivity)
        _ = ρ ^ k * (4 + 6 * (2 * h / D)) := by field_simp [hD_pos.ne']; ring
        _ = ρ ^ k * (4 + 12 * u / d) := by rw [hud]; ring
        _ ≤ ρ ^ k * (4 + 6 * u) :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hρpos.le k)
  have hcomb : ρ ^ k + (‖A - c • (1 : E →L[ℂ] E)‖ / K) * ‖dividedDiff a c k‖ ≤ 4 := by
    have hpoly : 5 + 6 * u ≤ 4 * (1 + u / 2) ^ 2 := by
      have : 4 * (1 + u / 2) ^ 2 - (5 + 6 * u) = (u - 3) ^ 2 + 4 * (u - 3) + 2 := by ring
      nlinarith [sq_nonneg (u - 3)]
    have h1 : ρ ^ k * (5 + 6 * u) ≤ 4 := by
      calc ρ ^ k * (5 + 6 * u)
          ≤ (1 / (1 + u / 2) ^ 2) * (4 * (1 + u / 2) ^ 2) :=
            mul_le_mul hy_bin hpoly (by linarith) (by positivity)
        _ = 4 := by field_simp [(by positivity : 0 < 1 + u / 2).ne']
    linarith
  calc ‖A ^ k‖
      = ‖c ^ k • (1 : E →L[ℂ] E) + dividedDiff a c k • (A - c • (1 : E →L[ℂ] E))‖ := by
        rw [pow_eq_smul_one_add_dividedDiff hfac k]
    _ ≤ ‖c‖ ^ k * ‖(1 : E →L[ℂ] E)‖ + ‖dividedDiff a c k‖ * ‖A - c • (1 : E →L[ℂ] E)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_pow, norm_smul]
    _ ≤ ρ ^ k + ‖dividedDiff a c k‖ * ‖A - c • (1 : E →L[ℂ] E)‖ := by
        have hc_pow : ‖c‖ ^ k ≤ ρ ^ k := pow_le_pow_left₀ (norm_nonneg c) hca k
        nlinarith [mul_le_mul hc_pow hid1 (norm_nonneg _) (pow_nonneg hρpos.le k)]
    _ ≤ K * (ρ ^ k + (‖A - c • (1 : E →L[ℂ] E)‖ / K) * ‖dividedDiff a c k‖) := by
        have hrew : K * ((‖A - c • (1 : E →L[ℂ] E)‖ / K) * ‖dividedDiff a c k‖) =
            ‖dividedDiff a c k‖ * ‖A - c • (1 : E →L[ℂ] E)‖ := by
          field_simp [hKpos.ne']
        nlinarith [pow_nonneg hρpos.le k]
    _ ≤ K * 4 := mul_le_mul_of_nonneg_left hcomb hKpos.le
    _ = 4 * K := by ring

/-- Analytic tail for `d ≥ 4` (all `k ≥ 2`): `banach_radial_bound` + sum-of-squares polynomial
dominance yields `‖A ^ k‖ ≤ 4 * K`. -/
private theorem norm_pow_le_four_of_d_ge_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a c : ℂ} {K : ℝ} {k : ℕ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K)
    (hca : ‖c‖ ≤ ‖a‖) (hρpos : 0 < ‖a‖) (ha1 : ‖a‖ < 1) (hk : 2 ≤ k)
    (hd4 : 4 ≤ (k : ℝ) * ‖a - c‖ / ‖a‖) :
    ‖A ^ k‖ ≤ 4 * K := by
  have hKpos : 0 < K := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set ρ : ℝ := ‖a‖
  set h : ℝ := 1 - ρ
  have hh : 0 < h := by linarith
  set D : ℝ := ‖a - c‖
  have hD_nn : 0 ≤ D := norm_nonneg _
  set u : ℝ := (k : ℝ) * h / ρ
  set d : ℝ := (k : ℝ) * D / ρ
  have hu_pos : 0 < u := div_pos (mul_pos hk_pos hh) hρpos
  have hD_pos : 0 < D := by
    by_contra h0
    have hD0 : D = 0 := le_antisymm (not_lt.mp h0) hD_nn
    have : d = 0 := by dsimp [d]; rw [hD0]; simp
    linarith
  have hrad_s : ∀ s : ℝ, 0 < s →
      ‖A - c • (1 : E →L[ℂ] E)‖ / K ≤ (h + s) * (h + D + s) / s + (h + s) := by
    intro s hs
    let ω : ℂ := a / (ρ : ℂ)
    have hω : ‖ω‖ = 1 := by
      dsimp [ω]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρpos.le, div_self hρpos.ne']
    let z : ℂ := ((1 + s : ℝ) : ℂ) * ω
    have hz_norm : ‖z‖ = 1 + s := by
      dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hω, mul_one]
    have hz1 : 1 < ‖z‖ := by rw [hz_norm]; linarith
    have hza_norm : ‖z - a‖ = h + s := by
      have ha_eq : a = (ρ : ℂ) * ω := by
        dsimp [ω]; field_simp [Complex.ofReal_ne_zero.mpr hρpos.ne']
      have hsub : z - a = ((h + s : ℝ) : ℂ) * ω := by
        conv_lhs => rw [ha_eq]
        dsimp [z, h]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hω, mul_one]
    have hzc_le : ‖z - c‖ ≤ h + D + s := by
      calc ‖z - c‖ = ‖(z - a) + (a - c)‖ := by congr 1; ring
        _ ≤ ‖z - a‖ + ‖a - c‖ := norm_add_le _ _
        _ = h + D + s := by rw [hza_norm]; ring
    obtain ⟨hres, hbound⟩ := hA z hz1
    rw [hz_norm, add_sub_cancel_left] at hbound
    have hres_le : ‖resolvent A z‖ ≤ K / s := (le_div_iff₀ hs).mpr (by linarith)
    have hid1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    rw [div_le_iff₀ hKpos, sub_smul_eq_resolvent hfac hres]
    calc ‖((z - a) * (z - c)) • resolvent A z - (z - a) • (1 : E →L[ℂ] E)‖
        ≤ ‖z - a‖ * ‖z - c‖ * ‖resolvent A z‖ + ‖z - a‖ * ‖(1 : E →L[ℂ] E)‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, norm_mul, norm_smul]
      _ ≤ (h + s) * (h + D + s) * (K / s) + (h + s) * 1 := by
          rw [hza_norm]
          have h1 : (h + s) * ‖z - c‖ * ‖resolvent A z‖ ≤ (h + s) * (h + D + s) * (K / s) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hzc_le (by linarith))
              hres_le (norm_nonneg (resolvent A z)) (by positivity)
          have h2 : (h + s) * ‖(1 : E →L[ℂ] E)‖ ≤ (h + s) * 1 :=
            mul_le_mul_of_nonneg_left hid1 (by linarith : 0 ≤ h + s)
          linarith
      _ ≤ (h + s) * (h + D + s) * (K / s) + (h + s) * K := by nlinarith
      _ = ((h + s) * (h + D + s) / s + (h + s)) * K := by ring
  have hrad := banach_radial_bound hh hD_nn hrad_s
  have hne : a ≠ c := fun heq => hD_pos.ne' (by simp [D, heq])
  have hq2 : ‖dividedDiff a c k‖ ≤ 2 * ρ ^ k / D := norm_dividedDiff_le_div le_rfl hca hne k
  have hy_bin : ρ ^ k ≤ 1 / (1 + u / 2) ^ 2 := pow_le_inv_sq_of_ge_two hk hρpos ha1
  have hscaled_rad : (3 * h + D + 2 * Real.sqrt (2 * h * (h + D))) * (2 / D) =
      (6 * u + 2 * d + 4 * Real.sqrt (2 * u * (u + d))) / d := by
    have hsq_eq : Real.sqrt (2 * h * (h + D)) = (ρ / (k : ℝ)) * Real.sqrt (2 * u * (u + d)) := by
      have harg : 2 * h * (h + D) = (ρ / (k : ℝ)) ^ 2 * (2 * u * (u + d)) := by
        dsimp [u, d]; field_simp [hρpos.ne', hk_pos.ne']
      rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hsq_eq]
    dsimp [u, d]
    field_simp [hρpos.ne', hk_pos.ne', hD_pos.ne']
    ring
  have hkey : 1 + (6 * u + 2 * d + 4 * Real.sqrt (2 * u * (u + d))) / d ≤
      4 * (1 + u / 2) ^ 2 := by
    set t : ℝ := d - 4
    have ht : 0 ≤ t := by linarith
    have hd_t : d = 4 + t := by dsimp [t]; ring
    have hpoly_sos : 32 * u * (u + d) ≤ (d * (1 + u ^ 2) + (4 * d - 6) * u) ^ 2 := by
      have hdiff : (d * (1 + u ^ 2) + (4 * d - 6) * u) ^ 2 - 32 * u * (u + d) =
          t ^ 2 * (u ^ 4 + 8 * u ^ 3 + 18 * u ^ 2 + 8 * u + 1) +
          t * (8 * u ^ 4 + 52 * u ^ 3 + 96 * u ^ 2 + 20 * u + 8) +
          (16 * u ^ 4 + 80 * u ^ 3 + 64 * u ^ 2 + (6 * u - 4) ^ 2) := by
        rw [hd_t]; ring
      have hnn : 0 ≤ t ^ 2 * (u ^ 4 + 8 * u ^ 3 + 18 * u ^ 2 + 8 * u + 1) +
          t * (8 * u ^ 4 + 52 * u ^ 3 + 96 * u ^ 2 + 20 * u + 8) +
          (16 * u ^ 4 + 80 * u ^ 3 + 64 * u ^ 2 + (6 * u - 4) ^ 2) := by positivity
      linarith
    have hrhs_pos : 0 ≤ d * (1 + u ^ 2) + (4 * d - 6) * u := by
      rw [hd_t]; nlinarith
    have hsqrt_le : 4 * Real.sqrt (2 * u * (u + d)) ≤ d * (1 + u ^ 2) + (4 * d - 6) * u := by
      have hsq_l : (4 * Real.sqrt (2 * u * (u + d))) ^ 2 = 32 * u * (u + d) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      nlinarith [Real.sqrt_nonneg (2 * u * (u + d))]
    rw [← sub_nonneg]
    have hrew : 4 * (1 + u / 2) ^ 2 -
        (1 + (6 * u + 2 * d + 4 * Real.sqrt (2 * u * (u + d))) / d) =
        ((d * (1 + u ^ 2) + (4 * d - 6) * u) - 4 * Real.sqrt (2 * u * (u + d))) / d := by
      field_simp [(by linarith : 0 < d).ne']; ring
    rw [hrew]
    exact div_nonneg (by linarith) (by linarith)
  have hcomb : ρ ^ k + (‖A - c • (1 : E →L[ℂ] E)‖ / K) * ‖dividedDiff a c k‖ ≤ 4 := by
    have hstep1 : (‖A - c • (1 : E →L[ℂ] E)‖ / K) * ‖dividedDiff a c k‖ ≤
        ρ ^ k * ((6 * u + 2 * d + 4 * Real.sqrt (2 * u * (u + d))) / d) := by
      calc (‖A - c • (1 : E →L[ℂ] E)‖ / K) * ‖dividedDiff a c k‖
          ≤ (3 * h + D + 2 * Real.sqrt (2 * h * (h + D))) * (2 * ρ ^ k / D) :=
            mul_le_mul hrad hq2 (norm_nonneg _) (by positivity)
        _ = ρ ^ k * ((3 * h + D + 2 * Real.sqrt (2 * h * (h + D))) * (2 / D)) := by ring
        _ = ρ ^ k * ((6 * u + 2 * d + 4 * Real.sqrt (2 * u * (u + d))) / d) := by
            rw [hscaled_rad]
    calc ρ ^ k + (‖A - c • (1 : E →L[ℂ] E)‖ / K) * ‖dividedDiff a c k‖
        ≤ ρ ^ k * (1 + (6 * u + 2 * d + 4 * Real.sqrt (2 * u * (u + d))) / d) := by linarith
      _ ≤ (1 / (1 + u / 2) ^ 2) * (4 * (1 + u / 2) ^ 2) :=
          mul_le_mul hy_bin hkey (by positivity) (by positivity)
      _ = 4 := by field_simp [(by positivity : 0 < 1 + u / 2).ne']
  have hid1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  calc ‖A ^ k‖
      = ‖c ^ k • (1 : E →L[ℂ] E) + dividedDiff a c k • (A - c • (1 : E →L[ℂ] E))‖ := by
        rw [pow_eq_smul_one_add_dividedDiff hfac k]
    _ ≤ ‖c‖ ^ k * ‖(1 : E →L[ℂ] E)‖ + ‖dividedDiff a c k‖ * ‖A - c • (1 : E →L[ℂ] E)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_pow, norm_smul]
    _ ≤ ρ ^ k + ‖dividedDiff a c k‖ * ‖A - c • (1 : E →L[ℂ] E)‖ := by
        have hc_pow : ‖c‖ ^ k ≤ ρ ^ k := pow_le_pow_left₀ (norm_nonneg c) hca k
        nlinarith [mul_le_mul hc_pow hid1 (norm_nonneg _) (pow_nonneg hρpos.le k)]
    _ ≤ K * (ρ ^ k + (‖A - c • (1 : E →L[ℂ] E)‖ / K) * ‖dividedDiff a c k‖) := by
        have hrew : K * ((‖A - c • (1 : E →L[ℂ] E)‖ / K) * ‖dividedDiff a c k‖) =
            ‖dividedDiff a c k‖ * ‖A - c • (1 : E →L[ℂ] E)‖ := by
          field_simp [hKpos.ne']
        nlinarith [pow_nonneg hρpos.le k]
    _ ≤ K * 4 := mul_le_mul_of_nonneg_left hcomb hKpos.le
    _ = 4 * K := by ring

end AnalyticTails

/-! ### Certificate Leaf Soundness and Main Quadratic Banach Theorems -/

section CertificateSoundness

private theorem le_ceilDivNat_div_scale {x : ℝ} {num den : ℕ} (hden : 1 ≤ den)
    (hx : x ≤ (num : ℝ) / ((den : ℝ) * (quadScale : ℝ))) :
    x ≤ (ceilDivNat num den : ℝ) / (quadScale : ℝ) := by
  have hS : (0 : ℝ) < (quadScale : ℝ) := quadScale_pos
  have h1 : (num : ℝ) / (den : ℝ) ≤ (ceilDivNat num den : ℝ) := div_le_ceilDivNat hden
  have h2 : (num : ℝ) / ((den : ℝ) * (quadScale : ℝ)) =
      ((num : ℝ) / (den : ℝ)) / (quadScale : ℝ) := div_mul_eq_div_div _ _ _
  exact hx.trans (h2.le.trans (div_le_div_of_nonneg_right h1 hS.le))

private theorem pow_le_of_radA_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a c : ℂ} {K : ℝ} {k : ℕ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hρpos : 0 < ‖a‖) (hk : 2 ≤ k)
    {ycR qfR x1R : ℝ} (hqf_nn : 0 ≤ qfR)
    (hyc : ‖c‖ ^ k ≤ ycR)
    (hqf : (‖a‖ / (k : ℝ)) * ‖dividedDiff a c k‖ ≤ qfR)
    (hx1 : ((k : ℝ) / ‖a‖) * (‖A - c • (1 : E →L[ℂ] E)‖ / K) ≤ x1R)
    (hsum : ycR + qfR * x1R ≤ 4) :
    ‖A ^ k‖ ≤ 4 * K := by
  have hKpos : 0 < K := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hid1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hprod : ‖dividedDiff a c k‖ * (‖A - c • (1 : E →L[ℂ] E)‖ / K) ≤ qfR * x1R := by
    have heq : ‖dividedDiff a c k‖ * (‖A - c • (1 : E →L[ℂ] E)‖ / K) =
        ((‖a‖ / (k : ℝ)) * ‖dividedDiff a c k‖) *
          (((k : ℝ) / ‖a‖) * (‖A - c • (1 : E →L[ℂ] E)‖ / K)) := by
      field_simp [hρpos.ne', hk_pos.ne']
    rw [heq]
    exact mul_le_mul hqf hx1 (by positivity) hqf_nn
  have hcomb : ‖c‖ ^ k + ‖dividedDiff a c k‖ * (‖A - c • (1 : E →L[ℂ] E)‖ / K) ≤ 4 := by linarith
  calc ‖A ^ k‖
      = ‖c ^ k • (1 : E →L[ℂ] E) + dividedDiff a c k • (A - c • (1 : E →L[ℂ] E))‖ := by
        rw [pow_eq_smul_one_add_dividedDiff hfac k]
    _ ≤ ‖c‖ ^ k * ‖(1 : E →L[ℂ] E)‖ + ‖dividedDiff a c k‖ * ‖A - c • (1 : E →L[ℂ] E)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_pow, norm_smul]
    _ ≤ ‖c‖ ^ k + ‖dividedDiff a c k‖ * ‖A - c • (1 : E →L[ℂ] E)‖ := by
        nlinarith [mul_le_mul_of_nonneg_left hid1 (pow_nonneg (norm_nonneg c) k)]
    _ ≤ K * (‖c‖ ^ k + ‖dividedDiff a c k‖ * (‖A - c • (1 : E →L[ℂ] E)‖ / K)) := by
        have hrew : K * (‖dividedDiff a c k‖ * (‖A - c • (1 : E →L[ℂ] E)‖ / K)) =
            ‖dividedDiff a c k‖ * ‖A - c • (1 : E →L[ℂ] E)‖ := by field_simp [hKpos.ne']
        nlinarith [pow_nonneg (norm_nonneg c) k]
    _ ≤ K * 4 := mul_le_mul_of_nonneg_left hcomb hKpos.le
    _ = 4 * K := by ring

private theorem pow_le_of_twoRay_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a c : ℂ} {K : ℝ} {k : ℕ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hρpos : 0 < ‖a‖) (hk : 2 ≤ k)
    {d0R yaR ycR x1R x2R : ℝ} (hd0_pos : 0 < d0R)
    (hd0_le : d0R ≤ (k : ℝ) * ‖a - c‖ / ‖a‖)
    (hya_nn : 0 ≤ yaR) (hyc_nn : 0 ≤ ycR)
    (hya : ‖a‖ ^ k ≤ yaR) (hyc : ‖c‖ ^ k ≤ ycR)
    (hx1 : ((k : ℝ) / ‖a‖) * (‖A - c • (1 : E →L[ℂ] E)‖ / K) ≤ x1R)
    (hx2 : ((k : ℝ) / ‖a‖) * (‖A - a • (1 : E →L[ℂ] E)‖ / K) ≤ x2R)
    (hsum : yaR * x1R + ycR * x2R ≤ 4 * d0R) :
    ‖A ^ k‖ ≤ 4 * K := by
  have hKpos : 0 < K := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set ρ : ℝ := ‖a‖
  set d : ℝ := (k : ℝ) * ‖a - c‖ / ρ
  have hd_pos : 0 < d := lt_of_lt_of_le hd0_pos hd0_le
  have hident := sub_smul_pow_eq_two_ray hfac k
  have hnorm_ray : ‖a - c‖ * ‖A ^ k‖ ≤
      ‖a‖ ^ k * ‖A - c • (1 : E →L[ℂ] E)‖ + ‖c‖ ^ k * ‖A - a • (1 : E →L[ℂ] E)‖ := by
    calc ‖a - c‖ * ‖A ^ k‖ = ‖(a - c) • A ^ k‖ := (norm_smul _ _).symm
      _ = ‖a ^ k • (A - c • (1 : E →L[ℂ] E)) - c ^ k • (A - a • (1 : E →L[ℂ] E))‖ := by
          rw [hident]
      _ ≤ ‖a ^ k • (A - c • (1 : E →L[ℂ] E))‖ + ‖c ^ k • (A - a • (1 : E →L[ℂ] E))‖ :=
          norm_sub_le _ _
      _ = ‖a‖ ^ k * ‖A - c • (1 : E →L[ℂ] E)‖ + ‖c‖ ^ k * ‖A - a • (1 : E →L[ℂ] E)‖ := by
          rw [norm_smul, norm_pow, norm_smul, norm_pow]
  have hscaled : d * (‖A ^ k‖ / K) ≤ yaR * x1R + ycR * x2R := by
    have hmul := mul_le_mul_of_nonneg_left hnorm_ray
      (div_nonneg hk_pos.le (mul_nonneg hρpos.le hKpos.le))
    have hlhs : ((k : ℝ) / (ρ * K)) * (‖a - c‖ * ‖A ^ k‖) = d * (‖A ^ k‖ / K) := by
      dsimp [d]; field_simp [hρpos.ne', hKpos.ne']
    have hrhs : ((k : ℝ) / (ρ * K)) *
        (‖a‖ ^ k * ‖A - c • (1 : E →L[ℂ] E)‖ + ‖c‖ ^ k * ‖A - a • (1 : E →L[ℂ] E)‖) =
        ‖a‖ ^ k * (((k : ℝ) / ρ) * (‖A - c • (1 : E →L[ℂ] E)‖ / K)) +
        ‖c‖ ^ k * (((k : ℝ) / ρ) * (‖A - a • (1 : E →L[ℂ] E)‖ / K)) := by
      field_simp [hρpos.ne', hKpos.ne']
    rw [hlhs, hrhs] at hmul
    have h1 := mul_le_mul hya hx1 (by positivity) hya_nn
    have h2 := mul_le_mul hyc hx2 (by positivity) hyc_nn
    linarith
  have hd_bound : d * (‖A ^ k‖ / K) ≤ 4 * d := by linarith
  have hdiv_le : ‖A ^ k‖ / K ≤ 4 := by nlinarith
  exact (div_le_iff₀ hKpos).mp hdiv_le

private theorem pow_le_of_midCS_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a c : ℂ} {K : ℝ} {k : ℕ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hρpos : 0 < ‖a‖) (hk : 2 ≤ k)
    {d0R d1R yaR ycR qfR mOpR tCsR remR : ℝ}
    (hd0_le : d0R ≤ (k : ℝ) * ‖a - c‖ / ‖a‖)
    (hd1_ge : (k : ℝ) * ‖a - c‖ / ‖a‖ ≤ d1R)
    (hya_nn : 0 ≤ yaR) (hyc_nn : 0 ≤ ycR) (hqf_nn : 0 ≤ qfR)
    (htCs_nn : 0 ≤ tCsR) (hrem_nn : 0 ≤ remR)
    (hya : ‖a‖ ^ k ≤ yaR) (hyc : ‖c‖ ^ k ≤ ycR)
    (hqf : (‖a‖ / (k : ℝ)) * ‖dividedDiff a c k‖ ≤ qfR)
    (hmOp : ((k : ℝ) / ‖a‖) * (‖A - ((a + c) / 2) • (1 : E →L[ℂ] E)‖ / K) ≤ mOpR)
    (htmax : d1R * tCsR ≤ 2 * mOpR)
    (hrem_le : remR + qfR * (mOpR - d0R * tCsR / 2) ≤ 4)
    (hcs_sq : ((yaR ^ 2 + ycR ^ 2) / 2) * (1 + tCsR ^ 2) ≤ remR ^ 2) :
    ‖A ^ k‖ ≤ 4 * K := by
  have hKpos : 0 < K := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set ρ : ℝ := ‖a‖
  set d : ℝ := (k : ℝ) * ‖a - c‖ / ρ
  set m : ℂ := (a + c) / 2
  have hdd_mul : (a - c) * dividedDiff a c k = a ^ k - c ^ k :=
    dividedDiff_sub_mul a c k
  have hpar_ak : ‖(a ^ k + c ^ k) / 2‖ ^ 2 + ((‖a - c‖ / 2) * ‖dividedDiff a c k‖) ^ 2 ≤
      (yaR ^ 2 + ycR ^ 2) / 2 := by
    have hp := complex_parallelogram_sq (a ^ k) (c ^ k)
    have hdiff_norm : ‖a ^ k - c ^ k‖ = ‖a - c‖ * ‖dividedDiff a c k‖ := by
      rw [← hdd_mul, norm_mul]
    rw [hdiff_norm, norm_pow, norm_pow] at hp
    rw [norm_div, Complex.norm_ofNat, div_pow]
    have ha2 : (‖a‖ ^ k) ^ 2 ≤ yaR ^ 2 := by nlinarith [pow_nonneg (norm_nonneg a) k]
    have hc2 : (‖c‖ ^ k) ^ 2 ≤ ycR ^ 2 := by nlinarith [pow_nonneg (norm_nonneg c) k]
    nlinarith
  set X : ℝ := ‖(a ^ k + c ^ k) / 2‖
  set Y : ℝ := (‖a - c‖ / 2) * ‖dividedDiff a c k‖
  have hX_nn : 0 ≤ X := norm_nonneg _
  have hY_nn : 0 ≤ Y := by positivity
  have hcs : (X + Y * tCsR) ^ 2 ≤ remR ^ 2 := by
    have h2d : (X + Y * tCsR) ^ 2 ≤ (X ^ 2 + Y ^ 2) * (1 + tCsR ^ 2) := by
      nlinarith [sq_nonneg (X * tCsR - Y)]
    exact h2d.trans ((mul_le_mul_of_nonneg_right hpar_ak (by positivity)).trans hcs_sq)
  have hXY_le : X + Y * tCsR ≤ remR := by
    nlinarith [add_nonneg hX_nn (mul_nonneg hY_nn htCs_nn)]
  have hrem_pos_m : 0 ≤ mOpR - d * tCsR / 2 := by
    have : d * tCsR ≤ d1R * tCsR := mul_le_mul_of_nonneg_right hd1_ge htCs_nn
    linarith
  have hm_split : ‖dividedDiff a c k‖ * (‖A - m • (1 : E →L[ℂ] E)‖ / K) ≤
      Y * tCsR + qfR * (mOpR - d0R * tCsR / 2) := by
    have h1 : ‖dividedDiff a c k‖ * (‖A - m • (1 : E →L[ℂ] E)‖ / K) =
        ((ρ / (k : ℝ)) * ‖dividedDiff a c k‖) *
          (((k : ℝ) / ρ) * (‖A - m • (1 : E →L[ℂ] E)‖ / K)) := by
      field_simp [hρpos.ne', hk_pos.ne']
    have h2 : ((ρ / (k : ℝ)) * ‖dividedDiff a c k‖) * (d * tCsR / 2) = Y * tCsR := by
      dsimp [Y, d]; field_simp [hρpos.ne', hk_pos.ne']
    have h3 : d0R * tCsR ≤ d * tCsR := mul_le_mul_of_nonneg_right hd0_le htCs_nn
    calc ‖dividedDiff a c k‖ * (‖A - m • (1 : E →L[ℂ] E)‖ / K)
        ≤ ((ρ / (k : ℝ)) * ‖dividedDiff a c k‖) * mOpR := by
          rw [h1]; exact mul_le_mul_of_nonneg_left hmOp (by positivity)
      _ = ((ρ / (k : ℝ)) * ‖dividedDiff a c k‖) * (d * tCsR / 2) +
            ((ρ / (k : ℝ)) * ‖dividedDiff a c k‖) * (mOpR - d * tCsR / 2) := by ring
      _ ≤ Y * tCsR + qfR * (mOpR - d * tCsR / 2) := by
          rw [h2]
          have := mul_le_mul_of_nonneg_right hqf hrem_pos_m
          linarith
      _ ≤ Y * tCsR + qfR * (mOpR - d0R * tCsR / 2) := by
          have : mOpR - d * tCsR / 2 ≤ mOpR - d0R * tCsR / 2 := by linarith
          linarith [mul_le_mul_of_nonneg_left this hqf_nn]
  have hcomb : X + ‖dividedDiff a c k‖ * (‖A - m • (1 : E →L[ℂ] E)‖ / K) ≤ 4 := by linarith
  have hid1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  calc ‖A ^ k‖
      = ‖((a ^ k + c ^ k) / 2) • (1 : E →L[ℂ] E) +
          dividedDiff a c k • (A - m • (1 : E →L[ℂ] E))‖ := by
        dsimp [m]; rw [pow_eq_midpoint_add_dividedDiff hfac k]
    _ ≤ X * ‖(1 : E →L[ℂ] E)‖ + ‖dividedDiff a c k‖ * ‖A - m • (1 : E →L[ℂ] E)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul]
    _ ≤ X + ‖dividedDiff a c k‖ * ‖A - m • (1 : E →L[ℂ] E)‖ := by
        have := mul_le_mul_of_nonneg_left hid1 hX_nn
        linarith
    _ ≤ K * (X + ‖dividedDiff a c k‖ * (‖A - m • (1 : E →L[ℂ] E)‖ / K)) := by
        have hrew : K * (‖dividedDiff a c k‖ * (‖A - m • (1 : E →L[ℂ] E)‖ / K)) =
            ‖dividedDiff a c k‖ * ‖A - m • (1 : E →L[ℂ] E)‖ := by field_simp [hKpos.ne']
        have hKX : X ≤ K * X := le_mul_of_one_le_left hX_nn hK1
        linarith
    _ ≤ K * 4 := mul_le_mul_of_nonneg_left hcomb hKpos.le
    _ = 4 * K := by ring

set_option maxHeartbeats 3200000 in
/-- Soundness of `checkQuadLeafNat2` for `k = 2`. -/
private theorem checkQuadLeafNat2_sound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a c : ℂ} {K : ℝ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K)
    (hca : ‖c‖ ≤ ‖a‖) (hρpos : 0 < ‖a‖) (ha1 : ‖a‖ < 1) :
    let ρ := ‖a‖
    let u := (2 : ℝ) * (1 - ρ) / ρ
    let v := (2 : ℝ) * (ρ - ‖c‖) / ρ
    let d := (2 : ℝ) * ‖a - c‖ / ρ
    ∀ u0 u1 v0 v1 d0 d1 tag p1 p2 p3 p4 fl,
      checkQuadLeafNat2 u0 u1 v0 v1 d0 d1 tag p1 p2 p3 p4 fl = true →
      (u0 : ℝ) / (quadScale : ℝ) ≤ u → u ≤ (u1 : ℝ) / (quadScale : ℝ) →
      (v0 : ℝ) / (quadScale : ℝ) ≤ v → v ≤ (v1 : ℝ) / (quadScale : ℝ) →
      (d0 : ℝ) / (quadScale : ℝ) ≤ d → d ≤ (d1 : ℝ) / (quadScale : ℝ) →
      ‖A ^ 2‖ ≤ 4 * K := by
  dsimp only
  set ρ : ℝ := ‖a‖
  set u : ℝ := (2 : ℝ) * (1 - ρ) / ρ
  set v : ℝ := (2 : ℝ) * (ρ - ‖c‖) / ρ
  set d : ℝ := (2 : ℝ) * ‖a - c‖ / ρ
  set S : ℕ := quadScale
  have hS_pos : (0 : ℝ) < (S : ℝ) := quadScale_pos
  have hS_pos_nat : 0 < S := by dsimp [S, quadScale]; norm_num
  have hS_ge1 : 1 ≤ S := hS_pos_nat
  have hv_le_d : v ≤ d := by
    dsimp [v, d]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_sub_norm_le a c) (by norm_num)) hρpos.le
  intro u0 u1 v0 v1 d0 d1 tag p1 p2 p3 p4 fl hchk hu0 hu1 hv0 hv1 hd0 hd1
  by_cases ht3 : Nat.beq tag 3 = true
  · unfold checkQuadLeafNat2 at hchk
    simp only [ht3, ↓reduceIte] at hchk
    have hlt : d1 < v0 := bool_not_ble_true_iff.mp hchk
    have hlt_r : (d1 : ℝ) / (S : ℝ) < (v0 : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hlt) hS_pos
    linarith
  · by_cases hbox : (Nat.ble u0 u1 && Nat.ble u1 (3 * S) && Nat.ble v0 v1 &&
        Nat.ble v1 (2 * S) && Nat.ble d0 d1 && Nat.ble d1 (4 * S)) = true
    · have hbox' := hbox
      simp only [Bool.and_eq_true, nat_ble_true_iff] at hbox'
      rcases hbox' with ⟨⟨⟨⟨⟨hu01, hu1_max⟩, hv01⟩, hv1_max⟩, hd01⟩, hd1_max⟩
      have hv0_le2S : v0 ≤ 2 * S := le_trans hv01 hv1_max
      set yaHi : ℕ := ceilDivNat (4 * S * S * S) ((2 * S + u0) * (2 * S + u0))
      set ycHi : ℕ := ceilDivNat (yaHi * ((2 * S - v0) * (2 * S - v0))) (4 * S * S)
      have hu_pos : 0 < u := div_pos (mul_pos (by norm_num) (by linarith)) hρpos
      have hρ_eq : ρ = 2 / (2 + u) := by
        have h2u_ne : 2 + u ≠ 0 := by linarith
        have h1 : ρ * (2 + u) = 2 := by dsimp [u]; field_simp [hρpos.ne'] <;> ring
        exact eq_div_of_mul_eq h2u_ne h1
      have hya_le : ρ ^ 2 ≤ (yaHi : ℝ) / (S : ℝ) := by
        apply le_ceilDivNat_div_scale (Nat.succ_le_of_lt (by positivity))
        rw [hρ_eq]
        have h2u : 2 + (u0 : ℝ) / (S : ℝ) ≤ 2 + u := by linarith
        have h2u0_pos : 0 < 2 + (u0 : ℝ) / (S : ℝ) := by positivity
        calc (2 / (2 + u)) ^ 2 ≤ (2 / (2 + (u0 : ℝ) / (S : ℝ))) ^ 2 := by
              rw [div_pow, div_pow]
              exact div_le_div_of_nonneg_left (by norm_num) (pow_pos h2u0_pos 2)
                (pow_le_pow_left₀ h2u0_pos.le h2u 2)
          _ = ((4 * S * S * S : ℕ) : ℝ) /
                ((((2 * S + u0) * (2 * S + u0) : ℕ) : ℝ) * (S : ℝ)) := by
              push_cast; field_simp [hS_pos.ne'] <;> ring
      have hc_eq : ‖c‖ = ρ * (2 - v) / 2 := by
        dsimp [v]; field_simp [hρpos.ne'] <;> ring
      have hv_le2 : v ≤ 2 := by
        have : (v1 : ℝ) / (S : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hS_pos]; exact_mod_cast hv1_max
        linarith
      have hyc_le : ‖c‖ ^ 2 ≤ (ycHi : ℝ) / (S : ℝ) := by
        apply le_ceilDivNat_div_scale (Nat.succ_le_of_lt (by positivity))
        rw [hc_eq]
        have h2v : 2 - v ≤ (2 * (S : ℝ) - (v0 : ℝ)) / (S : ℝ) := by
          have : (v0 : ℝ) ≤ v * (S : ℝ) := (div_le_iff₀ hS_pos).mp hv0
          rw [le_div_iff₀ hS_pos]; linarith
        have h1 : (ρ * (2 - v) / 2) ^ 2 ≤
            ((yaHi : ℝ) / (S : ℝ)) * (((2 * (S : ℝ) - (v0 : ℝ)) / (S : ℝ)) ^ 2 / 4) := by
          have hsq1 : (2 - v) ^ 2 / 4 ≤ (((2 * (S : ℝ) - (v0 : ℝ)) / (S : ℝ)) ^ 2) / 4 := by
            nlinarith [show 0 ≤ 2 - v by linarith]
          calc (ρ * (2 - v) / 2) ^ 2 = ρ ^ 2 * ((2 - v) ^ 2 / 4) := by ring
            _ ≤ ((yaHi : ℝ) / (S : ℝ)) * (((2 * (S : ℝ) - (v0 : ℝ)) / (S : ℝ)) ^ 2 / 4) :=
                mul_le_mul hya_le hsq1 (by positivity) (by positivity)
        refine h1.trans (le_of_eq ?_)
        push_cast [Nat.cast_sub hv0_le2S]; field_simp [hS_pos.ne'] <;> ring
      -- Helper for mHi upper bound on `‖a + c‖ / (2 * ρ)`:
      have hmHi_bound : ∀ mHi : ℕ,
          2 * (4 * S * S + (2 * S - v0) * (2 * S - v0)) ≤ 16 * mHi * mHi + d0 * d0 →
          (ρ / 2) * ‖dividedDiff a c 2‖ ≤ (ceilDivNat (yaHi * mHi) S : ℝ) / (S : ℝ) := by
        intro mHi hm_ineq
        apply le_ceilDivNat_div_scale hS_ge1
        have hdd2 : dividedDiff a c 2 = a + c := by
          simp [dividedDiff, Finset.sum_range_succ]
        rw [hdd2]
        have hpar := complex_parallelogram_sq a c
        change ‖a + c‖ ^ 2 + ‖a - c‖ ^ 2 = 2 * (ρ ^ 2 + ‖c‖ ^ 2) at hpar
        have hd_eq : ‖a - c‖ = (ρ / 2) * d := by dsimp [d]; field_simp [hρpos.ne']
        have hmsq_eq : (‖a + c‖ / (2 * ρ)) ^ 2 = (1 + (1 - v / 2) ^ 2) / 2 - d ^ 2 / 16 := by
          have hdiv : ‖a + c‖ ^ 2 / (4 * ρ ^ 2) = (‖a + c‖ / (2 * ρ)) ^ 2 := by
            field_simp [hρpos.ne'] <;> ring
          rw [← hdiv, show ‖a + c‖ ^ 2 = 2 * (ρ ^ 2 + ‖c‖ ^ 2) - ‖a - c‖ ^ 2 by linarith,
            hc_eq, hd_eq]
          field_simp [hρpos.ne'] <;> ring
        have hm_cast : (2 : ℝ) * (4 * (S : ℝ) ^ 2 + (2 * (S : ℝ) - (v0 : ℝ)) ^ 2) ≤
            16 * (mHi : ℝ) ^ 2 + (d0 : ℝ) ^ 2 := by
          have hc : ((2 * (4 * S * S + (2 * S - v0) * (2 * S - v0)) : ℕ) : ℝ) ≤
              ((16 * mHi * mHi + d0 * d0 : ℕ) : ℝ) := by exact_mod_cast hm_ineq
          push_cast [Nat.cast_sub hv0_le2S] at hc
          nlinarith
        have hmsq_le : (‖a + c‖ / (2 * ρ)) ^ 2 ≤ ((mHi : ℝ) / (S : ℝ)) ^ 2 := by
          rw [hmsq_eq]
          have hv_sub : (1 - v / 2) ^ 2 ≤ ((2 * (S : ℝ) - (v0 : ℝ)) / (2 * (S : ℝ))) ^ 2 := by
            have h1 : 0 ≤ 1 - v / 2 := by linarith
            have h2 : 1 - v / 2 ≤ (2 * (S : ℝ) - (v0 : ℝ)) / (2 * (S : ℝ)) := by
              rw [le_div_iff₀ (by positivity)]
              have := (div_le_iff₀ hS_pos).mp hv0; linarith
            nlinarith
          have hd_sub : ((d0 : ℝ) / (S : ℝ)) ^ 2 ≤ d ^ 2 := by
            nlinarith [show 0 ≤ (d0 : ℝ) / (S : ℝ) by positivity]
          have hstep : (1 + ((2 * (S : ℝ) - (v0 : ℝ)) / (2 * (S : ℝ))) ^ 2) / 2 -
              ((d0 : ℝ) / (S : ℝ)) ^ 2 / 16 ≤ ((mHi : ℝ) / (S : ℝ)) ^ 2 := by
            rw [div_pow, div_pow, div_pow]
            have hS2_pos : 0 < 16 * (S : ℝ) ^ 2 := by positivity
            rw [← sub_nonneg]
            have hrew : (mHi : ℝ) ^ 2 / (S : ℝ) ^ 2 -
                ((1 + (2 * (S : ℝ) - (v0 : ℝ)) ^ 2 / (2 * (S : ℝ)) ^ 2) / 2 -
                  (d0 : ℝ) ^ 2 / (S : ℝ) ^ 2 / 16) =
                (16 * (mHi : ℝ) ^ 2 + (d0 : ℝ) ^ 2 -
                  2 * (4 * (S : ℝ) ^ 2 + (2 * (S : ℝ) - (v0 : ℝ)) ^ 2)) / (16 * (S : ℝ) ^ 2) := by
              field_simp [hS_pos.ne'] <;> ring
            rw [hrew]
            exact div_nonneg (by linarith) hS2_pos.le
          linarith
        have hm_le : ‖a + c‖ / (2 * ρ) ≤ (mHi : ℝ) / (S : ℝ) := by
          nlinarith [show 0 ≤ ‖a + c‖ / (2 * ρ) by positivity,
            show 0 ≤ (mHi : ℝ) / (S : ℝ) by positivity]
        calc (ρ / 2) * ‖a + c‖ = ρ ^ 2 * (‖a + c‖ / (2 * ρ)) := by
              field_simp [hρpos.ne'] <;> ring
          _ ≤ ((yaHi : ℝ) / (S : ℝ)) * ((mHi : ℝ) / (S : ℝ)) :=
              mul_le_mul hya_le hm_le (by positivity) (by positivity)
          _ = ((yaHi * mHi : ℕ) : ℝ) / ((S : ℝ) * (S : ℝ)) := by push_cast; ring
      -- Helper for radial-a x1Hi bound:
      have hx1Hi_bound : ∀ sig mc : ℕ, 1 ≤ sig →
          (2 * S + u1 + sig) * d1 * d1 + (u1 + sig) * (4 * S * v1 + 2 * S * (u1 + sig)) ≤
            2 * S * mc * mc + (u1 + sig) * v0 * v0 →
          ((2 : ℝ) / ρ) * (‖A - c • (1 : E →L[ℂ] E)‖ / K) ≤
            (ceilDivNat ((u1 + sig) * (mc + sig)) sig : ℝ) / (S : ℝ) := by
        intro sig mc hsig hzc_ineq
        apply le_ceilDivNat_div_scale hsig
        have hσ_pos : 0 < (sig : ℝ) / (S : ℝ) :=
          div_pos (by exact_mod_cast (by omega : 0 < sig)) hS_pos
        obtain ⟨zcS, hzc_nn, hzc_sq, hx1_le⟩ :=
          radial_a_probe_scaled hfac hK1 hA hρpos ha1 (k := 2) (by norm_num) hσ_pos
        change zcS ^ 2 = (1 + (u + (sig : ℝ) / (S : ℝ)) / 2) * d ^ 2 +
          (u + (sig : ℝ) / (S : ℝ)) * (2 * v - v ^ 2 / 2 + u + (sig : ℝ) / (S : ℝ)) at hzc_sq
        change ((2 : ℝ) / ρ) * (‖A - c • (1 : E →L[ℂ] E)‖ / K) ≤
          (u + (sig : ℝ) / (S : ℝ)) * (zcS / ((sig : ℝ) / (S : ℝ)) + 1) at hx1_le
        have hzc_cast : ((2 * (S : ℝ) + (u1 : ℝ) + (sig : ℝ)) * (d1 : ℝ) ^ 2 +
            ((u1 : ℝ) + (sig : ℝ)) * (4 * (S : ℝ) * (v1 : ℝ) + 2 * (S : ℝ) * ((u1 : ℝ) + (sig : ℝ)))) ≤
            2 * (S : ℝ) * (mc : ℝ) ^ 2 + ((u1 : ℝ) + (sig : ℝ)) * (v0 : ℝ) ^ 2 := by
          have hc : (((2 * S + u1 + sig) * d1 * d1 +
              (u1 + sig) * (4 * S * v1 + 2 * S * (u1 + sig)) : ℕ) : ℝ) ≤
              ((2 * S * mc * mc + (u1 + sig) * v0 * v0 : ℕ) : ℝ) := by exact_mod_cast hzc_ineq
          push_cast at hc; nlinarith
        have hzc_le_mc : zcS ≤ (mc : ℝ) / (S : ℝ) := by
          have hsq_le : zcS ^ 2 ≤ ((mc : ℝ) / (S : ℝ)) ^ 2 := by
            rw [hzc_sq]
            have hd_nn : 0 ≤ d := by dsimp [d]; positivity
            have hv0_sq : ((v0 : ℝ) / (S : ℝ)) ^ 2 ≤ v ^ 2 := by
              nlinarith [show 0 ≤ (v0 : ℝ) / (S : ℝ) by positivity]
            have hd1_sq : d ^ 2 ≤ ((d1 : ℝ) / (S : ℝ)) ^ 2 := by nlinarith
            have h2v_nn : 0 ≤ 2 * v - v ^ 2 / 2 + u + (sig : ℝ) / (S : ℝ) := by
              have : 0 ≤ v * (2 - v / 2) :=
                mul_nonneg (by linarith [show 0 ≤ (v0 : ℝ) / (S : ℝ) by positivity]) (by linarith)
              linarith
            have hmon1 : (1 + (u + (sig : ℝ) / (S : ℝ)) / 2) * d ^ 2 ≤
                (1 + ((u1 : ℝ) / (S : ℝ) + (sig : ℝ) / (S : ℝ)) / 2) * ((d1 : ℝ) / (S : ℝ)) ^ 2 :=
              mul_le_mul (by linarith) hd1_sq (sq_nonneg d) (by positivity)
            have hmon2 : (u + (sig : ℝ) / (S : ℝ)) * (2 * v - v ^ 2 / 2 + u + (sig : ℝ) / (S : ℝ)) ≤
                ((u1 : ℝ) / (S : ℝ) + (sig : ℝ) / (S : ℝ)) *
                  (2 * ((v1 : ℝ) / (S : ℝ)) - ((v0 : ℝ) / (S : ℝ)) ^ 2 / 2 +
                    (u1 : ℝ) / (S : ℝ) + (sig : ℝ) / (S : ℝ)) :=
              mul_le_mul (by linarith) (by linarith) h2v_nn (by positivity)
            have halg : ((mc : ℝ) / (S : ℝ)) ^ 2 -
                ((1 + ((u1 : ℝ) / (S : ℝ) + (sig : ℝ) / (S : ℝ)) / 2) * ((d1 : ℝ) / (S : ℝ)) ^ 2 +
                  ((u1 : ℝ) / (S : ℝ) + (sig : ℝ) / (S : ℝ)) *
                    (2 * ((v1 : ℝ) / (S : ℝ)) - ((v0 : ℝ) / (S : ℝ)) ^ 2 / 2 +
                      (u1 : ℝ) / (S : ℝ) + (sig : ℝ) / (S : ℝ))) =
                (2 * (S : ℝ) * (mc : ℝ) ^ 2 + ((u1 : ℝ) + (sig : ℝ)) * (v0 : ℝ) ^ 2 -
                  ((2 * (S : ℝ) + (u1 : ℝ) + (sig : ℝ)) * (d1 : ℝ) ^ 2 +
                    ((u1 : ℝ) + (sig : ℝ)) *
                      (4 * (S : ℝ) * (v1 : ℝ) + 2 * (S : ℝ) * ((u1 : ℝ) + (sig : ℝ))))) /
                  (2 * (S : ℝ) ^ 3) := by
              field_simp [hS_pos.ne'] <;> ring
            have hge0 : 0 ≤ ((mc : ℝ) / (S : ℝ)) ^ 2 -
                ((1 + ((u1 : ℝ) / (S : ℝ) + (sig : ℝ) / (S : ℝ)) / 2) * ((d1 : ℝ) / (S : ℝ)) ^ 2 +
                  ((u1 : ℝ) / (S : ℝ) + (sig : ℝ) / (S : ℝ)) *
                    (2 * ((v1 : ℝ) / (S : ℝ)) - ((v0 : ℝ) / (S : ℝ)) ^ 2 / 2 +
                      (u1 : ℝ) / (S : ℝ) + (sig : ℝ) / (S : ℝ))) := by
              rw [halg]
              have hnum_nn : (0 : ℝ) ≤ 2 * (S : ℝ) * (mc : ℝ) ^ 2 + ((u1 : ℝ) + (sig : ℝ)) * (v0 : ℝ) ^ 2 -
                  ((2 * (S : ℝ) + (u1 : ℝ) + (sig : ℝ)) * (d1 : ℝ) ^ 2 +
                    ((u1 : ℝ) + (sig : ℝ)) *
                      (4 * (S : ℝ) * (v1 : ℝ) + 2 * (S : ℝ) * ((u1 : ℝ) + (sig : ℝ)))) := by linarith
              exact div_nonneg hnum_nn (by positivity)
            linarith
          nlinarith [show 0 ≤ (mc : ℝ) / (S : ℝ) by positivity]
        calc ((2 : ℝ) / ρ) * (‖A - c • (1 : E →L[ℂ] E)‖ / K)
            ≤ (u + (sig : ℝ) / (S : ℝ)) * (zcS / ((sig : ℝ) / (S : ℝ)) + 1) := hx1_le
          _ ≤ ((u1 : ℝ) / (S : ℝ) + (sig : ℝ) / (S : ℝ)) *
                (((mc : ℝ) / (S : ℝ)) / ((sig : ℝ) / (S : ℝ)) + 1) :=
              mul_le_mul (by linarith)
                (by have := div_le_div_of_nonneg_right hzc_le_mc hσ_pos.le; linarith)
                (by positivity) (by positivity)
          _ = (((u1 + sig) * (mc + sig) : ℕ) : ℝ) / ((sig : ℝ) * (S : ℝ)) := by
              push_cast
              have hsig_ne : (sig : ℝ) ≠ 0 := by exact_mod_cast (by omega : sig ≠ 0)
              field_simp [hS_pos.ne', hsig_ne] <;> ring
      unfold checkQuadLeafNat2 at hchk
      dsimp only [S] at hbox
      simp only [Bool.eq_false_iff.mpr ht3, Bool.false_eq_true, ↓reduceIte, hbox, Bool.not_true] at hchk
      by_cases ht4 : Nat.beq tag 4 = true
      · rw [ht4] at hchk; simp only [↓reduceIte] at hchk
        set qfacHi : ℕ := ceilDivNat (yaHi * p3) S
        set x1Hi : ℕ := ceilDivNat ((u1 + p1) * (p2 + p1)) p1
        change (Nat.ble 1 p1 &&
          Nat.ble (2 * (4 * S * S + (2 * S - v0) * (2 * S - v0))) (16 * p3 * p3 + d0 * d0) &&
          Nat.ble ((2 * S + u1 + p1) * d1 * d1 + (u1 + p1) * (4 * S * v1 + 2 * S * (u1 + p1)))
            (2 * S * p2 * p2 + (u1 + p1) * v0 * v0) &&
          Nat.ble (ycHi * S + qfacHi * x1Hi) (4 * S * S)) = true at hchk
        simp only [Bool.and_eq_true, nat_ble_true_iff] at hchk
        rcases hchk with ⟨⟨⟨hsig, hm_ineq⟩, hzc_ineq⟩, hsum_ineq⟩
        have hqf : (ρ / 2) * ‖dividedDiff a c 2‖ ≤ (qfacHi : ℝ) / (S : ℝ) := hmHi_bound p3 hm_ineq
        have hx1 : ((2 : ℝ) / ρ) * (‖A - c • (1 : E →L[ℂ] E)‖ / K) ≤ (x1Hi : ℝ) / (S : ℝ) :=
          hx1Hi_bound p1 p2 hsig hzc_ineq
        clear_value yaHi ycHi qfacHi x1Hi
        have hsum_r : (ycHi : ℝ) / (S : ℝ) +
            ((qfacHi : ℝ) / (S : ℝ)) * ((x1Hi : ℝ) / (S : ℝ)) ≤ 4 := by
          have hc := (by exact_mod_cast hsum_ineq :
            ((ycHi * S + qfacHi * x1Hi : ℕ) : ℝ) ≤ ((4 * S * S : ℕ) : ℝ))
          push_cast at hc
          rw [← sub_nonneg]
          have hrew : (4 : ℝ) - ((ycHi : ℝ) / (S : ℝ) +
              ((qfacHi : ℝ) / (S : ℝ)) * ((x1Hi : ℝ) / (S : ℝ))) =
              (4 * (S : ℝ) * (S : ℝ) - ((ycHi : ℝ) * (S : ℝ) +
                (qfacHi : ℝ) * (x1Hi : ℝ))) / ((S : ℝ) ^ 2) := by
            field_simp [hS_pos.ne'] <;> ring
          rw [hrew]
          have hnum_nn : (0 : ℝ) ≤ 4 * (S : ℝ) * (S : ℝ) - ((ycHi : ℝ) * (S : ℝ) +
              (qfacHi : ℝ) * (x1Hi : ℝ)) := by linarith
          exact div_nonneg hnum_nn (by positivity)
        exact pow_le_of_radA_bound hfac hK1 hρpos (k := 2) (by norm_num)
          (by positivity) hyc_le (by simpa using hqf) (by simpa using hx1) hsum_r
      · rw [Bool.eq_false_iff.mpr ht4] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases ht5 : Nat.beq tag 5 = true
        · rw [ht5] at hchk; simp only [↓reduceIte] at hchk
          set betaHi : ℕ := ceilDivNat (S * (u1 + v1 + p3)) (2 * S - v1)
          set x1Hi : ℕ := ceilDivNat ((u1 + p1) * (p2 + p1)) p1
          set x2Hi : ℕ := ceilDivNat ((u1 + v1 + p3) * (p4 + p3)) p3
          change (Nat.ble 1 d0 && Bool.not (Nat.ble (2 * S) v1) && Nat.ble 1 p1 && Nat.ble 1 p3 &&
            Nat.ble ((2 * S + u1 + p1) * d1 * d1 + (u1 + p1) * (4 * S * v1 + 2 * S * (u1 + p1)))
              (2 * S * p2 * p2 + (u1 + p1) * v0 * v0) &&
            Nat.ble ((S + betaHi) * d1 * d1 + 2 * S * betaHi * ((u1 + p3) - v0)) (S * p4 * p4) &&
            Nat.ble (yaHi * x1Hi + ycHi * x2Hi) (4 * S * d0)) = true at hchk
          simp only [Bool.and_eq_true, nat_ble_true_iff, bool_not_ble_true_iff] at hchk
          rcases hchk with ⟨⟨⟨⟨⟨⟨hd0_ge1, hv1_lt⟩, hsig1⟩, hsig2⟩, hzc_ineq⟩, hza_ineq⟩, hsum_ineq⟩
          have hx1 : ((2 : ℝ) / ρ) * (‖A - c • (1 : E →L[ℂ] E)‖ / K) ≤ (x1Hi : ℝ) / (S : ℝ) :=
            hx1Hi_bound p1 p2 hsig1 hzc_ineq
          clear_value yaHi ycHi x1Hi
          have hv_lt2 : v < 2 := by
            have : (v1 : ℝ) / (S : ℝ) < 2 := by
              rw [div_lt_iff₀ hS_pos]; exact_mod_cast hv1_lt
            linarith
          have hσ2_pos : 0 < (p3 : ℝ) / (S : ℝ) :=
            div_pos (by exact_mod_cast (by omega : 0 < p3)) hS_pos
          obtain ⟨zaS, hza_nn, hza_sq, hx2_le⟩ :=
            radial_c_probe_scaled hfac hK1 hA hca hρpos ha1 (k := 2) (by norm_num)
              (by simpa [v] using hv_lt2) hσ2_pos
          change zaS ^ 2 ≤ (1 + (u + v + (p3 : ℝ) / (S : ℝ)) / (2 - v)) * d ^ 2 +
            (2 * ((u + v + (p3 : ℝ) / (S : ℝ)) / (2 - v))) *
              (u + (p3 : ℝ) / (S : ℝ) - v) at hza_sq
          change ((2 : ℝ) / ρ) * (‖A - a • (1 : E →L[ℂ] E)‖ / K) ≤
            (u + v + (p3 : ℝ) / (S : ℝ)) * (zaS / ((p3 : ℝ) / (S : ℝ)) + 1) at hx2_le
          have hbeta_le : (u + v + (p3 : ℝ) / (S : ℝ)) / (2 - v) ≤ (betaHi : ℝ) / (S : ℝ) := by
            apply le_ceilDivNat_div_scale (by omega)
            have hden_pos : 0 < 2 - (v1 : ℝ) / (S : ℝ) := by
              have : (v1 : ℝ) / (S : ℝ) < 2 := by
                rw [div_lt_iff₀ hS_pos]; exact_mod_cast hv1_lt
              linarith
            have h1 : (u + v + (p3 : ℝ) / (S : ℝ)) / (2 - v) ≤
                ((u1 : ℝ) / (S : ℝ) + (v1 : ℝ) / (S : ℝ) + (p3 : ℝ) / (S : ℝ)) /
                  (2 - (v1 : ℝ) / (S : ℝ)) := by
              have hnum_le : u + v + (p3 : ℝ) / (S : ℝ) ≤
                  (u1 : ℝ) / (S : ℝ) + (v1 : ℝ) / (S : ℝ) + (p3 : ℝ) / (S : ℝ) := by linarith
              exact (div_le_div_of_nonneg_right hnum_le (by linarith)).trans
                (div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith))
            refine h1.trans (le_of_eq ?_)
            push_cast [Nat.cast_sub hv1_lt.le]; field_simp [hS_pos.ne'] <;> ring
          have hza_le_ma : zaS ≤ (p4 : ℝ) / (S : ℝ) := by
            have hsq_le : zaS ^ 2 ≤ ((p4 : ℝ) / (S : ℝ)) ^ 2 := by
              have hlin : u + (p3 : ℝ) / (S : ℝ) - v ≤
                  (((u1 + p3) - v0 : ℕ) : ℝ) / (S : ℝ) := by
                have hsub := nat_sub_cast_ge (u1 + p3) v0
                have h1 : u + (p3 : ℝ) / (S : ℝ) - v ≤
                    ((u1 : ℝ) + (p3 : ℝ) - (v0 : ℝ)) / (S : ℝ) := by
                  have : ((u1 : ℝ) + (p3 : ℝ) - (v0 : ℝ)) / (S : ℝ) =
                      (u1 : ℝ) / (S : ℝ) + (p3 : ℝ) / (S : ℝ) - (v0 : ℝ) / (S : ℝ) := by ring
                  rw [this]; linarith
                refine h1.trans ?_
                exact div_le_div_of_nonneg_right (by push_cast at hsub ⊢; linarith) hS_pos.le
              have hβ_pos : 0 < (u + v + (p3 : ℝ) / (S : ℝ)) / (2 - v) :=
                div_pos (by linarith [show 0 ≤ (u0 : ℝ) / (S : ℝ) by positivity,
                  show 0 ≤ (v0 : ℝ) / (S : ℝ) by positivity]) (by linarith)
              have hd_nn : 0 ≤ d := by dsimp [d]; positivity
              have hd1_sq : d ^ 2 ≤ ((d1 : ℝ) / (S : ℝ)) ^ 2 := by nlinarith
              have hm1 : (1 + (u + v + (p3 : ℝ) / (S : ℝ)) / (2 - v)) * d ^ 2 ≤
                  (1 + (betaHi : ℝ) / (S : ℝ)) * ((d1 : ℝ) / (S : ℝ)) ^ 2 :=
                mul_le_mul (by linarith) hd1_sq (sq_nonneg d) (by positivity)
              have hm2 : (2 * ((u + v + (p3 : ℝ) / (S : ℝ)) / (2 - v))) *
                    (u + (p3 : ℝ) / (S : ℝ) - v) ≤
                  (2 * ((betaHi : ℝ) / (S : ℝ))) * ((((u1 + p3) - v0 : ℕ) : ℝ) / (S : ℝ)) := by
                calc (2 * ((u + v + (p3 : ℝ) / (S : ℝ)) / (2 - v))) *
                      (u + (p3 : ℝ) / (S : ℝ) - v)
                    ≤ (2 * ((u + v + (p3 : ℝ) / (S : ℝ)) / (2 - v))) *
                        ((((u1 + p3) - v0 : ℕ) : ℝ) / (S : ℝ)) :=
                      mul_le_mul_of_nonneg_left hlin (by positivity)
                  _ ≤ (2 * ((betaHi : ℝ) / (S : ℝ))) * ((((u1 + p3) - v0 : ℕ) : ℝ) / (S : ℝ)) :=
                      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              have hza_cast : ((S : ℝ) + (betaHi : ℝ)) * (d1 : ℝ) ^ 2 +
                  2 * (S : ℝ) * (betaHi : ℝ) * (((u1 + p3) - v0 : ℕ) : ℝ) ≤
                  (S : ℝ) * (p4 : ℝ) ^ 2 := by
                have hc : (((S + betaHi) * d1 * d1 + 2 * S * betaHi * ((u1 + p3) - v0) : ℕ) : ℝ) ≤
                    ((S * p4 * p4 : ℕ) : ℝ) := by exact_mod_cast hza_ineq
                push_cast at hc; nlinarith
              have halg : ((p4 : ℝ) / (S : ℝ)) ^ 2 -
                  ((1 + (betaHi : ℝ) / (S : ℝ)) * ((d1 : ℝ) / (S : ℝ)) ^ 2 +
                    (2 * ((betaHi : ℝ) / (S : ℝ))) * ((((u1 + p3) - v0 : ℕ) : ℝ) / (S : ℝ))) =
                  ((S : ℝ) * (p4 : ℝ) ^ 2 -
                    (((S : ℝ) + (betaHi : ℝ)) * (d1 : ℝ) ^ 2 +
                      2 * (S : ℝ) * (betaHi : ℝ) * (((u1 + p3) - v0 : ℕ) : ℝ))) /
                    ((S : ℝ) ^ 3) := by
                field_simp [hS_pos.ne'] <;> ring
              have hnum_nn : (0 : ℝ) ≤ (S : ℝ) * (p4 : ℝ) ^ 2 -
                  (((S : ℝ) + (betaHi : ℝ)) * (d1 : ℝ) ^ 2 +
                    2 * (S : ℝ) * (betaHi : ℝ) * (((u1 + p3) - v0 : ℕ) : ℝ)) := by linarith
              have hge0 := div_nonneg hnum_nn (by positivity : (0 : ℝ) ≤ (S : ℝ) ^ 3)
              rw [← halg] at hge0
              linarith
            nlinarith [show 0 ≤ (p4 : ℝ) / (S : ℝ) by positivity]
          have hx2 : ((2 : ℝ) / ρ) * (‖A - a • (1 : E →L[ℂ] E)‖ / K) ≤
              (x2Hi : ℝ) / (S : ℝ) := by
            apply le_ceilDivNat_div_scale hsig2
            calc ((2 : ℝ) / ρ) * (‖A - a • (1 : E →L[ℂ] E)‖ / K)
                ≤ (u + v + (p3 : ℝ) / (S : ℝ)) * (zaS / ((p3 : ℝ) / (S : ℝ)) + 1) := hx2_le
              _ ≤ ((u1 : ℝ) / (S : ℝ) + (v1 : ℝ) / (S : ℝ) + (p3 : ℝ) / (S : ℝ)) *
                    (((p4 : ℝ) / (S : ℝ)) / ((p3 : ℝ) / (S : ℝ)) + 1) :=
                  mul_le_mul (by linarith)
                    (by have := div_le_div_of_nonneg_right hza_le_ma hσ2_pos.le; linarith)
                    (by positivity) (by positivity)
              _ = (((u1 + v1 + p3) * (p4 + p3) : ℕ) : ℝ) / ((p3 : ℝ) * (S : ℝ)) := by
                  push_cast
                  have hp3_ne : (p3 : ℝ) ≠ 0 := by exact_mod_cast (by omega : p3 ≠ 0)
                  field_simp [hS_pos.ne', hp3_ne] <;> ring
          clear_value betaHi x2Hi
          have hsum_r : ((yaHi : ℝ) / (S : ℝ)) * ((x1Hi : ℝ) / (S : ℝ)) +
              ((ycHi : ℝ) / (S : ℝ)) * ((x2Hi : ℝ) / (S : ℝ)) ≤
              4 * ((d0 : ℝ) / (S : ℝ)) := by
            have hc := (by exact_mod_cast hsum_ineq :
              ((yaHi * x1Hi + ycHi * x2Hi : ℕ) : ℝ) ≤ ((4 * S * d0 : ℕ) : ℝ))
            push_cast at hc
            rw [← sub_nonneg]
            have hrew : 4 * ((d0 : ℝ) / (S : ℝ)) -
                (((yaHi : ℝ) / (S : ℝ)) * ((x1Hi : ℝ) / (S : ℝ)) +
                ((ycHi : ℝ) / (S : ℝ)) * ((x2Hi : ℝ) / (S : ℝ))) =
                (4 * (S : ℝ) * (d0 : ℝ) -
                  ((yaHi : ℝ) * (x1Hi : ℝ) + (ycHi : ℝ) * (x2Hi : ℝ))) / ((S : ℝ) ^ 2) := by
              field_simp [hS_pos.ne'] <;> ring
            rw [hrew]
            have hnum_nn : (0 : ℝ) ≤ 4 * (S : ℝ) * (d0 : ℝ) -
                ((yaHi : ℝ) * (x1Hi : ℝ) + (ycHi : ℝ) * (x2Hi : ℝ)) := by linarith
            exact div_nonneg hnum_nn (by positivity)
          exact pow_le_of_twoRay_bound hfac hK1 hρpos (k := 2) (by norm_num)
            (div_pos (by exact_mod_cast (by omega : 0 < d0)) hS_pos)
            (by simpa [d] using hd0) (by positivity) (by positivity)
            hya_le hyc_le (by simpa using hx1) (by simpa using hx2) hsum_r
        · rw [Bool.eq_false_iff.mpr ht5] at hchk
          simp only [Bool.false_eq_true, ↓reduceIte] at hchk
          by_cases ht6 : Nat.beq tag 6 = true
          · rw [ht6] at hchk; simp only [↓reduceIte] at hchk
            set qfacHi : ℕ := ceilDivNat (yaHi * p4) S
            set numHm : ℕ := ceilDivNat (8 * S * v1 + d1 * d1 - 2 * v0 * v0) (8 * S)
            set hmHi : ℕ := u1 + ceilDivNat (S * numHm) (S + p1) + p2
            set mOpHi : ℕ := ceilDivNat (4 * hmHi * hmHi + d1 * d1) (4 * p2) + hmHi
            set subHi : ℕ := ceilDivNat (qfacHi * (2 * S * mOpHi - d0 * p3)) (2 * S * S)
            set remLo : ℕ := 4 * S - subHi
            change (Nat.ble 1 p1 && Nat.ble 1 p2 &&
              Nat.ble (2 * (4 * S * S + (2 * S - v0) * (2 * S - v0))) (16 * p4 * p4 + d0 * d0) &&
              Nat.ble (16 * p1 * p1 + d1 * d1) (2 * (4 * S * S + (2 * S - v1) * (2 * S - v1))) &&
              Nat.ble (d1 * p3) (2 * S * mOpHi) &&
              Nat.ble subHi (4 * S) &&
              Nat.ble ((yaHi * yaHi + ycHi * ycHi) * (S * S + p3 * p3))
                (2 * S * S * remLo * remLo)) = true at hchk
            simp only [Bool.and_eq_true, nat_ble_true_iff] at hchk
            rcases hchk with ⟨⟨⟨⟨⟨⟨hmLo1, hsigm1⟩, hm_ineq⟩, hmlo_ineq⟩, htmax_ineq⟩, hsub_ineq⟩, hcs_ineq⟩
            have hqf : (ρ / 2) * ‖dividedDiff a c 2‖ ≤ (qfacHi : ℝ) / (S : ℝ) :=
              hmHi_bound p4 hm_ineq
            clear_value yaHi ycHi qfacHi
            set m : ℂ := (a + c) / 2
            have hmlo_sq_bound : ((p1 : ℝ) / (S : ℝ)) ^ 2 ≤ (‖m‖ / ρ) ^ 2 := by
              have hpar := complex_parallelogram_sq a c
              change ‖a + c‖ ^ 2 + ‖a - c‖ ^ 2 = 2 * (ρ ^ 2 + ‖c‖ ^ 2) at hpar
              have hm2 : a + c = (2 : ℂ) * m := by dsimp [m]; ring
              have hd_eq : ‖a - c‖ = (ρ / 2) * d := by dsimp [d]; field_simp [hρpos.ne']
              rw [hm2, norm_mul, Complex.norm_ofNat, mul_pow, hc_eq, hd_eq] at hpar
              have h4m : 4 * ‖m‖ ^ 2 = 2 * (ρ ^ 2 + (ρ * (2 - v) / 2) ^ 2) - (ρ / 2 * d) ^ 2 := by
                linarith
              have hmsq_eq : (‖m‖ / ρ) ^ 2 = (1 + (1 - v / 2) ^ 2) / 2 - d ^ 2 / 16 := by
                have hdiv : (‖m‖ / ρ) ^ 2 = 4 * ‖m‖ ^ 2 / (4 * ρ ^ 2) := by
                  field_simp [hρpos.ne'] <;> ring
                rw [hdiv, h4m]; field_simp [hρpos.ne'] <;> ring
              have hmlo_cast : 16 * (p1 : ℝ) ^ 2 + (d1 : ℝ) ^ 2 ≤
                  2 * (4 * (S : ℝ) ^ 2 + (2 * (S : ℝ) - (v1 : ℝ)) ^ 2) := by
                have hc : ((16 * p1 * p1 + d1 * d1 : ℕ) : ℝ) ≤
                    ((2 * (4 * S * S + (2 * S - v1) * (2 * S - v1)) : ℕ) : ℝ) := by
                  exact_mod_cast hmlo_ineq
                push_cast [Nat.cast_sub hv1_max] at hc
                nlinarith
              rw [hmsq_eq]
              have hv1_sub : ((2 * (S : ℝ) - (v1 : ℝ)) / (2 * (S : ℝ))) ^ 2 ≤ (1 - v / 2) ^ 2 := by
                have h1 : 0 ≤ (2 * (S : ℝ) - (v1 : ℝ)) / (2 * (S : ℝ)) := by
                  have : (v1 : ℝ) ≤ 2 * (S : ℝ) := by exact_mod_cast hv1_max
                  exact div_nonneg (by linarith) (by positivity)
                have h2 : (2 * (S : ℝ) - (v1 : ℝ)) / (2 * (S : ℝ)) ≤ 1 - v / 2 := by
                  rw [div_le_iff₀ (by positivity)]
                  have := (le_div_iff₀ hS_pos).mp hv1; linarith
                nlinarith
              have hd1_sq : d ^ 2 ≤ ((d1 : ℝ) / (S : ℝ)) ^ 2 := by
                nlinarith [show 0 ≤ d by dsimp [d]; positivity]
              have halg : (1 + ((2 * (S : ℝ) - (v1 : ℝ)) / (2 * (S : ℝ))) ^ 2) / 2 -
                  ((d1 : ℝ) / (S : ℝ)) ^ 2 / 16 - ((p1 : ℝ) / (S : ℝ)) ^ 2 =
                  (2 * (4 * (S : ℝ) ^ 2 + (2 * (S : ℝ) - (v1 : ℝ)) ^ 2) -
                    (16 * (p1 : ℝ) ^ 2 + (d1 : ℝ) ^ 2)) / (16 * (S : ℝ) ^ 2) := by
                field_simp [hS_pos.ne'] <;> ring
              have hnum_nn : (0 : ℝ) ≤ 2 * (4 * (S : ℝ) ^ 2 + (2 * (S : ℝ) - (v1 : ℝ)) ^ 2) -
                  (16 * (p1 : ℝ) ^ 2 + (d1 : ℝ) ^ 2) := by linarith
              have hge0 := div_nonneg hnum_nn (by positivity : (0 : ℝ) ≤ 16 * (S : ℝ) ^ 2)
              rw [← halg] at hge0
              linarith
            have hm_pos : 0 < ‖m‖ := by
              have hp1_pos : 0 < (p1 : ℝ) / (S : ℝ) :=
                div_pos (by exact_mod_cast (by omega : 0 < p1)) hS_pos
              have : 0 < (‖m‖ / ρ) ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hp1_pos) hmlo_sq_bound
              by_contra h0
              have hm0 : ‖m‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg m)
              rw [hm0] at this; norm_num at this
            have hmLo_le : (p1 : ℝ) / (S : ℝ) ≤ ‖m‖ / ρ := by
              nlinarith [show 0 ≤ ‖m‖ / ρ by positivity,
                show 0 ≤ (p1 : ℝ) / (S : ℝ) by positivity]
            have hσm_pos : 0 < (p2 : ℝ) / (S : ℝ) :=
              div_pos (by exact_mod_cast (by omega : 0 < p2)) hS_pos
            obtain ⟨_, hm_gap, hmOp_actual⟩ :=
              midpoint_probe_scaled hfac hK1 hA hca hρpos ha1 (k := 2) (by norm_num)
                hm_pos hσm_pos
            change (2 : ℝ) * (1 - (‖m‖ / ρ) ^ 2) =
              v - v ^ 2 / (2 * (2 : ℝ)) + d ^ 2 / (4 * (2 : ℝ)) at hm_gap
            change ((2 : ℝ) / ρ) * (‖A - m • (1 : E →L[ℂ] E)‖ / K) ≤
              ((u + (2 : ℝ) * (1 - ‖m‖ / ρ) + (p2 : ℝ) / (S : ℝ)) ^ 2 + d ^ 2 / 4) /
                ((p2 : ℝ) / (S : ℝ)) +
                (u + (2 : ℝ) * (1 - ‖m‖ / ρ) + (p2 : ℝ) / (S : ℝ)) at hmOp_actual
            have hnumHm_le : (2 : ℝ) * (1 - (‖m‖ / ρ) ^ 2) ≤ (numHm : ℝ) / (S : ℝ) := by
              apply le_ceilDivNat_div_scale (Nat.succ_le_of_lt (by positivity))
              rw [hm_gap]
              have hv0_sq : ((v0 : ℝ) / (S : ℝ)) ^ 2 ≤ v ^ 2 := by
                nlinarith [show 0 ≤ (v0 : ℝ) / (S : ℝ) by positivity]
              have hd1_sq : d ^ 2 ≤ ((d1 : ℝ) / (S : ℝ)) ^ 2 := by
                nlinarith [show 0 ≤ d by dsimp [d]; positivity]
              have hsub_nat : 2 * v0 * v0 ≤ 8 * S * v1 + d1 * d1 := by nlinarith
              have h1 : v - v ^ 2 / (2 * (2 : ℝ)) + d ^ 2 / (4 * (2 : ℝ)) ≤
                  (v1 : ℝ) / (S : ℝ) - ((v0 : ℝ) / (S : ℝ)) ^ 2 / 4 +
                    ((d1 : ℝ) / (S : ℝ)) ^ 2 / 8 := by linarith
              refine h1.trans (le_of_eq ?_)
              push_cast [Nat.cast_sub hsub_nat]; field_simp [hS_pos.ne'] <;> ring
            have hhm_le : u + (2 : ℝ) * (1 - ‖m‖ / ρ) + (p2 : ℝ) / (S : ℝ) ≤
                (hmHi : ℝ) / (S : ℝ) := by
              have hgap_eq : (2 : ℝ) * (1 - ‖m‖ / ρ) =
                  ((2 : ℝ) * (1 - (‖m‖ / ρ) ^ 2)) / (1 + ‖m‖ / ρ) := by
                field_simp [(show 0 < 1 + ‖m‖ / ρ by positivity).ne'] <;> ring
              have hm_le_ρ : ‖m‖ ≤ ρ := by
                dsimp [m]; rw [norm_div, Complex.norm_ofNat]; linarith [norm_add_le a c]
              have h1m_nn : 0 ≤ (2 : ℝ) * (1 - (‖m‖ / ρ) ^ 2) := by
                have : (‖m‖ / ρ) ^ 2 ≤ 1 := by
                  nlinarith [(div_le_one hρpos).mpr hm_le_ρ, show 0 ≤ ‖m‖ / ρ by positivity]
                linarith
              have hstep : (2 : ℝ) * (1 - ‖m‖ / ρ) ≤
                  (ceilDivNat (S * numHm) (S + p1) : ℝ) / (S : ℝ) := by
                apply le_ceilDivNat_div_scale (Nat.succ_le_of_lt (by positivity))
                rw [hgap_eq]
                calc ((2 : ℝ) * (1 - (‖m‖ / ρ) ^ 2)) / (1 + ‖m‖ / ρ)
                    ≤ ((numHm : ℝ) / (S : ℝ)) / (1 + (p1 : ℝ) / (S : ℝ)) := by
                      exact (div_le_div_of_nonneg_right hnumHm_le (by positivity)).trans
                        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
                  _ = ((S * numHm : ℕ) : ℝ) / (((S + p1 : ℕ) : ℝ) * (S : ℝ)) := by
                      push_cast
                      field_simp [hS_pos.ne', (show (S : ℝ) + (p1 : ℝ) ≠ 0 by positivity)] <;> ring
              have hhm_split : (hmHi : ℝ) / (S : ℝ) =
                  (u1 : ℝ) / (S : ℝ) + (ceilDivNat (S * numHm) (S + p1) : ℝ) / (S : ℝ) +
                    (p2 : ℝ) / (S : ℝ) := by
                dsimp [hmHi]; push_cast; ring
              rw [hhm_split]; linarith
            have hmOp_le : ((2 : ℝ) / ρ) * (‖A - m • (1 : E →L[ℂ] E)‖ / K) ≤
                (mOpHi : ℝ) / (S : ℝ) := by
              have hhm_nn : 0 ≤ u + (2 : ℝ) * (1 - ‖m‖ / ρ) + (p2 : ℝ) / (S : ℝ) := by
                have hm_le_ρ : ‖m‖ ≤ ρ := by
                  dsimp [m]; rw [norm_div, Complex.norm_ofNat]; linarith [norm_add_le a c]
                have : ‖m‖ / ρ ≤ 1 := (div_le_one hρpos).mpr hm_le_ρ
                linarith
              have hd1_sq : d ^ 2 ≤ ((d1 : ℝ) / (S : ℝ)) ^ 2 := by
                nlinarith [show 0 ≤ d by dsimp [d]; positivity]
              have hfrac_le : ((u + (2 : ℝ) * (1 - ‖m‖ / ρ) + (p2 : ℝ) / (S : ℝ)) ^ 2 + d ^ 2 / 4) /
                    ((p2 : ℝ) / (S : ℝ)) ≤
                  (ceilDivNat (4 * hmHi * hmHi + d1 * d1) (4 * p2) : ℝ) / (S : ℝ) := by
                apply le_ceilDivNat_div_scale (by omega)
                calc ((u + (2 : ℝ) * (1 - ‖m‖ / ρ) + (p2 : ℝ) / (S : ℝ)) ^ 2 + d ^ 2 / 4) /
                      ((p2 : ℝ) / (S : ℝ))
                    ≤ (((hmHi : ℝ) / (S : ℝ)) ^ 2 + ((d1 : ℝ) / (S : ℝ)) ^ 2 / 4) /
                        ((p2 : ℝ) / (S : ℝ)) := by
                      refine div_le_div_of_nonneg_right ?_ hσm_pos.le
                      nlinarith
                  _ = ((4 * hmHi * hmHi + d1 * d1 : ℕ) : ℝ) /
                        (((4 * p2 : ℕ) : ℝ) * (S : ℝ)) := by
                      push_cast
                      have hp2_ne : (p2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : p2 ≠ 0)
                      field_simp [hS_pos.ne', hp2_ne] <;> ring
              have hmOp_split : (mOpHi : ℝ) / (S : ℝ) =
                  (ceilDivNat (4 * hmHi * hmHi + d1 * d1) (4 * p2) : ℝ) / (S : ℝ) +
                    (hmHi : ℝ) / (S : ℝ) := by
                dsimp [mOpHi]; push_cast; ring
              rw [hmOp_split]; linarith
            clear_value numHm hmHi mOpHi
            have htmax_r : ((d1 : ℝ) / (S : ℝ)) * ((p3 : ℝ) / (S : ℝ)) ≤
                2 * ((mOpHi : ℝ) / (S : ℝ)) := by
              have hc := (by exact_mod_cast htmax_ineq :
                ((d1 * p3 : ℕ) : ℝ) ≤ ((2 * S * mOpHi : ℕ) : ℝ))
              push_cast at hc
              rw [← sub_nonneg]
              have hrew : 2 * ((mOpHi : ℝ) / (S : ℝ)) -
                  ((d1 : ℝ) / (S : ℝ)) * ((p3 : ℝ) / (S : ℝ)) =
                  (2 * (S : ℝ) * (mOpHi : ℝ) - (d1 : ℝ) * (p3 : ℝ)) / ((S : ℝ) ^ 2) := by
                field_simp [hS_pos.ne'] <;> ring
              rw [hrew]
              have hnum_nn : (0 : ℝ) ≤ 2 * (S : ℝ) * (mOpHi : ℝ) - (d1 : ℝ) * (p3 : ℝ) := by linarith
              exact div_nonneg hnum_nn (by positivity)
            have hd0p3_le : d0 * p3 ≤ 2 * S * mOpHi :=
              le_trans (Nat.mul_le_mul_right p3 hd01) htmax_ineq
            have hsub_r : ((qfacHi : ℝ) / (S : ℝ)) *
                ((mOpHi : ℝ) / (S : ℝ) - ((d0 : ℝ) / (S : ℝ)) * ((p3 : ℝ) / (S : ℝ)) / 2) ≤
                (subHi : ℝ) / (S : ℝ) := by
              apply le_ceilDivNat_div_scale (Nat.succ_le_of_lt (by positivity))
              refine le_of_eq ?_
              push_cast [Nat.cast_sub hd0p3_le]; field_simp [hS_pos.ne'] <;> ring
            have hrem_le_r : (remLo : ℝ) / (S : ℝ) +
                ((qfacHi : ℝ) / (S : ℝ)) *
                  ((mOpHi : ℝ) / (S : ℝ) - ((d0 : ℝ) / (S : ℝ)) * ((p3 : ℝ) / (S : ℝ)) / 2) ≤
                4 := by
              have hrem_eq : (remLo : ℝ) / (S : ℝ) = 4 - (subHi : ℝ) / (S : ℝ) := by
                dsimp [remLo]; push_cast [Nat.cast_sub hsub_ineq]
                field_simp [hS_pos.ne'] <;> ring
              linarith
            clear_value subHi remLo
            have hcs_r : ((((yaHi : ℝ) / (S : ℝ)) ^ 2 + ((ycHi : ℝ) / (S : ℝ)) ^ 2) / 2) *
                (1 + ((p3 : ℝ) / (S : ℝ)) ^ 2) ≤ ((remLo : ℝ) / (S : ℝ)) ^ 2 := by
              have hc := (by exact_mod_cast hcs_ineq :
                (((yaHi * yaHi + ycHi * ycHi) * (S * S + p3 * p3) : ℕ) : ℝ) ≤
                  ((2 * S * S * remLo * remLo : ℕ) : ℝ))
              push_cast at hc
              rw [← sub_nonneg]
              have hrew : ((remLo : ℝ) / (S : ℝ)) ^ 2 -
                  ((((yaHi : ℝ) / (S : ℝ)) ^ 2 + ((ycHi : ℝ) / (S : ℝ)) ^ 2) / 2) *
                    (1 + ((p3 : ℝ) / (S : ℝ)) ^ 2) =
                  (2 * (S : ℝ) * (S : ℝ) * (remLo : ℝ) * (remLo : ℝ) -
                    ((yaHi : ℝ) * (yaHi : ℝ) + (ycHi : ℝ) * (ycHi : ℝ)) *
                      ((S : ℝ) * (S : ℝ) + (p3 : ℝ) * (p3 : ℝ))) /
                    (2 * (S : ℝ) ^ 4) := by
                field_simp [hS_pos.ne'] <;> ring
              rw [hrew]
              have hnum_nn : (0 : ℝ) ≤ 2 * (S : ℝ) * (S : ℝ) * (remLo : ℝ) * (remLo : ℝ) -
                  ((yaHi : ℝ) * (yaHi : ℝ) + (ycHi : ℝ) * (ycHi : ℝ)) *
                    ((S : ℝ) * (S : ℝ) + (p3 : ℝ) * (p3 : ℝ)) := by linarith
              exact div_nonneg hnum_nn (by positivity)
            exact pow_le_of_midCS_bound hfac hK1 hρpos (k := 2) (by norm_num)
              (by simpa [d] using hd0) (by simpa [d] using hd1)
              (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
              hya_le hyc_le (by simpa using hqf) (by simpa [m] using hmOp_le)
              htmax_r hrem_le_r hcs_r
          · rw [Bool.eq_false_iff.mpr ht6] at hchk; simp at hchk
    · unfold checkQuadLeafNat2 at hchk
      dsimp only [S] at hbox
      simp [Bool.eq_false_iff.mpr ht3, Bool.eq_false_iff.mpr hbox] at hchk

set_option maxHeartbeats 3200000 in
/-- Soundness of `checkQuadLeafNat3` for all `k ≥ 3`. -/
private theorem checkQuadLeafNat3_sound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a c : ℂ} {K : ℝ} {k : ℕ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K)
    (hca : ‖c‖ ≤ ‖a‖) (hρpos : 0 < ‖a‖) (ha1 : ‖a‖ < 1) (hk : 3 ≤ k) :
    let ρ := ‖a‖
    let u := (k : ℝ) * (1 - ρ) / ρ
    let v := (k : ℝ) * (ρ - ‖c‖) / ρ
    let d := (k : ℝ) * ‖a - c‖ / ρ
    ∀ u0 u1 v0 v1 d0 d1 tag p1 p2 p3 p4 fl,
      checkQuadLeafNat3 u0 u1 v0 v1 d0 d1 tag p1 p2 p3 p4 fl = true →
      (u0 : ℝ) / (quadScale : ℝ) ≤ u → u ≤ (u1 : ℝ) / (quadScale : ℝ) →
      (v0 : ℝ) / (quadScale : ℝ) ≤ v → v ≤ (v1 : ℝ) / (quadScale : ℝ) →
      (d0 : ℝ) / (quadScale : ℝ) ≤ d → d ≤ (d1 : ℝ) / (quadScale : ℝ) →
      ‖A ^ k‖ ≤ 4 * K := by
  dsimp only
  set ρ : ℝ := ‖a‖
  set u : ℝ := (k : ℝ) * (1 - ρ) / ρ
  set v : ℝ := (k : ℝ) * (ρ - ‖c‖) / ρ
  set d : ℝ := (k : ℝ) * ‖a - c‖ / ρ
  set S : ℕ := quadScale
  have hS_pos : (0 : ℝ) < (S : ℝ) := quadScale_pos
  have hS_pos_nat : 0 < S := by dsimp [S, quadScale]; norm_num
  have hS_ge1 : 1 ≤ S := hS_pos_nat
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hv_nn : 0 ≤ v := div_nonneg (mul_nonneg hk_pos.le (by linarith)) hρpos.le
  have hvk : v ≤ (k : ℝ) := by
    dsimp [v]; rw [div_le_iff₀ hρpos]; nlinarith [norm_nonneg c]
  have hv_le_d : v ≤ d := by
    dsimp [v, d]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_sub_norm_le a c) hk_pos.le) hρpos.le
  intro u0 u1 v0 v1 d0 d1 tag p1 p2 p3 p4 fl hchk hu0 hu1 hv0 hv1 hd0 hd1
  by_cases ht3 : Nat.beq tag 3 = true
  · unfold checkQuadLeafNat3 at hchk
    simp only [ht3, ↓reduceIte] at hchk
    have hlt : d1 < v0 := bool_not_ble_true_iff.mp hchk
    have hlt_r : (d1 : ℝ) / (S : ℝ) < (v0 : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hlt) hS_pos
    linarith
  · by_cases hbox : (Nat.ble u0 u1 && Nat.ble u1 (3 * S) && Nat.ble v0 v1 &&
        Nat.ble v1 (4 * S) && Nat.ble d0 d1 && Nat.ble d1 (4 * S)) = true
    · have hbox' := hbox
      simp only [Bool.and_eq_true, nat_ble_true_iff] at hbox'
      rcases hbox' with ⟨⟨⟨⟨⟨hu01, _⟩, hv01⟩, _⟩, hd01⟩, _⟩
      set u3 : ℕ := 3 * S + u0
      have hu3_pos_nat : 0 < u3 := by dsimp [u3]; positivity
      set yaHi : ℕ := ceilDivNat (27 * S * S * S * S) (u3 * u3 * u3)
      set ycHi : ℕ := ceilDivNat (6 * S * S * S * yaHi)
        (6 * S * S * S + 6 * S * S * v0 + 3 * S * v0 * v0 + v0 * v0 * v0)
      have hya_le : ρ ^ k ≤ (yaHi : ℝ) / (S : ℝ) := by
        apply le_ceilDivNat_div_scale (Nat.succ_le_of_lt (by positivity))
        have h1 := pow_le_twentySeven_div_cube hk hρpos ha1
        have h3u0 : 3 + (u0 : ℝ) / (S : ℝ) ≤ 3 + u := by linarith
        have h3u0_pos : 0 < 3 + (u0 : ℝ) / (S : ℝ) := by positivity
        calc ρ ^ k ≤ 27 / (3 + u) ^ 3 := h1
          _ ≤ 27 / (3 + (u0 : ℝ) / (S : ℝ)) ^ 3 :=
              div_le_div_of_nonneg_left (by norm_num) (pow_pos h3u0_pos 3)
                (pow_le_pow_left₀ h3u0_pos.le h3u0 3)
          _ = ((27 * S * S * S * S : ℕ) : ℝ) / (((u3 * u3 * u3 : ℕ) : ℝ) * (S : ℝ)) := by
              dsimp [u3]; push_cast; field_simp [hS_pos.ne'] <;> ring
      have hc_eq : ‖c‖ = ρ * (1 - v / (k : ℝ)) := by
        dsimp [v]; field_simp [hρpos.ne', hk_pos.ne'] <;> ring
      have hyc_le : ‖c‖ ^ k ≤ (ycHi : ℝ) / (S : ℝ) := by
        apply le_ceilDivNat_div_scale (Nat.succ_le_of_lt (by positivity))
        rw [hc_eq, mul_pow]
        have hsub := one_sub_div_pow_le_inv_cubic (by omega : 2 ≤ k) hv_nn hvk
        have hv0_nn : 0 ≤ (v0 : ℝ) / (S : ℝ) := by positivity
        have hden_mon : 1 + (v0 : ℝ) / (S : ℝ) + ((v0 : ℝ) / (S : ℝ)) ^ 2 / 2 +
            ((v0 : ℝ) / (S : ℝ)) ^ 3 / 6 ≤ 1 + v + v ^ 2 / 2 + v ^ 3 / 6 := by
          have h2 : ((v0 : ℝ) / (S : ℝ)) ^ 2 ≤ v ^ 2 := by nlinarith
          have h3 : ((v0 : ℝ) / (S : ℝ)) ^ 3 ≤ v ^ 3 :=
            pow_le_pow_left₀ hv0_nn hv0 3
          linarith
        calc ρ ^ k * (1 - v / (k : ℝ)) ^ k
            ≤ ((yaHi : ℝ) / (S : ℝ)) * (1 / (1 + v + v ^ 2 / 2 + v ^ 3 / 6)) :=
              mul_le_mul hya_le hsub (pow_nonneg (by
                have : v / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hvk; linarith) k) (by positivity)
          _ ≤ ((yaHi : ℝ) / (S : ℝ)) *
                (1 / (1 + (v0 : ℝ) / (S : ℝ) + ((v0 : ℝ) / (S : ℝ)) ^ 2 / 2 +
                  ((v0 : ℝ) / (S : ℝ)) ^ 3 / 6)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left zero_le_one (by positivity) hden_mon) (by positivity)
          _ = ((6 * S * S * S * yaHi : ℕ) : ℝ) /
                (((6 * S * S * S + 6 * S * S * v0 + 3 * S * v0 * v0 + v0 * v0 * v0 : ℕ) : ℝ) *
                  (S : ℝ)) := by
              push_cast; field_simp [hS_pos.ne'] <;> ring
      have hqf_bound : ∀ useDiv : Bool,
          (if useDiv then Nat.ble 1 d0 else true) = true →
          (ρ / (k : ℝ)) * ‖dividedDiff a c k‖ ≤
            ((if useDiv then ceilDivNat (2 * S * yaHi) d0
              else ceilDivNat (yaHi * (3 * S + v0)) (3 * S + 2 * v0) : ℕ) : ℝ) / (S : ℝ) := by
        intro useDiv hdivOk
        cases useDiv with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply le_ceilDivNat_div_scale (Nat.succ_le_of_lt (by positivity))
          have hpair := dividedDiff_pairing_bound hk hρpos hca
          have hv_mon : 1 + (2 / 3) * ((v0 : ℝ) / (S : ℝ)) ≤ 1 + (2 / 3) * v := by linarith
          calc (ρ / (k : ℝ)) * ‖dividedDiff a c k‖
              ≤ ρ ^ k * (1 + 1 / (1 + (2 / 3) * v)) / 2 := hpair
            _ ≤ ((yaHi : ℝ) / (S : ℝ)) *
                  (1 + 1 / (1 + (2 / 3) * ((v0 : ℝ) / (S : ℝ)))) / 2 := by
                have h1 : 1 / (1 + (2 / 3) * v) ≤
                    1 / (1 + (2 / 3) * ((v0 : ℝ) / (S : ℝ))) :=
                  div_le_div_of_nonneg_left zero_le_one (by positivity) hv_mon
                have h2 := mul_le_mul hya_le (by linarith :
                  1 + 1 / (1 + (2 / 3) * v) ≤ 1 + 1 / (1 + (2 / 3) * ((v0 : ℝ) / (S : ℝ))))
                  (by positivity) (by positivity)
                linarith
            _ = ((yaHi * (3 * S + v0) : ℕ) : ℝ) /
                  (((3 * S + 2 * v0 : ℕ) : ℝ) * (S : ℝ)) := by
                push_cast
                have hden_ne : 3 * (S : ℝ) + 2 * (v0 : ℝ) ≠ 0 := by positivity
                field_simp [hS_pos.ne', hden_ne] <;> ring
        | true =>
          simp only [↓reduceIte] at hdivOk ⊢
          have hd0_ge1 : 1 ≤ d0 := nat_ble_true_iff.mp hdivOk
          apply le_ceilDivNat_div_scale hd0_ge1
          have hd0_pos : 0 < (d0 : ℝ) / (S : ℝ) :=
            div_pos (by exact_mod_cast (by omega : 0 < d0)) hS_pos
          have hd_pos : 0 < d := lt_of_lt_of_le hd0_pos hd0
          have hD_pos : 0 < ‖a - c‖ := by
            by_contra h0
            have hD0 : ‖a - c‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
            have : d = 0 := by dsimp [d]; rw [hD0]; simp
            linarith
          have hne : a ≠ c := fun heq => hD_pos.ne' (by simp [heq])
          have hq2 := norm_dividedDiff_le_div le_rfl hca hne k
          calc (ρ / (k : ℝ)) * ‖dividedDiff a c k‖
              ≤ (ρ / (k : ℝ)) * (2 * ρ ^ k / ‖a - c‖) :=
                mul_le_mul_of_nonneg_left hq2 (by positivity)
            _ = 2 * ρ ^ k / d := by
                dsimp [d]; field_simp [hρpos.ne', hk_pos.ne', hD_pos.ne'] <;> ring
            _ ≤ 2 * ((yaHi : ℝ) / (S : ℝ)) / ((d0 : ℝ) / (S : ℝ)) := by
                have h1 : 2 * ρ ^ k ≤ 2 * ((yaHi : ℝ) / (S : ℝ)) := by linarith
                exact (div_le_div_of_nonneg_right h1 hd_pos.le).trans
                  (div_le_div_of_nonneg_left (by positivity) hd0_pos hd0)
            _ = ((2 * S * yaHi : ℕ) : ℝ) / ((d0 : ℝ) * (S : ℝ)) := by
                push_cast
                have hd0_ne : (d0 : ℝ) ≠ 0 := by exact_mod_cast (by omega : d0 ≠ 0)
                field_simp [hS_pos.ne', hd0_ne] <;> ring
      have hx1Hi_bound : ∀ sig mc : ℕ, 1 ≤ sig →
          (3 * S + u1 + sig) * d1 * d1 + 3 * S * (u1 + sig) * (2 * v1 + u1 + sig) ≤
            3 * S * mc * mc →
          ((k : ℝ) / ρ) * (‖A - c • (1 : E →L[ℂ] E)‖ / K) ≤
            (ceilDivNat ((u1 + sig) * (mc + sig)) sig : ℝ) / (S : ℝ) := by
        intro sig mc hsig hzc_ineq
        apply le_ceilDivNat_div_scale hsig
        have hσ_pos : 0 < (sig : ℝ) / (S : ℝ) :=
          div_pos (by exact_mod_cast (by omega : 0 < sig)) hS_pos
        obtain ⟨zcS, hzc_nn, hzc_sq, hx1_le⟩ :=
          radial_a_probe_scaled hfac hK1 hA hρpos ha1 (by omega : 2 ≤ k) hσ_pos
        change zcS ^ 2 = (1 + (u + (sig : ℝ) / (S : ℝ)) / (k : ℝ)) * d ^ 2 +
          (u + (sig : ℝ) / (S : ℝ)) *
            (2 * v - v ^ 2 / (k : ℝ) + u + (sig : ℝ) / (S : ℝ)) at hzc_sq
        change ((k : ℝ) / ρ) * (‖A - c • (1 : E →L[ℂ] E)‖ / K) ≤
          (u + (sig : ℝ) / (S : ℝ)) * (zcS / ((sig : ℝ) / (S : ℝ)) + 1) at hx1_le
        have hzc_le_mc : zcS ≤ (mc : ℝ) / (S : ℝ) := by
          have hsq_le : zcS ^ 2 ≤ ((mc : ℝ) / (S : ℝ)) ^ 2 := by
            rw [hzc_sq]
            have hu_nn : 0 ≤ u := by dsimp [u]; positivity
            have hd_nn : 0 ≤ d := by dsimp [d]; positivity
            have hd1_sq : d ^ 2 ≤ ((d1 : ℝ) / (S : ℝ)) ^ 2 := by nlinarith
            have h1k_le : (u + (sig : ℝ) / (S : ℝ)) / (k : ℝ) ≤
                ((u1 : ℝ) / (S : ℝ) + (sig : ℝ) / (S : ℝ)) / 3 := by
              calc (u + (sig : ℝ) / (S : ℝ)) / (k : ℝ)
                  ≤ (u + (sig : ℝ) / (S : ℝ)) / 3 :=
                    div_le_div_of_nonneg_left (by positivity) (by norm_num) hk3
                _ ≤ ((u1 : ℝ) / (S : ℝ) + (sig : ℝ) / (S : ℝ)) / 3 := by linarith
            have hm1 : (1 + (u + (sig : ℝ) / (S : ℝ)) / (k : ℝ)) * d ^ 2 ≤
                (1 + ((u1 : ℝ) / (S : ℝ) + (sig : ℝ) / (S : ℝ)) / 3) *
                  ((d1 : ℝ) / (S : ℝ)) ^ 2 :=
              mul_le_mul (by linarith) hd1_sq (sq_nonneg d) (by positivity)
            have hv2k_nn : 0 ≤ v ^ 2 / (k : ℝ) := by positivity
            have hm2 : (u + (sig : ℝ) / (S : ℝ)) * (2 * v - v ^ 2 / (k : ℝ) + u + (sig : ℝ) / (S : ℝ)) ≤
                ((u1 : ℝ) / (S : ℝ) + (sig : ℝ) / (S : ℝ)) *
                  (2 * ((v1 : ℝ) / (S : ℝ)) + (u1 : ℝ) / (S : ℝ) + (sig : ℝ) / (S : ℝ)) := by
              calc (u + (sig : ℝ) / (S : ℝ)) * (2 * v - v ^ 2 / (k : ℝ) + u + (sig : ℝ) / (S : ℝ))
                  ≤ (u + (sig : ℝ) / (S : ℝ)) * (2 * v + u + (sig : ℝ) / (S : ℝ)) :=
                    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                _ ≤ ((u1 : ℝ) / (S : ℝ) + (sig : ℝ) / (S : ℝ)) *
                      (2 * ((v1 : ℝ) / (S : ℝ)) + (u1 : ℝ) / (S : ℝ) + (sig : ℝ) / (S : ℝ)) :=
                    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
            have hzc_cast : (3 * (S : ℝ) + (u1 : ℝ) + (sig : ℝ)) * (d1 : ℝ) ^ 2 +
                3 * (S : ℝ) * ((u1 : ℝ) + (sig : ℝ)) *
                  (2 * (v1 : ℝ) + (u1 : ℝ) + (sig : ℝ)) ≤ 3 * (S : ℝ) * (mc : ℝ) ^ 2 := by
              have hc : (((3 * S + u1 + sig) * d1 * d1 +
                  3 * S * (u1 + sig) * (2 * v1 + u1 + sig) : ℕ) : ℝ) ≤
                  ((3 * S * mc * mc : ℕ) : ℝ) := by exact_mod_cast hzc_ineq
              push_cast at hc; nlinarith
            have halg : ((mc : ℝ) / (S : ℝ)) ^ 2 -
                ((1 + ((u1 : ℝ) / (S : ℝ) + (sig : ℝ) / (S : ℝ)) / 3) * ((d1 : ℝ) / (S : ℝ)) ^ 2 +
                  ((u1 : ℝ) / (S : ℝ) + (sig : ℝ) / (S : ℝ)) *
                    (2 * ((v1 : ℝ) / (S : ℝ)) + (u1 : ℝ) / (S : ℝ) + (sig : ℝ) / (S : ℝ))) =
                (3 * (S : ℝ) * (mc : ℝ) ^ 2 -
                  ((3 * (S : ℝ) + (u1 : ℝ) + (sig : ℝ)) * (d1 : ℝ) ^ 2 +
                    3 * (S : ℝ) * ((u1 : ℝ) + (sig : ℝ)) *
                      (2 * (v1 : ℝ) + (u1 : ℝ) + (sig : ℝ)))) / (3 * (S : ℝ) ^ 3) := by
              field_simp [hS_pos.ne'] <;> ring
            have hnum_nn : (0 : ℝ) ≤ 3 * (S : ℝ) * (mc : ℝ) ^ 2 -
                ((3 * (S : ℝ) + (u1 : ℝ) + (sig : ℝ)) * (d1 : ℝ) ^ 2 +
                  3 * (S : ℝ) * ((u1 : ℝ) + (sig : ℝ)) *
                    (2 * (v1 : ℝ) + (u1 : ℝ) + (sig : ℝ))) := by linarith
            have hge0 := div_nonneg hnum_nn (by positivity : (0 : ℝ) ≤ 3 * (S : ℝ) ^ 3)
            rw [← halg] at hge0
            linarith
          nlinarith [show 0 ≤ (mc : ℝ) / (S : ℝ) by positivity]
        calc ((k : ℝ) / ρ) * (‖A - c • (1 : E →L[ℂ] E)‖ / K)
            ≤ (u + (sig : ℝ) / (S : ℝ)) * (zcS / ((sig : ℝ) / (S : ℝ)) + 1) := hx1_le
          _ ≤ ((u1 : ℝ) / (S : ℝ) + (sig : ℝ) / (S : ℝ)) *
                (((mc : ℝ) / (S : ℝ)) / ((sig : ℝ) / (S : ℝ)) + 1) :=
              mul_le_mul (by linarith)
                (by have := div_le_div_of_nonneg_right hzc_le_mc hσ_pos.le; linarith)
                (by positivity) (by positivity)
          _ = (((u1 + sig) * (mc + sig) : ℕ) : ℝ) / ((sig : ℝ) * (S : ℝ)) := by
              push_cast
              have hsig_ne : (sig : ℝ) ≠ 0 := by exact_mod_cast (by omega : sig ≠ 0)
              field_simp [hS_pos.ne', hsig_ne] <;> ring
      unfold checkQuadLeafNat3 at hchk
      dsimp only [S] at hbox
      simp only [Bool.eq_false_iff.mpr ht3, Bool.false_eq_true, ↓reduceIte, hbox, Bool.not_true] at hchk
      by_cases ht4 : Nat.beq tag 4 = true
      · rw [ht4] at hchk; simp only [↓reduceIte] at hchk
        set qfNat : ℕ := if Nat.beq fl 1 then ceilDivNat (2 * S * yaHi) d0
          else ceilDivNat (yaHi * (3 * S + v0)) (3 * S + 2 * v0)
        set x1Hi : ℕ := ceilDivNat ((u1 + p1) * (p2 + p1)) p1
        change ((if Nat.beq fl 1 then Nat.ble 1 d0 else true) && Nat.ble 1 p1 &&
          Nat.ble ((3 * S + u1 + p1) * d1 * d1 + 3 * S * (u1 + p1) * (2 * v1 + u1 + p1))
            (3 * S * p2 * p2) &&
          Nat.ble (ycHi * S + qfNat * x1Hi) (4 * S * S)) = true at hchk
        simp only [Bool.and_eq_true] at hchk
        rcases hchk with ⟨⟨⟨hdivOk, hsig_b⟩, hzc_b⟩, hsum_b⟩
        have hsig := nat_ble_true_iff.mp hsig_b
        have hzc_ineq := nat_ble_true_iff.mp hzc_b
        have hsum_ineq := nat_ble_true_iff.mp hsum_b
        have hqf : (ρ / (k : ℝ)) * ‖dividedDiff a c k‖ ≤ (qfNat : ℝ) / (S : ℝ) :=
          hqf_bound (Nat.beq fl 1) hdivOk
        have hx1 : ((k : ℝ) / ρ) * (‖A - c • (1 : E →L[ℂ] E)‖ / K) ≤ (x1Hi : ℝ) / (S : ℝ) :=
          hx1Hi_bound p1 p2 hsig hzc_ineq
        clear_value yaHi ycHi qfNat x1Hi
        have hsum_r : (ycHi : ℝ) / (S : ℝ) +
            ((qfNat : ℝ) / (S : ℝ)) * ((x1Hi : ℝ) / (S : ℝ)) ≤ 4 := by
          have hc := (by exact_mod_cast hsum_ineq :
            ((ycHi * S + qfNat * x1Hi : ℕ) : ℝ) ≤ ((4 * S * S : ℕ) : ℝ))
          push_cast at hc
          rw [← sub_nonneg]
          have hrew : (4 : ℝ) - ((ycHi : ℝ) / (S : ℝ) +
              ((qfNat : ℝ) / (S : ℝ)) * ((x1Hi : ℝ) / (S : ℝ))) =
              (4 * (S : ℝ) * (S : ℝ) - ((ycHi : ℝ) * (S : ℝ) +
                (qfNat : ℝ) * (x1Hi : ℝ))) / ((S : ℝ) ^ 2) := by
            field_simp [hS_pos.ne'] <;> ring
          rw [hrew]
          have hnum_nn : (0 : ℝ) ≤ 4 * (S : ℝ) * (S : ℝ) - ((ycHi : ℝ) * (S : ℝ) +
              (qfNat : ℝ) * (x1Hi : ℝ)) := by linarith
          exact div_nonneg hnum_nn (by positivity)
        exact pow_le_of_radA_bound hfac hK1 hρpos (by omega : 2 ≤ k)
          (by positivity) hyc_le hqf hx1 hsum_r
      · rw [Bool.eq_false_iff.mpr ht4] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases ht5 : Nat.beq tag 5 = true
        · rw [ht5] at hchk; simp only [↓reduceIte] at hchk
          set betaHi : ℕ := ceilDivNat (S * (u1 + v1 + p3)) (3 * S - v1)
          set x1Hi : ℕ := ceilDivNat ((u1 + p1) * (p2 + p1)) p1
          set x2Hi : ℕ := ceilDivNat ((u1 + v1 + p3) * (p4 + p3)) p3
          change (Nat.ble 1 d0 && Bool.not (Nat.ble (3 * S) v1) && Nat.ble 1 p1 && Nat.ble 1 p3 &&
            Nat.ble ((3 * S + u1 + p1) * d1 * d1 + 3 * S * (u1 + p1) * (2 * v1 + u1 + p1))
              (3 * S * p2 * p2) &&
            Nat.ble ((S + betaHi) * d1 * d1 + 3 * S * betaHi * ((u1 + p3) - v0)) (S * p4 * p4) &&
            Nat.ble (yaHi * x1Hi + ycHi * x2Hi) (4 * S * d0)) = true at hchk
          simp only [Bool.and_eq_true, nat_ble_true_iff, bool_not_ble_true_iff] at hchk
          rcases hchk with ⟨⟨⟨⟨⟨⟨hd0_ge1, hv1_lt⟩, hsig1⟩, hsig2⟩, hzc_ineq⟩, hza_ineq⟩, hsum_ineq⟩
          have hx1 : ((k : ℝ) / ρ) * (‖A - c • (1 : E →L[ℂ] E)‖ / K) ≤ (x1Hi : ℝ) / (S : ℝ) :=
            hx1Hi_bound p1 p2 hsig1 hzc_ineq
          clear_value yaHi ycHi x1Hi
          have hv1_lt3 : (v1 : ℝ) / (S : ℝ) < 3 := by
            rw [div_lt_iff₀ hS_pos]; exact_mod_cast hv1_lt
          have hv_lt_k : v < (k : ℝ) := by linarith
          have hσ2_pos : 0 < (p3 : ℝ) / (S : ℝ) :=
            div_pos (by exact_mod_cast (by omega : 0 < p3)) hS_pos
          obtain ⟨zaS, hza_nn, hza_sq, hx2_le⟩ :=
            radial_c_probe_scaled hfac hK1 hA hca hρpos ha1 (by omega : 2 ≤ k)
              (by simpa [v] using hv_lt_k) hσ2_pos
          change zaS ^ 2 ≤ (1 + (u + v + (p3 : ℝ) / (S : ℝ)) / ((k : ℝ) - v)) * d ^ 2 +
            ((k : ℝ) * ((u + v + (p3 : ℝ) / (S : ℝ)) / ((k : ℝ) - v))) *
              (u + (p3 : ℝ) / (S : ℝ) - v) at hza_sq
          change ((k : ℝ) / ρ) * (‖A - a • (1 : E →L[ℂ] E)‖ / K) ≤
            (u + v + (p3 : ℝ) / (S : ℝ)) * (zaS / ((p3 : ℝ) / (S : ℝ)) + 1) at hx2_le
          have hbeta_le : (u + v + (p3 : ℝ) / (S : ℝ)) / ((k : ℝ) - v) ≤
              (betaHi : ℝ) / (S : ℝ) := by
            apply le_ceilDivNat_div_scale (by omega)
            have hden_pos : 0 < 3 - (v1 : ℝ) / (S : ℝ) := by linarith
            have h1 : (u + v + (p3 : ℝ) / (S : ℝ)) / ((k : ℝ) - v) ≤
                ((u1 : ℝ) / (S : ℝ) + (v1 : ℝ) / (S : ℝ) + (p3 : ℝ) / (S : ℝ)) /
                  (3 - (v1 : ℝ) / (S : ℝ)) := by
              have hnum_le : u + v + (p3 : ℝ) / (S : ℝ) ≤
                  (u1 : ℝ) / (S : ℝ) + (v1 : ℝ) / (S : ℝ) + (p3 : ℝ) / (S : ℝ) := by linarith
              exact (div_le_div_of_nonneg_right hnum_le (by linarith)).trans
                (div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith))
            refine h1.trans (le_of_eq ?_)
            push_cast [Nat.cast_sub hv1_lt.le]; field_simp [hS_pos.ne'] <;> ring
          have hkbeta_le : (k : ℝ) * ((u + v + (p3 : ℝ) / (S : ℝ)) / ((k : ℝ) - v)) ≤
              3 * ((betaHi : ℝ) / (S : ℝ)) := by
            have h1vk_pos : 0 < 1 - v / (k : ℝ) := by
              have : v / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr hv_lt_k
              linarith
            have h1v3_pos : 0 < 1 - ((v1 : ℝ) / (S : ℝ)) / 3 := by linarith
            have h1vk_ge : 1 - ((v1 : ℝ) / (S : ℝ)) / 3 ≤ 1 - v / (k : ℝ) := by
              have : v / (k : ℝ) ≤ ((v1 : ℝ) / (S : ℝ)) / 3 := by
                calc v / (k : ℝ) ≤ v / 3 := div_le_div_of_nonneg_left hv_nn (by norm_num) hk3
                  _ ≤ ((v1 : ℝ) / (S : ℝ)) / 3 := by linarith
              linarith
            have heq1 : (k : ℝ) * ((u + v + (p3 : ℝ) / (S : ℝ)) / ((k : ℝ) - v)) =
                (u + v + (p3 : ℝ) / (S : ℝ)) / (1 - v / (k : ℝ)) := by
              have hkv_ne : (k : ℝ) - v ≠ 0 := by linarith
              field_simp [hk_pos.ne', hkv_ne, h1vk_pos.ne'] <;> ring
            have hstep : (u + v + (p3 : ℝ) / (S : ℝ)) / (1 - v / (k : ℝ)) ≤
                3 * (((u1 : ℝ) / (S : ℝ) + (v1 : ℝ) / (S : ℝ) + (p3 : ℝ) / (S : ℝ)) /
                  (3 - (v1 : ℝ) / (S : ℝ))) := by
              calc (u + v + (p3 : ℝ) / (S : ℝ)) / (1 - v / (k : ℝ))
                  ≤ ((u1 : ℝ) / (S : ℝ) + (v1 : ℝ) / (S : ℝ) + (p3 : ℝ) / (S : ℝ)) /
                      (1 - v / (k : ℝ)) :=
                    div_le_div_of_nonneg_right (by linarith) h1vk_pos.le
                _ ≤ ((u1 : ℝ) / (S : ℝ) + (v1 : ℝ) / (S : ℝ) + (p3 : ℝ) / (S : ℝ)) /
                      (1 - ((v1 : ℝ) / (S : ℝ)) / 3) :=
                    div_le_div_of_nonneg_left (by positivity) h1v3_pos h1vk_ge
                _ = 3 * (((u1 : ℝ) / (S : ℝ) + (v1 : ℝ) / (S : ℝ) + (p3 : ℝ) / (S : ℝ)) /
                      (3 - (v1 : ℝ) / (S : ℝ))) := by
                    field_simp [(by linarith : 3 - (v1 : ℝ) / (S : ℝ) ≠ 0)] <;> ring
            have hceil : ((u1 : ℝ) / (S : ℝ) + (v1 : ℝ) / (S : ℝ) + (p3 : ℝ) / (S : ℝ)) /
                (3 - (v1 : ℝ) / (S : ℝ)) ≤ (betaHi : ℝ) / (S : ℝ) := by
              apply le_ceilDivNat_div_scale (by omega)
              refine le_of_eq ?_
              push_cast [Nat.cast_sub hv1_lt.le]; field_simp [hS_pos.ne'] <;> ring
            rw [heq1]; linarith
          have hza_le_ma : zaS ≤ (p4 : ℝ) / (S : ℝ) := by
            have hsq_le : zaS ^ 2 ≤ ((p4 : ℝ) / (S : ℝ)) ^ 2 := by
              have hlin : u + (p3 : ℝ) / (S : ℝ) - v ≤
                  (((u1 + p3) - v0 : ℕ) : ℝ) / (S : ℝ) := by
                have hsub := nat_sub_cast_ge (u1 + p3) v0
                have h1 : u + (p3 : ℝ) / (S : ℝ) - v ≤
                    ((u1 : ℝ) + (p3 : ℝ) - (v0 : ℝ)) / (S : ℝ) := by
                  have : ((u1 : ℝ) + (p3 : ℝ) - (v0 : ℝ)) / (S : ℝ) =
                      (u1 : ℝ) / (S : ℝ) + (p3 : ℝ) / (S : ℝ) - (v0 : ℝ) / (S : ℝ) := by ring
                  rw [this]; linarith
                exact h1.trans (div_le_div_of_nonneg_right (by push_cast at hsub ⊢; linarith) hS_pos.le)
              have hd_nn : 0 ≤ d := by dsimp [d]; positivity
              have hd1_sq : d ^ 2 ≤ ((d1 : ℝ) / (S : ℝ)) ^ 2 := by nlinarith
              have hm1 : (1 + (u + v + (p3 : ℝ) / (S : ℝ)) / ((k : ℝ) - v)) * d ^ 2 ≤
                  (1 + (betaHi : ℝ) / (S : ℝ)) * ((d1 : ℝ) / (S : ℝ)) ^ 2 :=
                mul_le_mul (by linarith) hd1_sq (sq_nonneg d) (by positivity)
              have hβk_nn : 0 ≤ (k : ℝ) * ((u + v + (p3 : ℝ) / (S : ℝ)) / ((k : ℝ) - v)) :=
                mul_nonneg hk_pos.le (div_nonneg (by positivity) (by linarith))
              have hm2 : ((k : ℝ) * ((u + v + (p3 : ℝ) / (S : ℝ)) / ((k : ℝ) - v))) *
                    (u + (p3 : ℝ) / (S : ℝ) - v) ≤
                  (3 * ((betaHi : ℝ) / (S : ℝ))) * ((((u1 + p3) - v0 : ℕ) : ℝ) / (S : ℝ)) :=
                (mul_le_mul_of_nonneg_left hlin hβk_nn).trans
                  (mul_le_mul_of_nonneg_right hkbeta_le (by positivity))
              have hza_cast : ((S : ℝ) + (betaHi : ℝ)) * (d1 : ℝ) ^ 2 +
                  3 * (S : ℝ) * (betaHi : ℝ) * (((u1 + p3) - v0 : ℕ) : ℝ) ≤
                  (S : ℝ) * (p4 : ℝ) ^ 2 := by
                have hc : (((S + betaHi) * d1 * d1 + 3 * S * betaHi * ((u1 + p3) - v0) : ℕ) : ℝ) ≤
                    ((S * p4 * p4 : ℕ) : ℝ) := by exact_mod_cast hza_ineq
                push_cast at hc; nlinarith
              have halg : ((p4 : ℝ) / (S : ℝ)) ^ 2 -
                  ((1 + (betaHi : ℝ) / (S : ℝ)) * ((d1 : ℝ) / (S : ℝ)) ^ 2 +
                    (3 * ((betaHi : ℝ) / (S : ℝ))) * ((((u1 + p3) - v0 : ℕ) : ℝ) / (S : ℝ))) =
                  ((S : ℝ) * (p4 : ℝ) ^ 2 -
                    (((S : ℝ) + (betaHi : ℝ)) * (d1 : ℝ) ^ 2 +
                      3 * (S : ℝ) * (betaHi : ℝ) * (((u1 + p3) - v0 : ℕ) : ℝ))) /
                    ((S : ℝ) ^ 3) := by
                field_simp [hS_pos.ne'] <;> ring
              have hnum_nn : (0 : ℝ) ≤ (S : ℝ) * (p4 : ℝ) ^ 2 -
                  (((S : ℝ) + (betaHi : ℝ)) * (d1 : ℝ) ^ 2 +
                    3 * (S : ℝ) * (betaHi : ℝ) * (((u1 + p3) - v0 : ℕ) : ℝ)) := by linarith
              have hge0 := div_nonneg hnum_nn (by positivity : (0 : ℝ) ≤ (S : ℝ) ^ 3)
              rw [← halg] at hge0
              linarith
            nlinarith [show 0 ≤ (p4 : ℝ) / (S : ℝ) by positivity]
          have hx2 : ((k : ℝ) / ρ) * (‖A - a • (1 : E →L[ℂ] E)‖ / K) ≤
              (x2Hi : ℝ) / (S : ℝ) := by
            apply le_ceilDivNat_div_scale hsig2
            calc ((k : ℝ) / ρ) * (‖A - a • (1 : E →L[ℂ] E)‖ / K)
                ≤ (u + v + (p3 : ℝ) / (S : ℝ)) * (zaS / ((p3 : ℝ) / (S : ℝ)) + 1) := hx2_le
              _ ≤ ((u1 : ℝ) / (S : ℝ) + (v1 : ℝ) / (S : ℝ) + (p3 : ℝ) / (S : ℝ)) *
                    (((p4 : ℝ) / (S : ℝ)) / ((p3 : ℝ) / (S : ℝ)) + 1) :=
                  mul_le_mul (by linarith)
                    (by have := div_le_div_of_nonneg_right hza_le_ma hσ2_pos.le; linarith)
                    (by positivity) (by positivity)
              _ = (((u1 + v1 + p3) * (p4 + p3) : ℕ) : ℝ) / ((p3 : ℝ) * (S : ℝ)) := by
                  push_cast
                  have hp3_ne : (p3 : ℝ) ≠ 0 := by exact_mod_cast (by omega : p3 ≠ 0)
                  field_simp [hS_pos.ne', hp3_ne] <;> ring
          clear_value betaHi x2Hi
          have hsum_r : ((yaHi : ℝ) / (S : ℝ)) * ((x1Hi : ℝ) / (S : ℝ)) +
              ((ycHi : ℝ) / (S : ℝ)) * ((x2Hi : ℝ) / (S : ℝ)) ≤
              4 * ((d0 : ℝ) / (S : ℝ)) := by
            have hc := (by exact_mod_cast hsum_ineq :
              ((yaHi * x1Hi + ycHi * x2Hi : ℕ) : ℝ) ≤ ((4 * S * d0 : ℕ) : ℝ))
            push_cast at hc
            rw [← sub_nonneg]
            have hrew : 4 * ((d0 : ℝ) / (S : ℝ)) -
                (((yaHi : ℝ) / (S : ℝ)) * ((x1Hi : ℝ) / (S : ℝ)) +
                ((ycHi : ℝ) / (S : ℝ)) * ((x2Hi : ℝ) / (S : ℝ))) =
                (4 * (S : ℝ) * (d0 : ℝ) -
                  ((yaHi : ℝ) * (x1Hi : ℝ) + (ycHi : ℝ) * (x2Hi : ℝ))) / ((S : ℝ) ^ 2) := by
              field_simp [hS_pos.ne'] <;> ring
            rw [hrew]
            have hnum_nn : (0 : ℝ) ≤ 4 * (S : ℝ) * (d0 : ℝ) -
                ((yaHi : ℝ) * (x1Hi : ℝ) + (ycHi : ℝ) * (x2Hi : ℝ)) := by linarith
            exact div_nonneg hnum_nn (by positivity)
          exact pow_le_of_twoRay_bound hfac hK1 hρpos (by omega : 2 ≤ k)
            (div_pos (by exact_mod_cast (by omega : 0 < d0)) hS_pos)
            (by simpa [d] using hd0) (by positivity) (by positivity)
            hya_le hyc_le hx1 hx2 hsum_r
        · rw [Bool.eq_false_iff.mpr ht5] at hchk
          simp only [Bool.false_eq_true, ↓reduceIte] at hchk
          by_cases ht6 : Nat.beq tag 6 = true
          · rw [ht6] at hchk; simp only [↓reduceIte] at hchk
            set qfNat : ℕ := if Nat.beq fl 1 then ceilDivNat (2 * S * yaHi) d0
              else ceilDivNat (yaHi * (3 * S + v0)) (3 * S + 2 * v0)
            set numHm : ℕ := ceilDivNat (12 * S * v1 + d1 * d1) (12 * S)
            set hmHi : ℕ := u1 + ceilDivNat (S * numHm) (S + p1) + p2
            set mOpHi : ℕ := ceilDivNat (4 * hmHi * hmHi + d1 * d1) (4 * p2) + hmHi
            set subHi : ℕ := ceilDivNat (qfNat * (2 * S * mOpHi - d0 * p3)) (2 * S * S)
            set remLo : ℕ := 4 * S - subHi
            change ((if Nat.beq fl 1 then Nat.ble 1 d0 else true) &&
              Nat.ble v1 (3 * S) && Nat.ble 1 p1 && Nat.ble 1 p2 &&
              Nat.ble (36 * p1 * p1 + d1 * d1) (2 * (9 * S * S + (3 * S - v1) * (3 * S - v1))) &&
              Nat.ble (d1 * p3) (2 * S * mOpHi) &&
              Nat.ble subHi (4 * S) &&
              Nat.ble ((yaHi * yaHi + ycHi * ycHi) * (S * S + p3 * p3))
                (2 * S * S * remLo * remLo)) = true at hchk
            simp only [Bool.and_eq_true] at hchk
            rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hdivOk, hv1_b⟩, hmLo_b⟩, hsigm_b⟩, hmlo_b⟩, htmax_b⟩, hsub_b⟩, hcs_b⟩
            have hv1_3S := nat_ble_true_iff.mp hv1_b
            have hmLo1 := nat_ble_true_iff.mp hmLo_b
            have hsigm1 := nat_ble_true_iff.mp hsigm_b
            have hmlo_ineq := nat_ble_true_iff.mp hmlo_b
            have htmax_ineq := nat_ble_true_iff.mp htmax_b
            have hsub_ineq := nat_ble_true_iff.mp hsub_b
            have hcs_ineq := nat_ble_true_iff.mp hcs_b
            have hqf : (ρ / (k : ℝ)) * ‖dividedDiff a c k‖ ≤ (qfNat : ℝ) / (S : ℝ) :=
              hqf_bound (Nat.beq fl 1) hdivOk
            clear_value yaHi ycHi qfNat
            set m : ℂ := (a + c) / 2
            have hmlo_sq_bound : ((p1 : ℝ) / (S : ℝ)) ^ 2 ≤ (‖m‖ / ρ) ^ 2 := by
              have hpar := complex_parallelogram_sq a c
              change ‖a + c‖ ^ 2 + ‖a - c‖ ^ 2 = 2 * (ρ ^ 2 + ‖c‖ ^ 2) at hpar
              have hm2 : a + c = (2 : ℂ) * m := by dsimp [m]; ring
              have hd_eq : ‖a - c‖ = (ρ / (k : ℝ)) * d := by
                dsimp [d]; field_simp [hρpos.ne', hk_pos.ne']
              rw [hm2, norm_mul, Complex.norm_ofNat, mul_pow, hc_eq, hd_eq] at hpar
              have h4m : 4 * ‖m‖ ^ 2 =
                  2 * (ρ ^ 2 + (ρ * (1 - v / (k : ℝ))) ^ 2) - (ρ / (k : ℝ) * d) ^ 2 := by linarith
              have hmsq_eq : (‖m‖ / ρ) ^ 2 =
                  (1 + (1 - v / (k : ℝ)) ^ 2) / 2 - d ^ 2 / (4 * (k : ℝ) ^ 2) := by
                have hdiv : (‖m‖ / ρ) ^ 2 = 4 * ‖m‖ ^ 2 / (4 * ρ ^ 2) := by
                  field_simp [hρpos.ne'] <;> ring
                rw [hdiv, h4m]; field_simp [hρpos.ne', hk_pos.ne'] <;> ring
              rw [hmsq_eq]
              have hv1_le3 : (v1 : ℝ) / (S : ℝ) ≤ 3 := by
                rw [div_le_iff₀ hS_pos]; exact_mod_cast hv1_3S
              have hv_div : v / (k : ℝ) ≤ ((v1 : ℝ) / (S : ℝ)) / 3 := by
                calc v / (k : ℝ) ≤ v / 3 := div_le_div_of_nonneg_left hv_nn (by norm_num) hk3
                  _ ≤ ((v1 : ℝ) / (S : ℝ)) / 3 := by linarith
              have hv1_sub : ((3 * (S : ℝ) - (v1 : ℝ)) / (3 * (S : ℝ))) ^ 2 ≤
                  (1 - v / (k : ℝ)) ^ 2 := by
                have h1 : 0 ≤ (3 * (S : ℝ) - (v1 : ℝ)) / (3 * (S : ℝ)) := by
                  have : (v1 : ℝ) ≤ 3 * (S : ℝ) := by exact_mod_cast hv1_3S
                  exact div_nonneg (by linarith) (by positivity)
                have h2 : (3 * (S : ℝ) - (v1 : ℝ)) / (3 * (S : ℝ)) ≤ 1 - v / (k : ℝ) := by
                  have : (3 * (S : ℝ) - (v1 : ℝ)) / (3 * (S : ℝ)) = 1 - ((v1 : ℝ) / (S : ℝ)) / 3 := by
                    field_simp [hS_pos.ne'] <;> ring
                  rw [this]; linarith
                nlinarith
              have hd_sub : d ^ 2 / (4 * (k : ℝ) ^ 2) ≤ ((d1 : ℝ) / (S : ℝ)) ^ 2 / 36 := by
                have hd1_sq : d ^ 2 ≤ ((d1 : ℝ) / (S : ℝ)) ^ 2 := by
                  nlinarith [show 0 ≤ d by dsimp [d]; positivity]
                have hk_sq : (36 : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
                exact (div_le_div_of_nonneg_right hd1_sq (by positivity)).trans
                  (div_le_div_of_nonneg_left (by positivity) (by norm_num) hk_sq)
              have hmlo_cast : 36 * (p1 : ℝ) ^ 2 + (d1 : ℝ) ^ 2 ≤
                  2 * (9 * (S : ℝ) ^ 2 + (3 * (S : ℝ) - (v1 : ℝ)) ^ 2) := by
                have hc : ((36 * p1 * p1 + d1 * d1 : ℕ) : ℝ) ≤
                    ((2 * (9 * S * S + (3 * S - v1) * (3 * S - v1)) : ℕ) : ℝ) := by
                  exact_mod_cast hmlo_ineq
                push_cast [Nat.cast_sub hv1_3S] at hc
                nlinarith
              have halg : (1 + ((3 * (S : ℝ) - (v1 : ℝ)) / (3 * (S : ℝ))) ^ 2) / 2 -
                  ((d1 : ℝ) / (S : ℝ)) ^ 2 / 36 - ((p1 : ℝ) / (S : ℝ)) ^ 2 =
                  (2 * (9 * (S : ℝ) ^ 2 + (3 * (S : ℝ) - (v1 : ℝ)) ^ 2) -
                    (36 * (p1 : ℝ) ^ 2 + (d1 : ℝ) ^ 2)) / (36 * (S : ℝ) ^ 2) := by
                field_simp [hS_pos.ne'] <;> ring
              have hnum_nn : (0 : ℝ) ≤ 2 * (9 * (S : ℝ) ^ 2 + (3 * (S : ℝ) - (v1 : ℝ)) ^ 2) -
                  (36 * (p1 : ℝ) ^ 2 + (d1 : ℝ) ^ 2) := by linarith
              have hge0 := div_nonneg hnum_nn (by positivity : (0 : ℝ) ≤ 36 * (S : ℝ) ^ 2)
              rw [← halg] at hge0
              linarith
            have hm_pos : 0 < ‖m‖ := by
              have hp1_pos : 0 < (p1 : ℝ) / (S : ℝ) :=
                div_pos (by exact_mod_cast (by omega : 0 < p1)) hS_pos
              have : 0 < (‖m‖ / ρ) ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hp1_pos) hmlo_sq_bound
              by_contra h0
              have hm0 : ‖m‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg m)
              rw [hm0] at this; norm_num at this
            have hmLo_le : (p1 : ℝ) / (S : ℝ) ≤ ‖m‖ / ρ := by
              nlinarith [show 0 ≤ ‖m‖ / ρ by positivity,
                show 0 ≤ (p1 : ℝ) / (S : ℝ) by positivity]
            have hσm_pos : 0 < (p2 : ℝ) / (S : ℝ) :=
              div_pos (by exact_mod_cast (by omega : 0 < p2)) hS_pos
            obtain ⟨_, hm_gap, hmOp_actual⟩ :=
              midpoint_probe_scaled hfac hK1 hA hca hρpos ha1 (by omega : 2 ≤ k)
                hm_pos hσm_pos
            change (k : ℝ) * (1 - (‖m‖ / ρ) ^ 2) =
              v - v ^ 2 / (2 * (k : ℝ)) + d ^ 2 / (4 * (k : ℝ)) at hm_gap
            change ((k : ℝ) / ρ) * (‖A - m • (1 : E →L[ℂ] E)‖ / K) ≤
              ((u + (k : ℝ) * (1 - ‖m‖ / ρ) + (p2 : ℝ) / (S : ℝ)) ^ 2 + d ^ 2 / 4) /
                ((p2 : ℝ) / (S : ℝ)) +
                (u + (k : ℝ) * (1 - ‖m‖ / ρ) + (p2 : ℝ) / (S : ℝ)) at hmOp_actual
            have hnumHm_le : (k : ℝ) * (1 - (‖m‖ / ρ) ^ 2) ≤ (numHm : ℝ) / (S : ℝ) := by
              apply le_ceilDivNat_div_scale (Nat.succ_le_of_lt (by positivity))
              rw [hm_gap]
              have hd1_sq : d ^ 2 ≤ ((d1 : ℝ) / (S : ℝ)) ^ 2 := by
                nlinarith [show 0 ≤ d by dsimp [d]; positivity]
              have hd_k : d ^ 2 / (4 * (k : ℝ)) ≤ ((d1 : ℝ) / (S : ℝ)) ^ 2 / 12 :=
                (div_le_div_of_nonneg_right hd1_sq (by positivity)).trans
                  (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
              have hv2k : 0 ≤ v ^ 2 / (2 * (k : ℝ)) := by positivity
              have h1 : v - v ^ 2 / (2 * (k : ℝ)) + d ^ 2 / (4 * (k : ℝ)) ≤
                  (v1 : ℝ) / (S : ℝ) + ((d1 : ℝ) / (S : ℝ)) ^ 2 / 12 := by linarith
              refine h1.trans (le_of_eq ?_)
              push_cast; field_simp [hS_pos.ne'] <;> ring
            have hhm_le : u + (k : ℝ) * (1 - ‖m‖ / ρ) + (p2 : ℝ) / (S : ℝ) ≤
                (hmHi : ℝ) / (S : ℝ) := by
              have hgap_eq : (k : ℝ) * (1 - ‖m‖ / ρ) =
                  ((k : ℝ) * (1 - (‖m‖ / ρ) ^ 2)) / (1 + ‖m‖ / ρ) := by
                field_simp [(show 0 < 1 + ‖m‖ / ρ by positivity).ne'] <;> ring
              have hstep : (k : ℝ) * (1 - ‖m‖ / ρ) ≤
                  (ceilDivNat (S * numHm) (S + p1) : ℝ) / (S : ℝ) := by
                apply le_ceilDivNat_div_scale (Nat.succ_le_of_lt (by positivity))
                rw [hgap_eq]
                calc ((k : ℝ) * (1 - (‖m‖ / ρ) ^ 2)) / (1 + ‖m‖ / ρ)
                    ≤ ((numHm : ℝ) / (S : ℝ)) / (1 + (p1 : ℝ) / (S : ℝ)) :=
                      (div_le_div_of_nonneg_right hnumHm_le (by positivity)).trans
                        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
                  _ = ((S * numHm : ℕ) : ℝ) / (((S + p1 : ℕ) : ℝ) * (S : ℝ)) := by
                      push_cast
                      field_simp [hS_pos.ne', (show (S : ℝ) + (p1 : ℝ) ≠ 0 by positivity)] <;> ring
              have hhm_split : (hmHi : ℝ) / (S : ℝ) =
                  (u1 : ℝ) / (S : ℝ) + (ceilDivNat (S * numHm) (S + p1) : ℝ) / (S : ℝ) +
                    (p2 : ℝ) / (S : ℝ) := by
                dsimp [hmHi]; push_cast; ring
              rw [hhm_split]; linarith
            have hmOp_le : ((k : ℝ) / ρ) * (‖A - m • (1 : E →L[ℂ] E)‖ / K) ≤
                (mOpHi : ℝ) / (S : ℝ) := by
              have hhm_nn : 0 ≤ u + (k : ℝ) * (1 - ‖m‖ / ρ) + (p2 : ℝ) / (S : ℝ) := by
                have hm_le_ρ : ‖m‖ ≤ ρ := by
                  dsimp [m]; rw [norm_div, Complex.norm_ofNat]; linarith [norm_add_le a c]
                have : ‖m‖ / ρ ≤ 1 := (div_le_one hρpos).mpr hm_le_ρ
                have : 0 ≤ u := by dsimp [u]; positivity
                have : 0 ≤ (k : ℝ) * (1 - ‖m‖ / ρ) := mul_nonneg hk_pos.le (by linarith)
                linarith
              have hd1_sq : d ^ 2 ≤ ((d1 : ℝ) / (S : ℝ)) ^ 2 := by
                nlinarith [show 0 ≤ d by dsimp [d]; positivity]
              have hfrac_le : ((u + (k : ℝ) * (1 - ‖m‖ / ρ) + (p2 : ℝ) / (S : ℝ)) ^ 2 + d ^ 2 / 4) /
                    ((p2 : ℝ) / (S : ℝ)) ≤
                  (ceilDivNat (4 * hmHi * hmHi + d1 * d1) (4 * p2) : ℝ) / (S : ℝ) := by
                apply le_ceilDivNat_div_scale (by omega)
                calc ((u + (k : ℝ) * (1 - ‖m‖ / ρ) + (p2 : ℝ) / (S : ℝ)) ^ 2 + d ^ 2 / 4) /
                      ((p2 : ℝ) / (S : ℝ))
                    ≤ (((hmHi : ℝ) / (S : ℝ)) ^ 2 + ((d1 : ℝ) / (S : ℝ)) ^ 2 / 4) /
                        ((p2 : ℝ) / (S : ℝ)) :=
                      div_le_div_of_nonneg_right (by nlinarith) hσm_pos.le
                  _ = ((4 * hmHi * hmHi + d1 * d1 : ℕ) : ℝ) /
                        (((4 * p2 : ℕ) : ℝ) * (S : ℝ)) := by
                      push_cast
                      have hp2_ne : (p2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : p2 ≠ 0)
                      field_simp [hS_pos.ne', hp2_ne] <;> ring
              have hmOp_split : (mOpHi : ℝ) / (S : ℝ) =
                  (ceilDivNat (4 * hmHi * hmHi + d1 * d1) (4 * p2) : ℝ) / (S : ℝ) +
                    (hmHi : ℝ) / (S : ℝ) := by
                dsimp [mOpHi]; push_cast; ring
              rw [hmOp_split]; linarith
            clear_value numHm hmHi mOpHi
            have htmax_r : ((d1 : ℝ) / (S : ℝ)) * ((p3 : ℝ) / (S : ℝ)) ≤
                2 * ((mOpHi : ℝ) / (S : ℝ)) := by
              have hc := (by exact_mod_cast htmax_ineq :
                ((d1 * p3 : ℕ) : ℝ) ≤ ((2 * S * mOpHi : ℕ) : ℝ))
              push_cast at hc
              rw [← sub_nonneg]
              have hrew : 2 * ((mOpHi : ℝ) / (S : ℝ)) -
                  ((d1 : ℝ) / (S : ℝ)) * ((p3 : ℝ) / (S : ℝ)) =
                  (2 * (S : ℝ) * (mOpHi : ℝ) - (d1 : ℝ) * (p3 : ℝ)) / ((S : ℝ) ^ 2) := by
                field_simp [hS_pos.ne'] <;> ring
              rw [hrew]
              have hnum_nn : (0 : ℝ) ≤ 2 * (S : ℝ) * (mOpHi : ℝ) - (d1 : ℝ) * (p3 : ℝ) := by linarith
              exact div_nonneg hnum_nn (by positivity)
            have hd0p3_le : d0 * p3 ≤ 2 * S * mOpHi :=
              le_trans (Nat.mul_le_mul_right p3 hd01) htmax_ineq
            have hsub_r : ((qfNat : ℝ) / (S : ℝ)) *
                ((mOpHi : ℝ) / (S : ℝ) - ((d0 : ℝ) / (S : ℝ)) * ((p3 : ℝ) / (S : ℝ)) / 2) ≤
                (subHi : ℝ) / (S : ℝ) := by
              apply le_ceilDivNat_div_scale (Nat.succ_le_of_lt (by positivity))
              refine le_of_eq ?_
              push_cast [Nat.cast_sub hd0p3_le]; field_simp [hS_pos.ne'] <;> ring
            have hrem_le_r : (remLo : ℝ) / (S : ℝ) +
                ((qfNat : ℝ) / (S : ℝ)) *
                  ((mOpHi : ℝ) / (S : ℝ) - ((d0 : ℝ) / (S : ℝ)) * ((p3 : ℝ) / (S : ℝ)) / 2) ≤
                4 := by
              have hrem_eq : (remLo : ℝ) / (S : ℝ) = 4 - (subHi : ℝ) / (S : ℝ) := by
                dsimp [remLo]; push_cast [Nat.cast_sub hsub_ineq]
                field_simp [hS_pos.ne'] <;> ring
              linarith
            clear_value subHi remLo
            have hcs_r : ((((yaHi : ℝ) / (S : ℝ)) ^ 2 + ((ycHi : ℝ) / (S : ℝ)) ^ 2) / 2) *
                (1 + ((p3 : ℝ) / (S : ℝ)) ^ 2) ≤ ((remLo : ℝ) / (S : ℝ)) ^ 2 := by
              have hc := (by exact_mod_cast hcs_ineq :
                (((yaHi * yaHi + ycHi * ycHi) * (S * S + p3 * p3) : ℕ) : ℝ) ≤
                  ((2 * S * S * remLo * remLo : ℕ) : ℝ))
              push_cast at hc
              rw [← sub_nonneg]
              have hrew : ((remLo : ℝ) / (S : ℝ)) ^ 2 -
                  ((((yaHi : ℝ) / (S : ℝ)) ^ 2 + ((ycHi : ℝ) / (S : ℝ)) ^ 2) / 2) *
                    (1 + ((p3 : ℝ) / (S : ℝ)) ^ 2) =
                  (2 * (S : ℝ) * (S : ℝ) * (remLo : ℝ) * (remLo : ℝ) -
                    ((yaHi : ℝ) * (yaHi : ℝ) + (ycHi : ℝ) * (ycHi : ℝ)) *
                      ((S : ℝ) * (S : ℝ) + (p3 : ℝ) * (p3 : ℝ))) /
                    (2 * (S : ℝ) ^ 4) := by
                field_simp [hS_pos.ne'] <;> ring
              rw [hrew]
              have hnum_nn : (0 : ℝ) ≤ 2 * (S : ℝ) * (S : ℝ) * (remLo : ℝ) * (remLo : ℝ) -
                  ((yaHi : ℝ) * (yaHi : ℝ) + (ycHi : ℝ) * (ycHi : ℝ)) *
                    ((S : ℝ) * (S : ℝ) + (p3 : ℝ) * (p3 : ℝ)) := by linarith
              exact div_nonneg hnum_nn (by positivity)
            exact pow_le_of_midCS_bound hfac hK1 hρpos (by omega : 2 ≤ k)
              (by simpa [d] using hd0) (by simpa [d] using hd1)
              (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
              hya_le hyc_le hqf (by simpa [m] using hmOp_le)
              htmax_r hrem_le_r hcs_r
          · rw [Bool.eq_false_iff.mpr ht6] at hchk; simp at hchk
    · unfold checkQuadLeafNat3 at hchk
      dsimp only [S] at hbox
      simp [Bool.eq_false_iff.mpr ht3, Bool.eq_false_iff.mpr hbox] at hchk

end CertificateSoundness

/-! ### Sharp Quadratic Banach and Two-Dimensional Arbitrary-Norm Multiplier Theorems -/

section MainQuadraticTheorems

private theorem one_sub_mul_le_pow {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * ε ≤ (1 - ε) ^ n
  | 0 => by simp
  | m + 1 => by
      have ih := one_sub_mul_le_pow hε0 hε1 m
      have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - ε)
      have hquad : 0 ≤ (m : ℝ) * ε ^ 2 := by positivity
      calc 1 - ((m + 1 : ℕ) : ℝ) * ε
          ≤ (1 - (m : ℝ) * ε) * (1 - ε) := by push_cast; linarith
        _ ≤ (1 - ε) ^ m * (1 - ε) := hmul
        _ = (1 - ε) ^ (m + 1) := by rw [pow_succ]

private theorem le_of_mul_pow_le_for_Ioo {x M : ℝ} (k : ℕ) (hM : 0 ≤ M)
    (h : ∀ η : ℝ, 0 < η → η < 1 → η ^ k * x ≤ M) : x ≤ M := by
  by_contra hgt
  push Not at hgt
  have hxpos : 0 < x := by linarith
  rcases k with _ | m
  · have hhalf := h (1 / 2) (by norm_num) (by norm_num)
    simp only [pow_zero, one_mul] at hhalf; linarith
  · set n : ℕ := m + 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.succ_pos m
    set ε : ℝ := min (1 / 2) ((x - M) / (2 * (n : ℝ) * x))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_le_rhs : ε ≤ (x - M) / (2 * (n : ℝ) * x) := min_le_right _ _
    have hbound := h (1 - ε) (by linarith) (by linarith)
    have hbern := one_sub_mul_le_pow hε_pos.le (by linarith) n
    have hstep1 : (1 - (n : ℝ) * ε) * x ≤ (1 - ε) ^ n * x :=
      mul_le_mul_of_nonneg_right hbern hxpos.le
    have hmul_ε : (n : ℝ) * ε * x ≤ (x - M) / 2 := by
      have hden : 0 < 2 * (n : ℝ) * x := by positivity
      have h1 : ε * (2 * (n : ℝ) * x) ≤ x - M := (le_div_iff₀ hden).mp hε_le_rhs
      linarith
    linarith

private theorem norm_pow_four_of_lt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a c : ℂ} {K : ℝ} {k : ℕ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K)
    (hca : ‖c‖ ≤ ‖a‖) (ha1 : ‖a‖ < 1) (hk : 2 ≤ k) :
    ‖A ^ k‖ ≤ 4 * K := by
  set ρ : ℝ := ‖a‖
  rcases eq_or_lt_of_le (norm_nonneg a) with hρ0 | hρpos
  · have ha0 : a = 0 := norm_eq_zero.mp hρ0.symm
    have hc0 : c = 0 := norm_eq_zero.mp (le_antisymm (by linarith [hca]) (norm_nonneg c))
    have hsq : A ^ 2 = 0 := by rw [sq]; simpa [ha0, hc0] using hfac
    have hpow0 : A ^ k = 0 := by rw [← Nat.add_sub_of_le hk, pow_add, hsq, zero_mul]
    rw [hpow0, norm_zero]; positivity
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    set u : ℝ := (k : ℝ) * (1 - ρ) / ρ
    set v : ℝ := (k : ℝ) * (ρ - ‖c‖) / ρ
    set d : ℝ := (k : ℝ) * ‖a - c‖ / ρ
    by_cases hu3 : 3 ≤ u
    · exact norm_pow_le_four_of_u_ge_three hfac hK1 hA hca hρpos ha1 hk hu3
    · by_cases hd4 : 4 ≤ d
      · exact norm_pow_le_four_of_d_ge_four hfac hK1 hA hca hρpos ha1 hk hd4
      · push Not at hu3 hd4
        have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg hk_pos.le (by linarith)) hρpos.le
        have hv_nn : 0 ≤ v := div_nonneg (mul_nonneg hk_pos.le (by linarith)) hρpos.le
        have hd_nn : 0 ≤ d := div_nonneg (mul_nonneg hk_pos.le (norm_nonneg _)) hρpos.le
        have hv_le_d : v ≤ d :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_sub_norm_le a c) hk_pos.le) hρpos.le
        have hS_pos : (0 : ℝ) < (quadScale : ℝ) := quadScale_pos
        rcases eq_or_lt_of_le hk with rfl | hk3_lt
        · obtain ⟨st', hst'⟩ := Option.isSome_iff_exists.mp quadStream2_valid
          have hv2 : v ≤ 2 := by
            dsimp [v]; rw [div_le_iff₀ hρpos]; nlinarith [norm_nonneg c]
          have h0_le : ∀ x : ℝ, 0 ≤ x → ((0 : ℕ) : ℝ) / (quadScale : ℝ) ≤ x := fun x hx => by
            simpa using hx
          refine verifyQuadStream_sound
            (checkQuadLeafNat2_sound hfac hK1 hA hca hρpos ha1)
            3322 quadStream2 0 (3 * quadScale) 0 (2 * quadScale) 0 (4 * quadScale) st' hst'
            (h0_le u hu_nn) ?_ (h0_le v hv_nn) ?_ (h0_le d hd_nn) ?_
          · rw [Nat.cast_mul, mul_div_cancel_right₀ _ hS_pos.ne']; exact hu3.le
          · rw [Nat.cast_mul, mul_div_cancel_right₀ _ hS_pos.ne']; exact hv2
          · rw [Nat.cast_mul, mul_div_cancel_right₀ _ hS_pos.ne']; exact hd4.le
        · have hk3 : 3 ≤ k := by omega
          obtain ⟨st', hst'⟩ := Option.isSome_iff_exists.mp quadStream3_valid
          have h0_le : ∀ x : ℝ, 0 ≤ x → ((0 : ℕ) : ℝ) / (quadScale : ℝ) ≤ x := fun x hx => by
            simpa using hx
          refine verifyQuadStream_sound
            (checkQuadLeafNat3_sound hfac hK1 hA hca hρpos ha1 hk3)
            4808 quadStream3 0 (3 * quadScale) 0 (4 * quadScale) 0 (4 * quadScale) st' hst'
            (h0_le u hu_nn) ?_ (h0_le v hv_nn) ?_ (h0_le d hd_nn) ?_
          · rw [Nat.cast_mul, mul_div_cancel_right₀ _ hS_pos.ne']; exact hu3.le
          · rw [Nat.cast_mul, mul_div_cancel_right₀ _ hS_pos.ne']; linarith
          · rw [Nat.cast_mul, mul_div_cancel_right₀ _ hS_pos.ne']; exact hd4.le

/-- **Sharp arbitrary-dimension Banach quadratic Kreiss theorem**: for every bounded operator `A`
on an arbitrary complex Banach space `E` annihilated by a nonzero polynomial of degree at most `2`,
`IsKreissBounded A K` (`1 ≤ K`) implies `‖A ^ k‖ ≤ 4 * K` for all `k : ℕ`. -/
theorem norm_pow_le_four_mul_banach_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {K : ℝ}
    (hquad : IsAnnihilatedByQuadratic A) (hK1 : 1 ≤ K) (hA : IsKreissBounded A K) (k : ℕ) :
    ‖A ^ k‖ ≤ 4 * K := by
  match k with
  | 0 =>
    rw [pow_zero]
    have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith
  | 1 =>
    rw [pow_one]
    exact norm_le_four_mul_of_banach hK1 hA
  | m + 2 =>
    obtain ⟨a, c, hfac⟩ := (isAnnihilatedByQuadratic_iff_exists_roots A).mp hquad
    have hdeg1 : ∀ r : ℂ, A - r • (1 : E →L[ℂ] E) = 0 → ‖A ^ (m + 2)‖ ≤ 4 * K := by
      intro r hr
      have hAr : A = r • (1 : E →L[ℂ] E) := sub_eq_zero.mp hr
      by_cases hnt : Nontrivial E
      · obtain ⟨v, hv⟩ := exists_ne (0 : E)
        have heig : A v = r • v := by rw [hAr]; simp
        have hr_le : ‖r‖ ≤ 1 := norm_le_one_of_mem_spectrum_of_isKreissBounded hA
          (TruthMines.Core.mem_spectrum_of_eigenvector A hv heig)
        rw [hAr, smul_pow, one_pow, norm_smul, norm_pow]
        have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        have hpow : ‖r‖ ^ (m + 2) ≤ 1 := pow_le_one₀ (norm_nonneg r) hr_le
        have hprod : ‖r‖ ^ (m + 2) * ‖(1 : E →L[ℂ] E)‖ ≤ 1 :=
          (mul_le_mul hpow h1 (norm_nonneg _) zero_le_one).trans (by norm_num)
        linarith
      · rw [not_nontrivial_iff_subsingleton] at hnt
        have hzero : A ^ (m + 2) = 0 := Subsingleton.elim _ _
        rw [hzero, norm_zero]; positivity
    by_cases ha_eq : A - a • (1 : E →L[ℂ] E) = 0
    · exact hdeg1 a ha_eq
    · by_cases hc_eq : A - c • (1 : E →L[ℂ] E) = 0
      · exact hdeg1 c hc_eq
      · have hmem_spec : ∀ r s : ℂ,
            (A - r • (1 : E →L[ℂ] E)) * (A - s • (1 : E →L[ℂ] E)) = 0 →
            A - s • (1 : E →L[ℂ] E) ≠ 0 → ‖r‖ ≤ 1 := by
          intro r s hfs hsne
          have hex : ∃ x : E, (A - s • (1 : E →L[ℂ] E)) x ≠ 0 := by
            by_contra hall; push Not at hall
            exact hsne (ContinuousLinearMap.ext hall)
          obtain ⟨x, hx⟩ := hex
          have heig : A ((A - s • (1 : E →L[ℂ] E)) x) = r • ((A - s • (1 : E →L[ℂ] E)) x) := by
            have h0 := congrArg (fun (L : E →L[ℂ] E) => L x) hfs
            simp only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self, zero_apply] at h0
            exact sub_eq_zero.mp h0
          exact norm_le_one_of_mem_spectrum_of_isKreissBounded hA
            (TruthMines.Core.mem_spectrum_of_eigenvector A hx heig)
        have ha_le1 : ‖a‖ ≤ 1 := hmem_spec a c hfac hc_eq
        have hfac_sw : (A - c • (1 : E →L[ℂ] E)) * (A - a • (1 : E →L[ℂ] E)) = 0 := by
          rw [quadratic_comm, hfac]
        have hc_le1 : ‖c‖ ≤ 1 := hmem_spec c a hfac_sw ha_eq
        have hord : ∃ a₀ c₀ : ℂ, ‖c₀‖ ≤ ‖a₀‖ ∧ ‖a₀‖ ≤ 1 ∧
            (A - a₀ • (1 : E →L[ℂ] E)) * (A - c₀ • (1 : E →L[ℂ] E)) = 0 := by
          rcases le_total ‖c‖ ‖a‖ with hle | hle
          · exact ⟨a, c, hle, ha_le1, hfac⟩
          · exact ⟨c, a, hle, hc_le1, hfac_sw⟩
        obtain ⟨a₀, c₀, hca, ha1, hfac₀⟩ := hord
        refine le_of_mul_pow_le_for_Ioo (m + 2) (by positivity) fun η hη0 hη1 => ?_
        have hηA : IsKreissBounded ((η : ℂ) • A) K := isKreissBounded_smul_of_mem_Ioo hη0 hη1 hA
        have hfac' : ((η : ℂ) • A - ((η : ℂ) * a₀) • (1 : E →L[ℂ] E)) *
            ((η : ℂ) • A - ((η : ℂ) * c₀) • (1 : E →L[ℂ] E)) = 0 := by
          have h1 : (η : ℂ) • A - ((η : ℂ) * a₀) • (1 : E →L[ℂ] E) =
              (η : ℂ) • (A - a₀ • (1 : E →L[ℂ] E)) := by rw [smul_sub, smul_smul]
          have h2 : (η : ℂ) • A - ((η : ℂ) * c₀) • (1 : E →L[ℂ] E) =
              (η : ℂ) • (A - c₀ • (1 : E →L[ℂ] E)) := by rw [smul_sub, smul_smul]
          rw [h1, h2, smul_mul_smul_comm, hfac₀, smul_zero]
        have hca' : ‖(η : ℂ) * c₀‖ ≤ ‖(η : ℂ) * a₀‖ := by
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left hca (norm_nonneg _)
        have ha1' : ‖(η : ℂ) * a₀‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη0.le]; nlinarith
        have hbound := norm_pow_four_of_lt_one hfac' hK1 hηA hca' ha1' (by omega : 2 ≤ m + 2)
        rw [smul_pow, norm_smul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hη0.le] at hbound
        exact hbound

/-- On any complex normed space `E` of dimension at most `2`, every finite-Kreiss-constant operator
satisfies `M(A) / 𝒦(A) ≤ 4`. -/
theorem powerSup_div_kreissConstant_le_four_of_finrank_le_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (hdim : Module.finrank ℂ E ≤ 2) (A : E →L[ℂ] E) (hfin : kreissConstant A ≠ ⊤) :
    powerSup A / kreissConstant A ≤ (4 : ℝ≥0∞) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  by_cases hnt : Nontrivial E
  · set K : ℝ := (kreissConstant A).toReal
    have hA : IsKreissBounded A K := isKreissBounded_toReal hfin
    have hK1 : 1 ≤ K := one_le_of_isKreissBounded hA
    have hKpos : 0 < K := by linarith
    have hquad : IsAnnihilatedByQuadratic A :=
      isAnnihilatedByQuadratic_of_finrank_le_two hdim A
    have hKA_eq : kreissConstant A = ENNReal.ofReal K := (ENNReal.ofReal_toReal hfin).symm
    have hpow_le : powerSup A ≤ ENNReal.ofReal (4 * K) :=
      iSup_le fun k => ENNReal.ofReal_le_ofReal (norm_pow_le_four_mul_banach_quadratic hquad hK1 hA k)
    have h4 : ENNReal.ofReal 4 = (4 : ℝ≥0∞) := by norm_num
    calc powerSup A / kreissConstant A
        ≤ ENNReal.ofReal (4 * K) / ENNReal.ofReal K := by
          rw [hKA_eq]; exact ENNReal.div_le_div_right hpow_le (ENNReal.ofReal K)
      _ = ENNReal.ofReal ((4 * K) / K) := (ENNReal.ofReal_div_of_pos hKpos).symm
      _ = ENNReal.ofReal 4 := by rw [mul_div_cancel_right₀ _ hKpos.ne']
      _ = (4 : ℝ≥0∞) := h4
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hpow0 : powerSup A = 0 := by
      unfold powerSup
      refine le_antisymm (iSup_le fun k => ?_) bot_le
      have h0 : A ^ k = 0 := Subsingleton.elim _ _
      simp [h0]
    rw [hpow0, ENNReal.zero_div]
    exact bot_le

/-- On any complex normed space `E` of dimension at most `2`, `normKreissMultiplier E ≤ 4`. -/
theorem normKreissMultiplier_le_four_of_finrank_le_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (hdim : Module.finrank ℂ E ≤ 2) :
    normKreissMultiplier E ≤ (4 : ℝ≥0∞) :=
  iSup_le fun A => iSup_le fun hfin =>
    powerSup_div_kreissConstant_le_four_of_finrank_le_two hdim A hfin

/-- **Exact two-dimensional arbitrary-norm Kreiss multiplier theorem (`C(2) = 4`)**: on every
two-dimensional complex normed space `E`, `C_{‖·‖}(E) = 4`. -/
theorem normKreissMultiplier_eq_four_of_finrank_eq_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (hdim : Module.finrank ℂ E = 2) :
    normKreissMultiplier E = (4 : ℝ≥0∞) :=
  le_antisymm
    (normKreissMultiplier_le_four_of_finrank_le_two (by omega))
    (four_le_normKreissMultiplier_of_two_le_finrank (by omega))

end MainQuadraticTheorems

end TruthMines.CubicKreissPowerBounds
