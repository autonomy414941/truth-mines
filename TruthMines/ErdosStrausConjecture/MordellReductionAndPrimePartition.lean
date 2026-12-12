import TruthMines.ErdosStrausConjecture.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Mordell Reduction Modulo 840 and Unified Type I / Type II Prime Partition

This module proves:
1. Explicit polynomial Egyptian fraction witnesses covering every residue class
   outside `{1, 121, 169, 289, 361, 529} (mod 840)`.
2. The complete non-weakening equivalence `erdosStraus_iff_prime_mordell_classes`.
3. The exact ordered prime partition `prime_egyptian_exact_partition`.
4. The unified divisor-of-`x^2` bijective characterization for both Type I and Type II
   solutions (`typeOne_iff_divisor_sq` and `typeTwo_iff_divisor_sq`).
-/

namespace TruthMines.ErdosStrausConjecture

/-! ## Explicit Congruence-Class Witnesses -/

theorem erdosStrausAt_even {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) : ErdosStrausAt n :=
  erdosStrausAt_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero heven) erdosStrausAt_two

theorem erdosStrausAt_mod_three_eq_zero {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 = 0) :
    ErdosStrausAt n :=
  erdosStrausAt_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod) erdosStrausAt_three

theorem erdosStrausAt_mod_three_eq_two {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 = 2) :
    ErdosStrausAt n := by
  let q := (n + 1) / 3
  have hq : 3 * q = n + 1 := by omega
  have hqp : 0 < q := by omega
  refine ⟨q, n, n * q, hqp, by omega, Nat.mul_pos (by omega) hqp, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 9)
  calc 9 * (4 * q * n * (n * q))
      = 4 * n ^ 2 * (3 * q) ^ 2 := by ring
    _ = 4 * n ^ 2 * (n + 1) ^ 2 := by rw [hq]
    _ = n * (3 * n ^ 2 * (n + 1) + (n + 1) ^ 2 * n + 3 * n * (n + 1)) := by ring
    _ = n * (3 * n ^ 2 * (3 * q) + (3 * q) ^ 2 * n + 3 * n * (3 * q)) := by rw [hq]
    _ = 9 * (n * (n * (n * q) + q * (n * q) + q * n)) := by ring

theorem erdosStrausAt_mod_four_eq_three {n : ℕ} (hmod : n % 4 = 3) : ErdosStrausAt n := by
  let q := (n + 1) / 4
  have hq : 4 * q = n + 1 := by omega
  have hqp : 0 < q := by omega
  have hnp : 0 < n := by omega
  refine ⟨q, q * n + 1, q * n * (q * n + 1), hqp, by omega,
    Nat.mul_pos (Nat.mul_pos hqp hnp) (by omega), ?_⟩
  calc 4 * q * (q * n + 1) * (q * n * (q * n + 1))
      = (4 * q) * q * n * (q * n + 1) ^ 2 := by ring
    _ = (n + 1) * q * n * (q * n + 1) ^ 2 := by rw [hq]
    _ = n * ((q * n + 1) * (q * n * (q * n + 1)) + q * (q * n * (q * n + 1)) + q * (q * n + 1)) := by
        ring

theorem erdosStrausAt_mod_eight_eq_five {n : ℕ} (hmod : n % 8 = 5) : ErdosStrausAt n := by
  let m := n / 8
  have hm : n = 8 * m + 5 := by omega
  have hnp : 0 < n := by omega
  refine ⟨2 * m + 2, (m + 1) * n, (2 * m + 2) * n, by omega,
    Nat.mul_pos (by omega) hnp, Nat.mul_pos (by omega) hnp, ?_⟩
  rw [hm]
  ring

theorem erdosStrausAt_mod_twentyfour_ne_one {n : ℕ} (hn : 2 ≤ n) (hne : n % 24 ≠ 1) :
    ErdosStrausAt n := by
  by_cases h2 : n % 2 = 0
  · exact erdosStrausAt_even hn h2
  · by_cases h4 : n % 4 = 3
    · exact erdosStrausAt_mod_four_eq_three h4
    · by_cases h8 : n % 8 = 5
      · exact erdosStrausAt_mod_eight_eq_five h8
      · by_cases h30 : n % 3 = 0
        · exact erdosStrausAt_mod_three_eq_zero hn h30
        · by_cases h32 : n % 3 = 2
          · exact erdosStrausAt_mod_three_eq_two hn h32
          · exfalso; omega

theorem erdosStrausAt_mod_five_eq_zero {n : ℕ} (hn : 2 ≤ n) (hmod : n % 5 = 0) :
    ErdosStrausAt n :=
  erdosStrausAt_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod) erdosStrausAt_five

theorem erdosStrausAt_mod_five_eq_two_of_twentyfour {n : ℕ}
    (h24 : n % 24 = 1) (h5 : n % 5 = 2) : ErdosStrausAt n := by
  let x := (n + 3) / 4
  have hx : 4 * x = n + 3 := by omega
  let q := x / 5
  have hq : 5 * q = x := by omega
  have hqp : 0 < q := by omega
  have hnp : 0 < n := by omega
  have hxp : 0 < x := by omega
  have hnx_mod : (n * x + 5) % 3 = 0 := by
    have hn3 : n % 3 = 1 := by omega
    have hx3 : x % 3 = 1 := by omega
    have hmul3 : (n * x) % 3 = (n % 3 * (x % 3)) % 3 := Nat.mul_mod n x 3
    rw [hn3, hx3] at hmul3
    omega
  let y := (n * x + 5) / 3
  have hy : 3 * y = n * x + 5 := by omega
  have hyp : 0 < y := by omega
  refine ⟨x, y, n * q * y, hxp, hyp, Nat.mul_pos (Nat.mul_pos hnp hqp) hyp, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3)
  calc 3 * (4 * x * y * (n * q * y))
      = n * y ^ 2 * q * 3 * (4 * x) := by ring
    _ = n * y ^ 2 * q * 3 * (n + 3) := by rw [hx]
    _ = n ^ 2 * y ^ 2 * q * 3 + n * y * q * (3 * y) * 3 := by ring
    _ = n ^ 2 * y ^ 2 * q * 3 + n * y * q * (n * x + 5) * 3 := by rw [hy]
    _ = n ^ 2 * y ^ 2 * q * 3 + n ^ 2 * y * q * x * 3 + n * y * (5 * q) * 3 := by ring
    _ = n ^ 2 * y ^ 2 * q * 3 + n ^ 2 * y * q * x * 3 + n * y * x * 3 := by rw [hq]
    _ = 3 * (n * (y * (n * q * y) + x * (n * q * y) + x * y)) := by ring

theorem erdosStrausAt_mod_five_eq_three_of_twentyfour {n : ℕ}
    (h24 : n % 24 = 1) (h5 : n % 5 = 3) : ErdosStrausAt n := by
  let x := (n + 15) / 4
  have hx : 4 * x = n + 15 := by omega
  let q := x / 2
  have hq : 2 * q = x := by omega
  let t := (n + 2) / 15
  have ht : 15 * t = n + 2 := by omega
  have hnp : 0 < n := by omega
  have hxp : 0 < x := by omega
  have hqp : 0 < q := by omega
  have htp : 0 < t := by omega
  refine ⟨x, t * x, n * q * t, hxp, Nat.mul_pos htp hxp,
    Nat.mul_pos (Nat.mul_pos hnp hqp) htp, ?_⟩
  calc 4 * x * (t * x) * (n * q * t)
      = (4 * x) * t ^ 2 * x * n * q := by ring
    _ = (n + 15) * t ^ 2 * x * n * q := by rw [hx]
    _ = n ^ 2 * t ^ 2 * x * q + (15 * t) * t * x * n * q := by ring
    _ = n ^ 2 * t ^ 2 * x * q + (n + 2) * t * x * n * q := by rw [ht]
    _ = n ^ 2 * t ^ 2 * x * q + n ^ 2 * t * x * q + n * t * x * (2 * q) := by ring
    _ = n ^ 2 * t ^ 2 * x * q + n ^ 2 * t * x * q + n * t * x * x := by rw [hq]
    _ = n * (t * x * (n * q * t) + x * (n * q * t) + x * (t * x)) := by ring

theorem erdosStrausAt_mod_seven_eq_zero {n : ℕ} (hn : 2 ≤ n) (hmod : n % 7 = 0) :
    ErdosStrausAt n :=
  erdosStrausAt_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod) erdosStrausAt_seven

theorem erdosStrausAt_mod_seven_eq_three {n : ℕ} (hmod : n % 7 = 3) : ErdosStrausAt n := by
  let y := (2 * n + 1) / 7
  have hy : 7 * y = 2 * n + 1 := by omega
  have hnp : 0 < n := by omega
  have hyp : 0 < y := by omega
  refine ⟨2 * n, y, 2 * n * y, by omega, hyp, Nat.mul_pos (by omega) hyp, ?_⟩
  calc 4 * (2 * n) * y * (2 * n * y)
      = 2 * n ^ 2 * y * (7 * y) + 2 * n ^ 2 * y ^ 2 := by ring
    _ = 2 * n ^ 2 * y * (2 * n + 1) + 2 * n ^ 2 * y ^ 2 := by rw [hy]
    _ = n * (y * (2 * n * y) + 2 * n * (2 * n * y) + 2 * n * y) := by ring

theorem erdosStrausAt_mod_seven_eq_five {n : ℕ} (hmod : n % 7 = 5) : ErdosStrausAt n := by
  let t := (n + 2) / 7
  have ht : 7 * t = n + 2 := by omega
  have hnp : 0 < n := by omega
  have htp : 0 < t := by omega
  refine ⟨2 * n, 2 * t, n * t, by omega, by omega, Nat.mul_pos hnp htp, ?_⟩
  calc 4 * (2 * n) * (2 * t) * (n * t)
      = 2 * n ^ 2 * t * (7 * t) + 2 * n ^ 2 * t ^ 2 := by ring
    _ = 2 * n ^ 2 * t * (n + 2) + 2 * n ^ 2 * t ^ 2 := by rw [ht]
    _ = n * (2 * t * (n * t) + 2 * n * (n * t) + 2 * n * (2 * t)) := by ring

theorem erdosStrausAt_mod_seven_eq_six {n : ℕ} (hmod : n % 7 = 6) : ErdosStrausAt n := by
  let t := (n + 1) / 7
  have ht : 7 * t = n + 1 := by omega
  have hnp : 0 < n := by omega
  have htp : 0 < t := by omega
  refine ⟨2 * n, 2 * t, 2 * n * t, by omega, by omega, Nat.mul_pos (by omega) htp, ?_⟩
  calc 4 * (2 * n) * (2 * t) * (2 * n * t)
      = 4 * n ^ 2 * t * (7 * t) + 4 * n ^ 2 * t ^ 2 := by ring
    _ = 4 * n ^ 2 * t * (n + 1) + 4 * n ^ 2 * t ^ 2 := by rw [ht]
    _ = n * (2 * t * (2 * n * t) + 2 * n * (2 * n * t) + 2 * n * (2 * t)) := by ring

/-- Every `n ≥ 2` outside Mordell's six residue classes modulo `840` satisfies `ErdosStrausAt n`. -/
theorem erdosStrausAt_of_not_mordellExceptional {n : ℕ} (hn : 2 ≤ n)
    (hnot : ¬ IsMordellExceptionalModEightForty (n % 840)) : ErdosStrausAt n := by
  by_cases h24 : n % 24 ≠ 1
  · exact erdosStrausAt_mod_twentyfour_ne_one hn h24
  · rw [not_not] at h24
    by_cases h50 : n % 5 = 0
    · exact erdosStrausAt_mod_five_eq_zero hn h50
    · by_cases h52 : n % 5 = 2
      · exact erdosStrausAt_mod_five_eq_two_of_twentyfour h24 h52
      · by_cases h53 : n % 5 = 3
        · exact erdosStrausAt_mod_five_eq_three_of_twentyfour h24 h53
        · by_cases h70 : n % 7 = 0
          · exact erdosStrausAt_mod_seven_eq_zero hn h70
          · by_cases h73 : n % 7 = 3
            · exact erdosStrausAt_mod_seven_eq_three h73
            · by_cases h75 : n % 7 = 5
              · exact erdosStrausAt_mod_seven_eq_five h75
              · by_cases h76 : n % 7 = 6
                · exact erdosStrausAt_mod_seven_eq_six h76
                · exfalso
                  apply hnot
                  unfold IsMordellExceptionalModEightForty
                  have r_lt : n % 840 < 840 := Nat.mod_lt n (by norm_num)
                  have r24 : (n % 840) % 24 = 1 := by
                    rw [Nat.mod_mod_of_dvd n (by norm_num : 24 ∣ 840)]; exact h24
                  have r5 : (n % 840) % 5 = n % 5 :=
                    Nat.mod_mod_of_dvd n (by norm_num : 5 ∣ 840)
                  have r7 : (n % 840) % 7 = n % 7 :=
                    Nat.mod_mod_of_dvd n (by norm_num : 7 ∣ 840)
                  let k := (n % 840) / 24
                  have hk_lt : k < 35 := by omega
                  have hk_eq : n % 840 = 24 * k + 1 := by omega
                  rw [hk_eq]
                  interval_cases k <;> omega

/-- Complete non-weakening equivalence: the Erdős–Straus conjecture holds for all `n ≥ 2`
iff it holds for all primes `p` in Mordell's six residue classes modulo `840`. -/
theorem erdosStraus_iff_prime_mordell_classes :
    (∀ n : ℕ, 2 ≤ n → ErdosStrausAt n) ↔
      (∀ p : ℕ, p.Prime → IsMordellExceptionalModEightForty (p % 840) → ErdosStrausAt p) := by
  constructor
  · intro h p hp _
    exact h p hp.two_le
  · intro h n hn
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    have hp_es : ErdosStrausAt p := by
      by_cases hm : IsMordellExceptionalModEightForty (p % 840)
      · exact h p hp hm
      · exact erdosStrausAt_of_not_mordellExceptional hp.two_le hm
    exact erdosStrausAt_of_dvd (by omega) hpdvd hp_es

/-! ## Exact Ordered Prime Partition and Type I / Type II Dichotomy -/

/-- Exact structural partition for any ordered solution `0 < x ≤ y ≤ z` to `4/p = 1/x + 1/y + 1/z`
with prime `p ≥ 5`: `p ∤ x`, `p ∣ z`, `p^2 ∤ x, y, z`, `p < 4 * x ≤ 3 * p`, disjoint
Type I (`p ∤ y`) vs Type II (`p ∣ y`), and `4 * x < 2 * p` in Type II. -/
theorem prime_egyptian_exact_partition {p x y z : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (heq : 4 * x * y * z = p * (y * z + x * z + x * y)) :
    ¬ p ∣ x ∧
    p ∣ z ∧
    ¬ p ^ 2 ∣ x ∧ ¬ p ^ 2 ∣ y ∧ ¬ p ^ 2 ∣ z ∧
    p < 4 * x ∧ 4 * x ≤ 3 * p ∧
    (TypeOneWitness p x y z ∨ TypeTwoWitness p x y z) ∧
    (TypeTwoWitness p x y z → 4 * x < 2 * p) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hz : 0 < z := lt_of_lt_of_le hy hyz
  have hpx_lt : p < 4 * x := by
    have hpos : 0 < x * z + x * y := by positivity
    have h1 : p * (y * z) < p * (y * z + x * z + x * y) := by
      exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
    have hmul : p * (y * z) < 4 * x * (y * z) := by
      calc p * (y * z) < p * (y * z + x * z + x * y) := h1
        _ = 4 * x * (y * z) := by linarith [heq]
    exact Nat.lt_of_mul_lt_mul_right hmul
  have h4x_le : 4 * x ≤ 3 * p := by
    have h1 : x * z ≤ y * z := Nat.mul_le_mul_right z hxy
    have h2 : x * y ≤ y * z := by
      calc x * y ≤ z * y := Nat.mul_le_mul_right y (le_trans hxy hyz)
        _ = y * z := Nat.mul_comm z y
    have h3 : y * z + x * z + x * y ≤ 3 * (y * z) := by omega
    have hmul : 4 * x * (y * z) ≤ 3 * p * (y * z) := by
      calc 4 * x * (y * z) = p * (y * z + x * z + x * y) := by linarith [heq]
        _ ≤ p * (3 * (y * z)) := Nat.mul_le_mul_left p h3
        _ = 3 * p * (y * z) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hy hz)
  have hpx_not_dvd : ¬ p ∣ x := by
    intro hdvd
    rcases hdvd with ⟨k, rfl⟩
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [Nat.mul_zero] at hx; exact absurd hx (Nat.lt_irrefl 0)
      · exact hk
    have h4pk : 4 * (p * k) ≤ 3 * p := h4x_le
    have h1 : 4 * k * p ≤ 3 * p := by linarith
    have h2 : 4 * k ≤ 3 := Nat.le_of_mul_le_mul_right h1 hp.pos
    omega
  have hp_not_dvd_two : ¬ p ∣ 2 := by
    intro h
    have heq2 : p = 2 := ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp h).symm
    omega
  have hp_dvd_xyz : p ∣ x * y * z := by
    have h4dvd : p ∣ 4 * (x * y * z) := ⟨y * z + x * z + x * y, by linarith [heq]⟩
    have hcop : Nat.Coprime p 4 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact (hp.coprime_iff_not_dvd.mpr hp_not_dvd_two).pow_right 2
    exact hcop.dvd_of_dvd_mul_left h4dvd
  have hp_dvd_yz : p ∣ y * z := by
    rcases hp.dvd_mul.mp hp_dvd_xyz with hxy_dvd | hz_dvd
    · rcases hp.dvd_mul.mp hxy_dvd with hx_dvd | hy_dvd
      · exact absurd hx_dvd hpx_not_dvd
      · exact dvd_mul_of_dvd_left hy_dvd z
    · exact dvd_mul_of_dvd_right hz_dvd y
  have h4x_eq : (4 * x - p) + p = 4 * x := Nat.sub_add_cancel hpx_lt.le
  have hp_dvd_z : p ∣ z := by
    rcases hp.dvd_mul.mp hp_dvd_yz with hy_dvd | hz_dvd
    · by_contra hnz
      rcases hy_dvd with ⟨y0, rfl⟩
      have hy0_pos : 0 < y0 := by
        rcases Nat.eq_zero_or_pos y0 with rfl | h
        · rw [Nat.mul_zero] at hy; exact absurd hy (Nat.lt_irrefl 0)
        · exact h
      have heq' : 4 * x * y0 * z = p * y0 * z + x * z + p * x * y0 := by
        have hmul : p * (4 * x * y0 * z) = p * (p * y0 * z + x * z + p * x * y0) := by
          calc p * (4 * x * y0 * z) = 4 * x * (p * y0) * z := by ring
            _ = p * (p * y0 * z + x * z + x * (p * y0)) := heq
            _ = p * (p * y0 * z + x * z + p * x * y0) := by ring
        exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
      have heq_sub : (4 * x - p) * y0 * z = x * z + p * x * y0 := by
        have h1 : (4 * x - p) * y0 * z + p * y0 * z = x * z + p * x * y0 + p * y0 * z := by
          calc (4 * x - p) * y0 * z + p * y0 * z = ((4 * x - p) + p) * y0 * z := by ring
            _ = 4 * x * y0 * z := by rw [h4x_eq]
            _ = x * z + p * x * y0 + p * y0 * z := by linarith [heq']
        exact Nat.add_right_cancel h1
      have hk_pos : x < (4 * x - p) * y0 := by
        have hpxy : 0 < p * x * y0 := Nat.mul_pos (Nat.mul_pos hp.pos hx) hy0_pos
        have hlt : x * z < (4 * x - p) * y0 * z := by omega
        exact Nat.lt_of_mul_lt_mul_right hlt
      have hk_eq : ((4 * x - p) * y0 - x) * z = p * x * y0 := by
        have hsub : ((4 * x - p) * y0 - x) + x = (4 * x - p) * y0 := Nat.sub_add_cancel hk_pos.le
        have h1 : ((4 * x - p) * y0 - x) * z + x * z = p * x * y0 + x * z := by
          calc ((4 * x - p) * y0 - x) * z + x * z = (((4 * x - p) * y0 - x) + x) * z := by ring
            _ = (4 * x - p) * y0 * z := by rw [hsub]
            _ = p * x * y0 + x * z := by linarith [heq_sub]
        exact Nat.add_right_cancel h1
      have hpdvd_k : p ∣ ((4 * x - p) * y0 - x) := by
        have hpdvd_prod : p ∣ ((4 * x - p) * y0 - x) * z := ⟨x * y0, by linarith [hk_eq]⟩
        exact (hp.dvd_mul.mp hpdvd_prod).resolve_right hnz
      have hk_ge_p : p ≤ (4 * x - p) * y0 - x :=
        Nat.le_of_dvd (by omega) hpdvd_k
      have hk_le_x : (4 * x - p) * y0 - x ≤ x := by
        have hle : p * x * y0 ≤ x * z := by
          calc p * x * y0 = x * (p * y0) := by ring
            _ ≤ x * z := Nat.mul_le_mul_left x hyz
        have hmul_le : ((4 * x - p) * y0 - x) * z ≤ x * z := by linarith [hk_eq]
        exact Nat.le_of_mul_le_mul_right hmul_le hz
      omega
    · exact hz_dvd
  have hnot_p2_x : ¬ p ^ 2 ∣ x := by
    intro h
    exact hpx_not_dvd (dvd_trans (⟨p, by ring⟩) h)
  have hnot_p2_yz : ¬ p ^ 2 ∣ y ∧ ¬ p ^ 2 ∣ z := by
    by_cases hy_dvd : p ∣ y
    · rcases hy_dvd with ⟨y0, rfl⟩
      rcases hp_dvd_z with ⟨z0, rfl⟩
      have hy0_pos : 0 < y0 := by
        rcases Nat.eq_zero_or_pos y0 with rfl | h
        · rw [Nat.mul_zero] at hy; exact absurd hy (Nat.lt_irrefl 0)
        · exact h
      have hz0_pos : 0 < z0 := by
        rcases Nat.eq_zero_or_pos z0 with rfl | h
        · rw [Nat.mul_zero] at hz; exact absurd hz (Nat.lt_irrefl 0)
        · exact h
      have hy0z0 : y0 ≤ z0 := Nat.le_of_mul_le_mul_left hyz hp.pos
      have heq2 : 4 * x * y0 * z0 = p * y0 * z0 + x * z0 + x * y0 := by
        have hmul : p ^ 2 * (4 * x * y0 * z0) = p ^ 2 * (p * y0 * z0 + x * z0 + x * y0) := by
          calc p ^ 2 * (4 * x * y0 * z0) = 4 * x * (p * y0) * (p * z0) := by ring
            _ = p * ((p * y0) * (p * z0) + x * (p * z0) + x * (p * y0)) := heq
            _ = p ^ 2 * (p * y0 * z0 + x * z0 + x * y0) := by ring
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) hmul
      have hnot_y0_and_z0 : ¬ (p ∣ y0 ∧ p ∣ z0) := by
        rintro ⟨⟨y1, rfl⟩, ⟨z1, rfl⟩⟩
        have hy1_pos : 0 < y1 := by
          rcases Nat.eq_zero_or_pos y1 with rfl | h
          · rw [Nat.mul_zero] at hy0_pos; exact absurd hy0_pos (Nat.lt_irrefl 0)
          · exact h
        have hz1_pos : 0 < z1 := by
          rcases Nat.eq_zero_or_pos z1 with rfl | h
          · rw [Nat.mul_zero] at hz0_pos; exact absurd hz0_pos (Nat.lt_irrefl 0)
          · exact h
        have heq3 : (4 * x - p) * p * y1 * z1 = x * (y1 + z1) := by
          have h1 : (4 * x - p) * p * y1 * z1 + p ^ 2 * y1 * z1 = x * (y1 + z1) + p ^ 2 * y1 * z1 := by
            have hmul : p * ((4 * x - p) * p * y1 * z1 + p ^ 2 * y1 * z1) =
                p * (x * (y1 + z1) + p ^ 2 * y1 * z1) := by
              calc p * ((4 * x - p) * p * y1 * z1 + p ^ 2 * y1 * z1)
                  = ((4 * x - p) + p) * (p * y1) * (p * z1) := by ring
                _ = 4 * x * (p * y1) * (p * z1) := by rw [h4x_eq]
                _ = p * (p * y1) * (p * z1) + x * (p * z1) + x * (p * y1) := heq2
                _ = p * (x * (y1 + z1) + p ^ 2 * y1 * z1) := by ring
            exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
          exact Nat.add_right_cancel h1
        have hp_dvd_sum : p ∣ y1 + z1 := by
          have h1 : p ∣ x * (y1 + z1) := ⟨(4 * x - p) * y1 * z1, by linarith [heq3]⟩
          exact (hp.dvd_mul.mp h1).resolve_left hpx_not_dvd
        have hsum_ge_p : p ≤ y1 + z1 := Nat.le_of_dvd (by omega) hp_dvd_sum
        have hxp_lt : x < p := by omega
        have hlt : y1 * z1 < y1 + z1 := by
          have h_lhs : p * (y1 * z1) ≤ (4 * x - p) * p * y1 * z1 := by
            calc p * (y1 * z1) = 1 * p * y1 * z1 := by ring
              _ ≤ (4 * x - p) * p * y1 * z1 := by
                  have hge1 : 1 ≤ 4 * x - p := by omega
                  exact Nat.mul_le_mul_right z1 (Nat.mul_le_mul_right y1 (Nat.mul_le_mul_right p hge1))
          have h_rhs : x * (y1 + z1) < p * (y1 + z1) :=
            Nat.mul_lt_mul_of_pos_right hxp_lt (by omega)
          have hmul : p * (y1 * z1) < p * (y1 + z1) := by omega
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hy1_eq1 : y1 = 1 := by nlinarith
        subst hy1_eq1
        by_cases he2 : 2 ≤ 4 * x - p
        · have h1 : 2 * p * z1 ≤ (4 * x - p) * p * 1 * z1 := by
            have : 2 * p ≤ (4 * x - p) * p := Nat.mul_le_mul_right p he2
            calc 2 * p * z1 = (2 * p) * 1 * z1 := by ring
              _ ≤ (4 * x - p) * p * 1 * z1 := Nat.mul_le_mul_right z1 (Nat.mul_le_mul_right 1 this)
          have h2 : x * (1 + z1) ≤ 2 * x * z1 := by
            have : 1 + z1 ≤ 2 * z1 := by omega
            calc x * (1 + z1) ≤ x * (2 * z1) := Nat.mul_le_mul_left x this
              _ = 2 * x * z1 := by ring
          have h3 : 2 * x * z1 < 2 * p * z1 := by
            have : 2 * x < 2 * p := by omega
            exact Nat.mul_lt_mul_of_pos_right this hz1_pos
          omega
        · have he1 : 4 * x - p = 1 := by omega
          have hmul : p * z1 = x * (1 + z1) := by
            rw [he1] at heq3; linarith [heq3]
          have h4x : 4 * x = p + 1 := by omega
          have h4pz : 4 * p * z1 = (p + 1) * (1 + z1) := by
            calc 4 * p * z1 = 4 * (p * z1) := by ring
              _ = (4 * x) * (1 + z1) := by rw [hmul]; ring
              _ = (p + 1) * (1 + z1) := by rw [h4x]
          have h3pz : 3 * p * z1 = p + z1 + 1 := by linarith [h4pz]
          have h5z : 5 * z1 ≤ p * z1 := Nat.mul_le_mul_right z1 hp5
          have h15 : 15 * z1 ≤ 3 * p * z1 := by linarith
          have hp_le_z : p ≤ 1 + z1 := hsum_ge_p
          omega
      have hnot_y0 : ¬ p ∣ y0 := by
        intro hy0
        have hp_xz0 : p ∣ x * z0 := by
          rcases hy0 with ⟨y1, rfl⟩
          have hle : p * y1 * z0 + x * y1 ≤ 4 * x * y1 * z0 := by
            have hp_le : p * (p * y1 * z0 + x * y1) ≤ p * (4 * x * y1 * z0) := by
              calc p * (p * y1 * z0 + x * y1)
                  ≤ p * (p * y1 * z0 + x * y1) + x * z0 := Nat.le_add_right _ _
                _ = p * (p * y1) * z0 + x * z0 + x * (p * y1) := by ring
                _ = 4 * x * (p * y1) * z0 := heq2.symm
                _ = p * (4 * x * y1 * z0) := by ring
            exact Nat.le_of_mul_le_mul_left hp_le hp.pos
          refine ⟨4 * x * y1 * z0 - p * y1 * z0 - x * y1, ?_⟩
          have hsub : (4 * x * y1 * z0 - p * y1 * z0 - x * y1) + (p * y1 * z0 + x * y1) =
              4 * x * y1 * z0 := by omega
          have h1 : x * z0 + p * (p * y1 * z0 + x * y1) =
              p * (4 * x * y1 * z0 - p * y1 * z0 - x * y1) + p * (p * y1 * z0 + x * y1) := by
            calc x * z0 + p * (p * y1 * z0 + x * y1)
                = p * (p * y1) * z0 + x * z0 + x * (p * y1) := by ring
              _ = 4 * x * (p * y1) * z0 := heq2.symm
              _ = p * (4 * x * y1 * z0) := by ring
              _ = p * ((4 * x * y1 * z0 - p * y1 * z0 - x * y1) + (p * y1 * z0 + x * y1)) := by
                  rw [hsub]
              _ = p * (4 * x * y1 * z0 - p * y1 * z0 - x * y1) + p * (p * y1 * z0 + x * y1) := by ring
          exact Nat.add_right_cancel h1
        exact hnot_y0_and_z0 ⟨hy0, (hp.dvd_mul.mp hp_xz0).resolve_left hpx_not_dvd⟩
      have hnot_z0 : ¬ p ∣ z0 := by
        intro hz0
        have hp_xy0 : p ∣ x * y0 := by
          rcases hz0 with ⟨z1, rfl⟩
          have hle : p * y0 * z1 + x * z1 ≤ 4 * x * y0 * z1 := by
            have hp_le : p * (p * y0 * z1 + x * z1) ≤ p * (4 * x * y0 * z1) := by
              calc p * (p * y0 * z1 + x * z1)
                  ≤ p * (p * y0 * z1 + x * z1) + x * y0 := Nat.le_add_right _ _
                _ = p * y0 * (p * z1) + x * (p * z1) + x * y0 := by ring
                _ = 4 * x * y0 * (p * z1) := heq2.symm
                _ = p * (4 * x * y0 * z1) := by ring
            exact Nat.le_of_mul_le_mul_left hp_le hp.pos
          refine ⟨4 * x * y0 * z1 - p * y0 * z1 - x * z1, ?_⟩
          have hsub : (4 * x * y0 * z1 - p * y0 * z1 - x * z1) + (p * y0 * z1 + x * z1) =
              4 * x * y0 * z1 := by omega
          have h1 : x * y0 + p * (p * y0 * z1 + x * z1) =
              p * (4 * x * y0 * z1 - p * y0 * z1 - x * z1) + p * (p * y0 * z1 + x * z1) := by
            calc x * y0 + p * (p * y0 * z1 + x * z1)
                = p * y0 * (p * z1) + x * (p * z1) + x * y0 := by ring
              _ = 4 * x * y0 * (p * z1) := heq2.symm
              _ = p * (4 * x * y0 * z1) := by ring
              _ = p * ((4 * x * y0 * z1 - p * y0 * z1 - x * z1) + (p * y0 * z1 + x * z1)) := by
                  rw [hsub]
              _ = p * (4 * x * y0 * z1 - p * y0 * z1 - x * z1) + p * (p * y0 * z1 + x * z1) := by ring
          exact Nat.add_right_cancel h1
        exact hnot_y0_and_z0 ⟨(hp.dvd_mul.mp hp_xy0).resolve_left hpx_not_dvd, hz0⟩
      constructor
      · intro h; apply hnot_y0
        rcases h with ⟨k, hk⟩
        have : p * y0 = p * (p * k) := by linear_combination hk
        exact ⟨k, Nat.eq_of_mul_eq_mul_left hp.pos this⟩
      · intro h; apply hnot_z0
        rcases h with ⟨k, hk⟩
        have : p * z0 = p * (p * k) := by linear_combination hk
        exact ⟨k, Nat.eq_of_mul_eq_mul_left hp.pos this⟩
    · constructor
      · intro h; exact hy_dvd (dvd_trans (⟨p, by ring⟩) h)
      · intro h
        rcases h with ⟨z1, rfl⟩
        have heq_p : 4 * x * y * p * z1 = p * y * p * z1 + p * x * p * z1 + x * y := by
          have hmul : p * (4 * x * y * p * z1) = p * (p * y * p * z1 + p * x * p * z1 + x * y) := by
            calc p * (4 * x * y * p * z1) = 4 * x * y * (p ^ 2 * z1) := by ring
              _ = p * (y * (p ^ 2 * z1) + x * (p ^ 2 * z1) + x * y) := heq
              _ = p * (p * y * p * z1 + p * x * p * z1 + x * y) := by ring
          exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
        have hp_xy : p ∣ x * y := by
          have hle : p * y * z1 + x * p * z1 ≤ 4 * x * y * z1 := by
            have hp_le : p * (p * y * z1 + x * p * z1) ≤ p * (4 * x * y * z1) := by
              calc p * (p * y * z1 + x * p * z1)
                  ≤ p * (p * y * z1 + x * p * z1) + x * y := Nat.le_add_right _ _
                _ = p * y * p * z1 + p * x * p * z1 + x * y := by ring
                _ = 4 * x * y * p * z1 := heq_p.symm
                _ = p * (4 * x * y * z1) := by ring
            exact Nat.le_of_mul_le_mul_left hp_le hp.pos
          refine ⟨4 * x * y * z1 - p * y * z1 - x * p * z1, ?_⟩
          have hsub : (4 * x * y * z1 - p * y * z1 - x * p * z1) + (p * y * z1 + x * p * z1) =
              4 * x * y * z1 := by omega
          have h1 : x * y + p * (p * y * z1 + x * p * z1) =
              p * (4 * x * y * z1 - p * y * z1 - x * p * z1) + p * (p * y * z1 + x * p * z1) := by
            calc x * y + p * (p * y * z1 + x * p * z1)
                = p * y * p * z1 + p * x * p * z1 + x * y := by ring
              _ = 4 * x * y * p * z1 := heq_p.symm
              _ = p * (4 * x * y * z1) := by ring
              _ = p * ((4 * x * y * z1 - p * y * z1 - x * p * z1) + (p * y * z1 + x * p * z1)) := by
                  rw [hsub]
              _ = p * (4 * x * y * z1 - p * y * z1 - x * p * z1) + p * (p * y * z1 + x * p * z1) := by ring
          exact Nat.add_right_cancel h1
        exact hy_dvd ((hp.dvd_mul.mp hp_xy).resolve_left hpx_not_dvd)
  refine ⟨hpx_not_dvd, hp_dvd_z, hnot_p2_x, hnot_p2_yz.1, hnot_p2_yz.2, hpx_lt, h4x_le, ?_, ?_⟩
  · by_cases hy_dvd : p ∣ y
    · exact Or.inr ⟨hx, hxy, hyz, heq, hy_dvd⟩
    · exact Or.inl ⟨hx, hxy, hyz, heq, hy_dvd⟩
  · intro htwo
    rcases htwo with ⟨_, _, _, _, hy_dvd⟩
    have hy_ge_p : p ≤ y := Nat.le_of_dvd hy hy_dvd
    have hz_ge_p : p ≤ z := Nat.le_of_dvd hz hp_dvd_z
    have h1 : p * x * z ≤ x * y * z := by
      calc p * x * z = x * p * z := by ring
        _ ≤ x * y * z := Nat.mul_le_mul_right z (Nat.mul_le_mul_left x hy_ge_p)
    have h2 : p * x * y ≤ x * y * z := by
      calc p * x * y = x * y * p := by ring
        _ ≤ x * y * z := Nat.mul_le_mul_left (x * y) hz_ge_p
    have h3 : 2 * x * y * z ≤ p * y * z := by linarith
    have h4 : 2 * x ≤ p := by
      have hmul : 2 * x * (y * z) ≤ p * (y * z) := by linarith
      exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hy hz)
    have hodd : p ≠ 2 * x := by
      intro h
      have h2dvd : 2 ∣ p := ⟨x, h⟩
      have h2eq : p = 2 := (hp.dvd_iff_eq (by norm_num : 2 ≠ 1)).mp h2dvd
      omega
    omega

/-- Automatic coprimality of `4 * x - p` with `x` and any `d ∣ x ^ 2` when `p` is prime and `p ∤ x`. -/
theorem coprime_four_mul_sub_prime_of_not_dvd {p x d : ℕ} (hp : p.Prime)
    (hpx : ¬ p ∣ x) (h4x : p < 4 * x) (hd : d ∣ x ^ 2) :
    Nat.Coprime (4 * x - p) d := by
  have hcop_x : Nat.Coprime (4 * x - p) x := by
    rw [Nat.coprime_comm]
    refine Nat.coprime_of_dvd ?_
    intro q hq hqx hqe
    have hqp : q ∣ p := by
      have h4 : q ∣ 4 * x := dvd_mul_of_dvd_right hqx 4
      have hsum : 4 * x = (4 * x - p) + p := by omega
      exact (Nat.dvd_add_right hqe).mp (hsum ▸ h4)
    have hq_eq : q = p := (hp.dvd_iff_eq hq.ne_one).mp hqp |>.symm
    subst hq_eq
    exact hpx hqx
  exact hcop_x.pow_right 2 |>.coprime_dvd_right hd

/-- Unified divisor-of-`x^2` characterization of Type I solutions (`p ∤ y`, `p ∣ z`). -/
theorem typeOne_iff_divisor_sq {p x : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hx : 0 < x) (hpx : ¬ p ∣ x) (h4x : p < 4 * x) :
    (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ ¬ p ∣ y ∧ p ∣ z ∧
      4 * x * y * z = p * (y * z + x * z + x * y)) ↔
    (∃ d : ℕ, 0 < d ∧ d ∣ x ^ 2 ∧ (4 * x - p) ∣ (p * x + d)) := by
  have h4x_eq : (4 * x - p) + p = 4 * x := Nat.sub_add_cancel h4x.le
  constructor
  · rintro ⟨y, z, hy, hz, hpy, ⟨z0, rfl⟩, heq⟩
    have hz0 : 0 < z0 := by
      rcases Nat.eq_zero_or_pos z0 with rfl | h
      · rw [Nat.mul_zero] at hz; exact absurd hz (Nat.lt_irrefl 0)
      · exact h
    have heq' : 4 * x * y * z0 = p * y * z0 + p * x * z0 + x * y := by
      have hmul : p * (4 * x * y * z0) = p * (p * y * z0 + p * x * z0 + x * y) := by
        calc p * (4 * x * y * z0) = 4 * x * y * (p * z0) := by ring
          _ = p * (y * (p * z0) + x * (p * z0) + x * y) := heq
          _ = p * (p * y * z0 + p * x * z0 + x * y) := by ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
    have heq_sub : (4 * x - p) * y * z0 = p * x * z0 + x * y := by
      have h1 : (4 * x - p) * y * z0 + p * y * z0 = p * x * z0 + x * y + p * y * z0 := by
        calc (4 * x - p) * y * z0 + p * y * z0 = ((4 * x - p) + p) * y * z0 := by ring
          _ = 4 * x * y * z0 := by rw [h4x_eq]
          _ = p * x * z0 + x * y + p * y * z0 := by linarith [heq']
      exact Nat.add_right_cancel h1
    have hgt : p * x < (4 * x - p) * y := by
      have hxy_pos : 0 < x * y := Nat.mul_pos hx hy
      have hlt : p * x * z0 < (4 * x - p) * y * z0 := by omega
      exact Nat.lt_of_mul_lt_mul_right hlt
    let d := (4 * x - p) * y - p * x
    have hd_pos : 0 < d := by omega
    have hd_eq : d + p * x = (4 * x - p) * y := Nat.sub_add_cancel hgt.le
    have hdz0 : d * z0 = x * y := by
      have h1 : d * z0 + p * x * z0 = x * y + p * x * z0 := by
        calc d * z0 + p * x * z0 = (d + p * x) * z0 := by ring
          _ = (4 * x - p) * y * z0 := by rw [hd_eq]
          _ = x * y + p * x * z0 := by linarith [heq_sub]
      exact Nat.add_right_cancel h1
    have h_e_dvd : (4 * x - p) ∣ (p * x + d) := ⟨y, by omega⟩
    have hd_dvd_px2 : d ∣ p * x ^ 2 := by
      have h1 : d * ((4 * x - p) * z0) = x * (p * x + d) := by
        calc d * ((4 * x - p) * z0) = (4 * x - p) * (d * z0) := by ring
          _ = (4 * x - p) * (x * y) := by rw [hdz0]
          _ = x * ((4 * x - p) * y) := by ring
          _ = x * (d + p * x) := by rw [hd_eq]
          _ = x * (p * x + d) := by ring
      have h2 : x ≤ (4 * x - p) * z0 := by
        have h3 : d * x ≤ d * ((4 * x - p) * z0) := by
          rw [h1]
          calc d * x ≤ d * x + p * x ^ 2 := Nat.le_add_right _ _
            _ = x * (p * x + d) := by ring
        exact Nat.le_of_mul_le_mul_left h3 hd_pos
      refine ⟨(4 * x - p) * z0 - x, ?_⟩
      have hsub : ((4 * x - p) * z0 - x) + x = (4 * x - p) * z0 := Nat.sub_add_cancel h2
      have h3 : d * ((4 * x - p) * z0 - x) + d * x = p * x ^ 2 + d * x := by
        calc d * ((4 * x - p) * z0 - x) + d * x = d * (((4 * x - p) * z0 - x) + x) := by ring
          _ = d * ((4 * x - p) * z0) := by rw [hsub]
          _ = x * (p * x + d) := h1
          _ = p * x ^ 2 + d * x := by ring
      exact (Nat.add_right_cancel h3).symm
    have hdp : Nat.Coprime d p := by
      rw [Nat.coprime_comm]
      refine hp.coprime_iff_not_dvd.mpr ?_
      intro hpd
      have h1 : p ∣ (4 * x - p) * y := by
        rw [← hd_eq]
        exact dvd_add hpd ⟨x, by ring⟩
      rcases hp.dvd_mul.mp h1 with hpe | hpy'
      · have h4 : p ∣ 4 * x := by
          rw [← h4x_eq]
          exact dvd_add hpe (dvd_refl p)
        have h2not : ¬ p ∣ 2 := fun h => by
          have heq2 : p = 2 := ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp h).symm
          omega
        have hcop4 : Nat.Coprime p 4 := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
          exact (hp.coprime_iff_not_dvd.mpr h2not).pow_right 2
        exact hpx (hcop4.dvd_of_dvd_mul_left h4)
      · exact hpy hpy'
    exact ⟨d, hd_pos, hdp.dvd_of_dvd_mul_left hd_dvd_px2, h_e_dvd⟩
  · rintro ⟨d, hd_pos, hd_x2, ⟨y, hy_eq⟩⟩
    have hcop_ed : Nat.Coprime (4 * x - p) d :=
      coprime_four_mul_sub_prime_of_not_dvd hp hpx h4x hd_x2
    have hd_px2 : d ∣ p * x ^ 2 := dvd_mul_of_dvd_right hd_x2 p
    rcases hd_px2 with ⟨m, hm_eq⟩
    have h_e_dvd_dm : (4 * x - p) ∣ d * (x + m) := by
      have h1 : d * (x + m) = x * (p * x + d) := by
        calc d * (x + m) = d * x + d * m := by ring
          _ = d * x + p * x ^ 2 := by rw [← hm_eq]
          _ = x * (p * x + d) := by ring
      rw [h1, hy_eq]
      exact ⟨x * y, by ring⟩
    rcases hcop_ed.dvd_of_dvd_mul_left h_e_dvd_dm with ⟨z0, hz0_eq⟩
    have hy_pos : 0 < y := by
      rcases Nat.eq_zero_or_pos y with rfl | h
      · rw [Nat.mul_zero] at hy_eq; omega
      · exact h
    have hz0_pos : 0 < z0 := by
      rcases Nat.eq_zero_or_pos z0 with rfl | h
      · rw [Nat.mul_zero] at hz0_eq; omega
      · exact h
    have hpy : ¬ p ∣ y := by
      intro hpy
      have h1 : p ∣ d := by
        have hmul : p ∣ (4 * x - p) * y := dvd_mul_of_dvd_right hpy _
        rw [← hy_eq] at hmul
        exact (Nat.dvd_add_right ⟨x, by ring⟩).mp hmul
      have h2 : p ∣ x ^ 2 := dvd_trans h1 hd_x2
      exact hpx (hp.dvd_of_dvd_pow h2)
    refine ⟨y, p * z0, hy_pos, Nat.mul_pos hp.pos hz0_pos, hpy, ⟨z0, rfl⟩, ?_⟩
    have hdz0_xy : d * z0 = x * y := by
      have he_pos : 0 < 4 * x - p := by omega
      have hmul : (4 * x - p) * (d * z0) = (4 * x - p) * (x * y) := by
        calc (4 * x - p) * (d * z0) = d * ((4 * x - p) * z0) := by ring
          _ = d * (x + m) := by rw [hz0_eq]
          _ = d * x + d * m := by ring
          _ = d * x + p * x ^ 2 := by rw [← hm_eq]
          _ = x * (p * x + d) := by ring
          _ = x * ((4 * x - p) * y) := by rw [hy_eq]
          _ = (4 * x - p) * (x * y) := by ring
      exact Nat.eq_of_mul_eq_mul_left he_pos hmul
    calc 4 * x * y * (p * z0)
        = p * z0 * ((4 * x - p) * y + p * y) := by
            calc 4 * x * y * (p * z0) = p * z0 * (4 * x * y) := by ring
              _ = p * z0 * (((4 * x - p) + p) * y) := by rw [h4x_eq]
              _ = p * z0 * ((4 * x - p) * y + p * y) := by ring
      _ = p * z0 * (p * x + d + p * y) := by rw [hy_eq]
      _ = p * (y * (p * z0) + x * (p * z0) + d * z0) := by ring
      _ = p * (y * (p * z0) + x * (p * z0) + x * y) := by rw [hdz0_xy]

/-- Unified divisor-of-`x^2` characterization of Type II solutions (`p ∣ y`, `p ∣ z`). -/
theorem typeTwo_iff_divisor_sq {p x : ℕ} (hp : p.Prime)
    (hx : 0 < x) (hpx : ¬ p ∣ x) (h4x : p < 4 * x) :
    (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ p ∣ y ∧ p ∣ z ∧
      4 * x * y * z = p * (y * z + x * z + x * y)) ↔
    (∃ d : ℕ, 0 < d ∧ d ∣ x ^ 2 ∧ (4 * x - p) ∣ (x + d)) := by
  have h4x_eq : (4 * x - p) + p = 4 * x := Nat.sub_add_cancel h4x.le
  constructor
  · rintro ⟨y, z, hy, hz, ⟨y0, rfl⟩, ⟨z0, rfl⟩, heq⟩
    have hy0 : 0 < y0 := by
      rcases Nat.eq_zero_or_pos y0 with rfl | h
      · rw [Nat.mul_zero] at hy; exact absurd hy (Nat.lt_irrefl 0)
      · exact h
    have hz0 : 0 < z0 := by
      rcases Nat.eq_zero_or_pos z0 with rfl | h
      · rw [Nat.mul_zero] at hz; exact absurd hz (Nat.lt_irrefl 0)
      · exact h
    have heq2 : (4 * x - p) * y0 * z0 = x * y0 + x * z0 := by
      have hmul : p ^ 2 * (4 * x * y0 * z0) = p ^ 2 * (p * y0 * z0 + x * z0 + x * y0) := by
        calc p ^ 2 * (4 * x * y0 * z0) = 4 * x * (p * y0) * (p * z0) := by ring
          _ = p * ((p * y0) * (p * z0) + x * (p * z0) + x * (p * y0)) := heq
          _ = p ^ 2 * (p * y0 * z0 + x * z0 + x * y0) := by ring
      have hdiv := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) hmul
      have h1 : (4 * x - p) * y0 * z0 + p * y0 * z0 = x * y0 + x * z0 + p * y0 * z0 := by
        calc (4 * x - p) * y0 * z0 + p * y0 * z0 = ((4 * x - p) + p) * y0 * z0 := by ring
          _ = 4 * x * y0 * z0 := by rw [h4x_eq]
          _ = x * y0 + x * z0 + p * y0 * z0 := by linarith [hdiv]
      exact Nat.add_right_cancel h1
    have hgt : x < (4 * x - p) * y0 := by
      have hxy0 : 0 < x * y0 := Nat.mul_pos hx hy0
      have hlt : x * z0 < (4 * x - p) * y0 * z0 := by omega
      exact Nat.lt_of_mul_lt_mul_right hlt
    let d := (4 * x - p) * y0 - x
    have hd_pos : 0 < d := by omega
    have hd_eq : d + x = (4 * x - p) * y0 := Nat.sub_add_cancel hgt.le
    have hgt_z : x < (4 * x - p) * z0 := by
      have hxz0 : 0 < x * z0 := Nat.mul_pos hx hz0
      have hlt : x * y0 < (4 * x - p) * z0 * y0 := by
        have : (4 * x - p) * z0 * y0 = (4 * x - p) * y0 * z0 := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right hlt
    let d2 := (4 * x - p) * z0 - x
    have hd2_eq : d2 + x = (4 * x - p) * z0 := Nat.sub_add_cancel hgt_z.le
    have hd_eq_sq : d * d2 = x ^ 2 := by
      have h1 : d * d2 + x * (d + d2 + x) = x ^ 2 + x * (d + d2 + x) := by
        calc d * d2 + x * (d + d2 + x) = (d + x) * (d2 + x) := by ring
          _ = (4 * x - p) * y0 * ((4 * x - p) * z0) := by rw [hd_eq, hd2_eq]
          _ = (4 * x - p) * ((4 * x - p) * y0 * z0) := by ring
          _ = (4 * x - p) * (x * y0 + x * z0) := by rw [heq2]
          _ = x * ((4 * x - p) * y0 + (4 * x - p) * z0) := by ring
          _ = x * ((d + x) + (d2 + x)) := by rw [hd_eq, hd2_eq]
          _ = x ^ 2 + x * (d + d2 + x) := by ring
      exact Nat.add_right_cancel h1
    exact ⟨d, hd_pos, ⟨d2, hd_eq_sq.symm⟩, ⟨y0, by linarith [hd_eq]⟩⟩
  · rintro ⟨d, hd_pos, hd_x2, ⟨y0, hy0_eq⟩⟩
    have hcop_ed : Nat.Coprime (4 * x - p) d :=
      coprime_four_mul_sub_prime_of_not_dvd hp hpx h4x hd_x2
    rcases hd_x2 with ⟨m, hm_eq⟩
    have h_e_dvd_dm : (4 * x - p) ∣ d * (x + m) := by
      have h1 : d * (x + m) = x * (x + d) := by
        calc d * (x + m) = d * x + d * m := by ring
          _ = d * x + x ^ 2 := by rw [← hm_eq]
          _ = x * (x + d) := by ring
      rw [h1, hy0_eq]
      exact ⟨x * y0, by ring⟩
    rcases hcop_ed.dvd_of_dvd_mul_left h_e_dvd_dm with ⟨z0, hz0_eq⟩
    have hy0_pos : 0 < y0 := by
      rcases Nat.eq_zero_or_pos y0 with rfl | h
      · rw [Nat.mul_zero] at hy0_eq; omega
      · exact h
    have hz0_pos : 0 < z0 := by
      rcases Nat.eq_zero_or_pos z0 with rfl | h
      · rw [Nat.mul_zero] at hz0_eq; omega
      · exact h
    refine ⟨p * y0, p * z0, Nat.mul_pos hp.pos hy0_pos, Nat.mul_pos hp.pos hz0_pos,
      ⟨y0, rfl⟩, ⟨z0, rfl⟩, ?_⟩
    have hdz0 : d * z0 = x * y0 := by
      have he_pos : 0 < 4 * x - p := by omega
      have hmul : (4 * x - p) * (d * z0) = (4 * x - p) * (x * y0) := by
        calc (4 * x - p) * (d * z0) = d * ((4 * x - p) * z0) := by ring
          _ = d * (x + m) := by rw [hz0_eq]
          _ = d * x + d * m := by ring
          _ = d * x + x ^ 2 := by rw [← hm_eq]
          _ = x * (x + d) := by ring
          _ = x * ((4 * x - p) * y0) := by rw [hy0_eq]
          _ = (4 * x - p) * (x * y0) := by ring
      exact Nat.eq_of_mul_eq_mul_left he_pos hmul
    calc 4 * x * (p * y0) * (p * z0)
        = p ^ 2 * z0 * ((4 * x - p) * y0 + p * y0) := by
            calc 4 * x * (p * y0) * (p * z0) = p ^ 2 * z0 * (4 * x * y0) := by ring
              _ = p ^ 2 * z0 * (((4 * x - p) + p) * y0) := by rw [h4x_eq]
              _ = p ^ 2 * z0 * ((4 * x - p) * y0 + p * y0) := by ring
      _ = p ^ 2 * z0 * (x + d + p * y0) := by rw [hy0_eq]
      _ = p * (p * y0 * (p * z0) + x * (p * z0) + p * (d * z0)) := by ring
      _ = p * (p * y0 * (p * z0) + x * (p * z0) + x * (p * y0)) := by rw [hdz0]; ring

end TruthMines.ErdosStrausConjecture
