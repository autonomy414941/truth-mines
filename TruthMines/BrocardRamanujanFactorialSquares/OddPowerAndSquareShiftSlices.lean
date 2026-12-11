import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd-Power `2`-Adic Cyclotomic Concentration, Exponent Ceilings, and Dabrowski Square-Shift Slices

Establishes unconditional `2`-adic valuation, exponent-bounding, and cofactor-slice theorems for
shifted factorial-power Diophantine equations `n! ± u^p = m^p` (unifying the Erdős–Obláth equation
`u = 1` with general odd shifts `u ≥ 1`, and contrasting against Barfield's even-exponent witness
`10! + 36^4 = 48^4` in Erdős Problem #399) and for Dabrowski's open square-shift branch
`n! + u^2 = m^2`:

1. **Exact Binary-Digit Legendre Valuation of `n!`**:
   `2 ^ e ∣ n! ↔ e ≤ n - binaryDigitSum n`, together with the odd-core factorization
   `n! = 2 ^ (n - binaryDigitSum n) * (n! / 2 ^ (n - binaryDigitSum n))`.
2. **Odd-Power Homogeneous Cyclotomic Parity, `2`-Adic Concentration, and Shift-Free Bounds**:
   For every odd exponent `p ≥ 3` and every odd shift `u ≥ 1`, `n! + u^p = m^p` (`n ≥ 2`) forces
   `2 ^ e ∣ n! ↔ 2 ^ e ∣ (m - u)` and the shift-independent exponential bound
   `2 ^ (p * (n - binaryDigitSum n)) < n!`, yielding an explicit logarithmic ceiling on `p` for
   every `n ≥ 2` and excluding all odd `(u, p)` simultaneously at `n ∈ {2,3,4,5,6,8,9,10,12,16}`
   (including `n = 10`, where `10! + 36^4 = 48^4` holds for even `(p, u) = (4, 36)`). Analogous
   `2`-adic concentration `2 ^ e ∣ (m + u)` and convexity bound `2 ^ (p * (V - 1) + 1) ≤ n!` hold
   for `n! = m^p + u^p`.
3. **Dabrowski Non-Square Slope Optimality and Square-Shift Cofactor / Odd-Core Reductions**:
   Proves `c = 2` is the minimum integer slope in `n < c * A` across non-square `A`, proves
   unconditional finiteness of `n! + u^2 = m^2` on bounded lower-cofactor (`m - u ≤ B`) and
   bounded linear-multiplier (`m ≤ K * u`) slices, establishes the exact odd-core divisor-split
   equivalence for `n! + (2^r * u_0)^2 = m^2` when `2 * r + 3 ≤ n - binaryDigitSum n`, and rules
   out infinitely many high-`2`-adic square shifts whenever `(n - binaryDigitSum n) % 2 = 1`
   (including every power-of-two factorial `(2^k)!`, `k ≥ 1`).
-/

set_option autoImplicit false

namespace TruthMines.BrocardRamanujanFactorialSquares

/-! ## Section 1: Exact Binary-Digit Legendre `2`-Adic Valuation of `n!` -/

private def binaryDigitSumAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
      if n == 0 then 0 else n % 2 + binaryDigitSumAux fuel (n / 2)

private theorem binaryDigitSumAux_congr :
    ∀ {fuel_a fuel_b n : ℕ}, n ≤ fuel_a → n ≤ fuel_b →
      binaryDigitSumAux fuel_a n = binaryDigitSumAux fuel_b n
  | 0, 0, _, _, _ => rfl
  | 0, fuel_b + 1, n, ha, _ => by
      have hn0 : n = 0 := by omega
      subst hn0
      rfl
  | fuel_a + 1, 0, n, _, hb => by
      have hn0 : n = 0 := by omega
      subst hn0
      rfl
  | fuel_a + 1, fuel_b + 1, n, ha, hb => by
      unfold binaryDigitSumAux
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rfl
      · have hne : (n == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        rw [hne]
        dsimp
        have hda : n / 2 ≤ fuel_a := by omega
        have hdb : n / 2 ≤ fuel_b := by omega
        rw [binaryDigitSumAux_congr hda hdb]

/-- Sum of binary digits (popcount) `s_2(n)` of a natural number `n`. -/
def binaryDigitSum (n : ℕ) : ℕ := binaryDigitSumAux n n

@[simp]
theorem binaryDigitSum_zero : binaryDigitSum 0 = 0 := rfl

theorem binaryDigitSum_pos_eq {m : ℕ} (hm : 0 < m) :
    binaryDigitSum m = m % 2 + binaryDigitSum (m / 2) := by
  rcases m with _ | k
  · omega
  · dsimp [binaryDigitSum]
    have hstep :
        binaryDigitSumAux (k + 1) (k + 1) =
          (k + 1) % 2 + binaryDigitSumAux k ((k + 1) / 2) := rfl
    rw [hstep]
    have hle : (k + 1) / 2 ≤ k := by omega
    rw [binaryDigitSumAux_congr hle le_rfl]

theorem binaryDigitSum_two_mul (k : ℕ) :
    binaryDigitSum (2 * k) = binaryDigitSum k := by
  rcases k with _ | k'
  · rfl
  · rw [binaryDigitSum_pos_eq (by omega)]
    have hmod : (2 * (k' + 1)) % 2 = 0 := by omega
    have hdiv : (2 * (k' + 1)) / 2 = k' + 1 := by omega
    rw [hmod, hdiv, zero_add]

theorem binaryDigitSum_two_mul_add_one (k : ℕ) :
    binaryDigitSum (2 * k + 1) = 1 + binaryDigitSum k := by
  rw [binaryDigitSum_pos_eq (by omega)]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hmod, hdiv]

theorem binaryDigitSum_le (n : ℕ) : binaryDigitSum n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [binaryDigitSum_pos_eq hn]
        have hih := ih (n / 2) (Nat.div_lt_self hn (by decide))
        omega

theorem binaryDigitSum_two_pow (k : ℕ) : binaryDigitSum (2 ^ k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ', binaryDigitSum_two_mul, ih]

private theorem succ_two_adic_step (n : ℕ) :
    binaryDigitSum (n + 1) ≤ binaryDigitSum n + 1 ∧
      ∃ w : ℕ, w % 2 = 1 ∧
        n + 1 = 2 ^ (binaryDigitSum n + 1 - binaryDigitSum (n + 1)) * w := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rw [binaryDigitSum_two_mul_add_one, binaryDigitSum_two_mul]
        refine ⟨by omega, ⟨2 * k + 1, by omega, ?_⟩⟩
        have hsub : binaryDigitSum k + 1 - (1 + binaryDigitSum k) = 0 := by omega
        rw [hsub, pow_zero, one_mul]
      · have hk_lt : k < 2 * k + 1 := by omega
        rcases ih k hk_lt with ⟨hle_k, ⟨w, hw_odd, hkw⟩⟩
        have heq_even : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [heq_even, binaryDigitSum_two_mul_add_one, binaryDigitSum_two_mul]
        refine ⟨by omega, ⟨w, hw_odd, ?_⟩⟩
        have hexp :
            1 + binaryDigitSum k + 1 - binaryDigitSum (k + 1) =
              (binaryDigitSum k + 1 - binaryDigitSum (k + 1)) + 1 := by omega
        rw [hexp, pow_succ']
        linarith [hkw]

/-- **Exact `2`-Adic Odd-Core Factorization of `n!`**:
For every `n : ℕ`, `n! = 2 ^ (n - binaryDigitSum n) * O` for an odd positive integer `O`. -/
theorem exists_odd_cofactor_factorial_two_pow (n : ℕ) :
    ∃ O : ℕ, O % 2 = 1 ∧ n.factorial = 2 ^ (n - binaryDigitSum n) * O := by
  induction n with
  | zero => exact ⟨1, by decide, by simp⟩
  | succ n ih =>
      rcases ih with ⟨O, hO_odd, hfact⟩
      rcases succ_two_adic_step n with ⟨hle_step, ⟨w, hw_odd, hstep⟩⟩
      have hle_n : binaryDigitSum n ≤ n := binaryDigitSum_le n
      refine ⟨w * O, ?_, ?_⟩
      · rw [Nat.mul_mod, hw_odd, hO_odd]
      · have hexp :
            (binaryDigitSum n + 1 - binaryDigitSum (n + 1)) + (n - binaryDigitSum n) =
              n + 1 - binaryDigitSum (n + 1) := by omega
        calc
          (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
          _ = (2 ^ (binaryDigitSum n + 1 - binaryDigitSum (n + 1)) * w) *
                (2 ^ (n - binaryDigitSum n) * O) := by
                conv_lhs => rw [hstep, hfact]
          _ = (2 ^ (binaryDigitSum n + 1 - binaryDigitSum (n + 1)) *
                2 ^ (n - binaryDigitSum n)) * (w * O) := by ring
          _ = 2 ^ ((binaryDigitSum n + 1 - binaryDigitSum (n + 1)) +
                (n - binaryDigitSum n)) * (w * O) := by rw [← pow_add]
          _ = 2 ^ (n + 1 - binaryDigitSum (n + 1)) * (w * O) := by rw [hexp]

private theorem two_pow_dvd_mul_odd_iff {a b O : ℕ} (hO : O % 2 = 1) :
    2 ^ a ∣ 2 ^ b * O ↔ a ≤ b := by
  constructor
  · intro hdvd
    by_contra hgt
    have hba : b + 1 ≤ a := by omega
    rcases Nat.exists_eq_add_of_le hba with ⟨c, rfl⟩
    have hdvd_mul : 2 ^ b * (2 * 2 ^ c) ∣ 2 ^ b * O := by
      have hpow : 2 ^ (b + 1 + c) = 2 ^ b * (2 * 2 ^ c) := by
        rw [pow_add, pow_add, pow_one]
        ring
      rwa [← hpow]
    have hpos : 0 < 2 ^ b := Nat.pos_of_ne_zero (by positivity)
    have hdvd_O : 2 * 2 ^ c ∣ O := Nat.dvd_of_mul_dvd_mul_left hpos hdvd_mul
    rcases dvd_trans (dvd_mul_right 2 (2 ^ c)) hdvd_O with ⟨t, ht⟩
    omega
  · intro hle
    rcases Nat.exists_eq_add_of_le hle with ⟨c, rfl⟩
    refine ⟨2 ^ c * O, ?_⟩
    rw [pow_add]
    ring

/-- **Legendre's Exact Binary-Digit `2`-Adic Valuation Theorem for `n!`**:
For all `n e : ℕ`, `2 ^ e ∣ n! ↔ e ≤ n - binaryDigitSum n`. -/
theorem two_pow_dvd_factorial_iff_le_sub_binaryDigitSum (n e : ℕ) :
    2 ^ e ∣ n.factorial ↔ e ≤ n - binaryDigitSum n := by
  rcases exists_odd_cofactor_factorial_two_pow n with ⟨O, hO_odd, hfact⟩
  rw [hfact]
  exact two_pow_dvd_mul_odd_iff hO_odd

/-! ## Section 2: Odd-Power Cyclotomic Parity, `2`-Adic Concentration, and Shift-Independent Ceilings -/

private def homogGeomSumInt (a b : ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => a ^ k + b * homogGeomSumInt a b k

private theorem sub_mul_homogGeomSumInt (a b : ℤ) :
    ∀ k : ℕ, (a - b) * homogGeomSumInt a b k = a ^ k - b ^ k
  | 0 => by simp [homogGeomSumInt]
  | k + 1 => by
      dsimp [homogGeomSumInt]
      rw [pow_succ', pow_succ']
      linear_combination b * sub_mul_homogGeomSumInt a b k

private theorem odd_int_pow_emod_two {a : ℤ} (ha : a % 2 = 1) :
    ∀ k : ℕ, (a ^ k) % 2 = 1
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, Int.mul_emod, odd_int_pow_emod_two ha k, ha]
      decide

private theorem homogGeomSumInt_emod_two {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    ∀ k : ℕ, homogGeomSumInt a b k % 2 = (k : ℤ) % 2
  | 0 => by simp [homogGeomSumInt]
  | k + 1 => by
      dsimp [homogGeomSumInt]
      rw [Int.add_emod, odd_int_pow_emod_two ha k, Int.mul_emod, hb,
        homogGeomSumInt_emod_two ha hb k]
      omega

private theorem neg_nat_odd_pow_int (u : ℕ) {p : ℕ} (hp : p % 2 = 1) :
    (-(u : ℤ)) ^ p = -((u : ℤ) ^ p) := by
  have hp_eq : p = 2 * (p / 2) + 1 := by omega
  conv_lhs => rw [hp_eq]
  conv_rhs => rw [hp_eq]
  rw [pow_add, pow_one, pow_mul, pow_add, pow_one, pow_mul]
  have hsq : (-(u : ℤ)) ^ 2 = (u : ℤ) ^ 2 := by ring
  rw [hsq]
  ring

private theorem factorial_le_self_pow : ∀ n : ℕ, n.factorial ≤ n ^ n
  | 0 => by simp
  | n + 1 => by
      rw [Nat.factorial_succ, pow_succ']
      have h1 : n.factorial ≤ (n + 1) ^ n :=
        le_trans (factorial_le_self_pow n) (Nat.pow_le_pow_left (Nat.le_succ n) n)
      exact Nat.mul_le_mul_left (n + 1) h1

private theorem add_pow_gt_pow_add_pow {u b : ℕ} (hu : 1 ≤ u) (hb : 1 ≤ b) :
    ∀ {p : ℕ}, 2 ≤ p → u ^ p + b ^ p < (u + b) ^ p := by
  intro p hp
  rcases Nat.exists_eq_add_of_le hp with ⟨d, rfl⟩
  induction d with
  | zero =>
      simp only [Nat.add_zero]
      nlinarith
  | succ d ih =>
      have hexp : 2 + (d + 1) = (2 + d) + 1 := by omega
      rw [hexp, pow_succ', pow_succ', pow_succ']
      have hup : 1 ≤ u ^ (2 + d) := Nat.one_le_pow _ _ hu
      have hbp : 1 ≤ b ^ (2 + d) := Nat.one_le_pow _ _ hb
      have hih := ih (by omega)
      nlinarith

private theorem pow_add_le_two_pow_mul_add_pow (m u : ℕ) :
    ∀ {p : ℕ}, 1 ≤ p → (m + u) ^ p ≤ 2 ^ (p - 1) * (m ^ p + u ^ p) := by
  intro p hp
  rcases Nat.exists_eq_add_of_le hp with ⟨d, rfl⟩
  induction d with
  | zero => simp
  | succ d ih =>
      have hexp : 1 + (d + 1) = (1 + d) + 1 := by omega
      have hsub1 : (1 + d) + 1 - 1 = d + 1 := by omega
      have hsub0 : 1 + d - 1 = d := by omega
      have hih' : (m + u) ^ (1 + d) ≤ 2 ^ d * (m ^ (1 + d) + u ^ (1 + d)) := by
        simpa [hsub0] using ih (by omega)
      have hstep :
          (m + u) * (m ^ (1 + d) + u ^ (1 + d)) ≤
            2 * (m ^ ((1 + d) + 1) + u ^ ((1 + d) + 1)) := by
        rcases le_total m u with hmu | hum
        · have hpow : m ^ (1 + d) ≤ u ^ (1 + d) := Nat.pow_le_pow_left hmu (1 + d)
          rw [pow_succ', pow_succ']
          nlinarith
        · have hpow : u ^ (1 + d) ≤ m ^ (1 + d) := Nat.pow_le_pow_left hum (1 + d)
          rw [pow_succ', pow_succ']
          nlinarith
      rw [hexp, hsub1]
      calc
        (m + u) ^ ((1 + d) + 1)
            = (m + u) * (m + u) ^ (1 + d) := by rw [pow_succ']
        _ ≤ (m + u) * (2 ^ d * (m ^ (1 + d) + u ^ (1 + d))) :=
            Nat.mul_le_mul_left (m + u) hih'
        _ = 2 ^ d * ((m + u) * (m ^ (1 + d) + u ^ (1 + d))) := by ring
        _ ≤ 2 ^ d * (2 * (m ^ ((1 + d) + 1) + u ^ ((1 + d) + 1))) :=
            Nat.mul_le_mul_left (2 ^ d) hstep
        _ = 2 ^ (d + 1) * (m ^ ((1 + d) + 1) + u ^ ((1 + d) + 1)) := by
            rw [pow_succ']
            ring

private theorem nat_pow_mod_two_of_odd {x : ℕ} (hx : x % 2 = 1) :
    ∀ k : ℕ, (x ^ k) % 2 = 1
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, Nat.mul_mod, nat_pow_mod_two_of_odd hx k, hx]

private theorem two_pow_dvd_of_int_mul_odd {A B : ℕ} {C : ℤ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (heq : (A : ℤ) = (B : ℤ) * C) (hC_odd : C % 2 = 1) :
    ∀ e : ℕ, 2 ^ e ∣ A ↔ 2 ^ e ∣ B := by
  have hC_pos : 0 < C := by
    have hA_pos : (0 : ℤ) < (A : ℤ) := by exact_mod_cast hA
    have hB_pos : (0 : ℤ) < (B : ℤ) := by exact_mod_cast hB
    by_contra hnot
    have hle : C ≤ 0 := not_lt.mp hnot
    have : (B : ℤ) * C ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hB_pos) hle
    linarith
  set c : ℕ := C.toNat
  have hc_cast : (c : ℤ) = C := Int.toNat_of_nonneg (le_of_lt hC_pos)
  have hABc : A = B * c := by
    have h1 : (A : ℤ) = ((B * c : ℕ) : ℤ) := by
      push_cast
      rw [hc_cast]
      exact heq
    exact_mod_cast h1
  have hc_odd : c % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one c with hc0 | hc1
    · exfalso
      rcases Nat.dvd_of_mod_eq_zero hc0 with ⟨t, ht⟩
      have hC_even : C = 2 * (t : ℤ) := by
        rw [← hc_cast, ht]
        push_cast
        ring
      omega
    · exact hc1
  intro e
  have hcop : Nat.Coprime (2 ^ e) c := by
    have hc2 : Nat.Coprime 2 c := by
      refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_
      rintro ⟨t, ht⟩
      omega
    exact hc2.pow_left e
  rw [hABc]
  constructor
  · exact fun hd => hcop.dvd_of_dvd_mul_right hd
  · exact fun hd => dvd_mul_of_dvd_left hd c

/-- **Odd-Power `2`-Adic Concentration and Shift-Independent Exponential Ceiling (`n! + u^p = m^p`)**:
For every `n ≥ 2`, odd exponent `p ≥ 3`, and odd shift `u ≥ 1`, any natural-number solution `m` to
`n! + u^p = m^p` satisfies:
1. `m` is odd and `∀ e, 2 ^ e ∣ n! ↔ 2 ^ e ∣ (m - u)` (100% of `v_2(n!)` concentrates in `m - u`),
2. `u + 2 ^ (n - binaryDigitSum n) ≤ m`,
3. the **shift-independent** (`u`-free) bound `2 ^ (p * (n - binaryDigitSum n)) < n!`, and
4. the explicit logarithmic exponent ceiling `p * (n - binaryDigitSum n) < k * n` whenever `n ≤ 2^k`. -/
theorem odd_power_sub_two_adic_concentration_and_shift_free_bound
    {n p u m : ℕ} (hn : 2 ≤ n) (hp : 3 ≤ p) (hp_odd : p % 2 = 1)
    (hu : 1 ≤ u) (hu_odd : u % 2 = 1) (heq : n.factorial + u ^ p = m ^ p) :
    m % 2 = 1 ∧
      (∀ e : ℕ, 2 ^ e ∣ n.factorial ↔ 2 ^ e ∣ m - u) ∧
      u + 2 ^ (n - binaryDigitSum n) ≤ m ∧
      2 ^ (p * (n - binaryDigitSum n)) < n.factorial ∧
      (∀ k : ℕ, n ≤ 2 ^ k → p * (n - binaryDigitSum n) < k * n) := by
  have hfact_pos : 1 ≤ n.factorial := Nat.factorial_pos n
  have hfact_even : n.factorial % 2 = 0 := by
    rcases Nat.dvd_factorial (by decide : 0 < 2) hn with ⟨t, ht⟩
    omega
  have hup_odd : (u ^ p) % 2 = 1 := nat_pow_mod_two_of_odd hu_odd p
  have hmp_odd : (m ^ p) % 2 = 1 := by
    rw [← heq, Nat.add_mod, hfact_even, hup_odd]
  have hm_odd : m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · exfalso
      rcases Nat.dvd_of_mod_eq_zero hm0 with ⟨t, rfl⟩
      have hp_pos : 1 ≤ p := by omega
      rcases Nat.exists_eq_add_of_le hp_pos with ⟨d, rfl⟩
      have : ((2 * t) ^ (1 + d)) % 2 = 0 := by
        have hmul2 : (2 * t) ^ (1 + d) = 2 * (t * (2 * t) ^ d) := by
          rw [Nat.add_comm 1 d, pow_succ']
          ring
        rw [hmul2]
        omega
      omega
    · exact hm1
  have hu_lt_m : u < m := by
    by_contra hnot
    have hge : m ≤ u := not_lt.mp hnot
    have hpow_le : m ^ p ≤ u ^ p := Nat.pow_le_pow_left hge p
    omega
  have hsub_pos : 1 ≤ m - u := by omega
  set C : ℤ := homogGeomSumInt (m : ℤ) (u : ℤ) p
  have hfact_int : (n.factorial : ℤ) = ((m - u : ℕ) : ℤ) * C := by
    have hcast_sub : ((m - u : ℕ) : ℤ) = (m : ℤ) - (u : ℤ) := Int.ofNat_sub (le_of_lt hu_lt_m)
    rw [hcast_sub]
    dsimp [C]
    rw [sub_mul_homogGeomSumInt]
    have heq_int : (n.factorial : ℤ) + (u : ℤ) ^ p = (m : ℤ) ^ p := by exact_mod_cast heq
    linarith
  have hC_odd : C % 2 = 1 := by
    dsimp [C]
    have hm_int : (m : ℤ) % 2 = 1 := by exact_mod_cast hm_odd
    have hu_int : (u : ℤ) % 2 = 1 := by exact_mod_cast hu_odd
    rw [homogGeomSumInt_emod_two hm_int hu_int p]
    exact_mod_cast hp_odd
  have hdvd_iff : ∀ e : ℕ, 2 ^ e ∣ n.factorial ↔ 2 ^ e ∣ m - u :=
    two_pow_dvd_of_int_mul_odd hfact_pos hsub_pos hfact_int hC_odd
  set V := n - binaryDigitSum n
  have h2V_dvd : 2 ^ V ∣ m - u :=
    (hdvd_iff V).mp ((two_pow_dvd_factorial_iff_le_sub_binaryDigitSum n V).mpr le_rfl)
  have h2V_le : 2 ^ V ≤ m - u := Nat.le_of_dvd hsub_pos h2V_dvd
  have hm_lower : u + 2 ^ V ≤ m := by omega
  have h2V_pos : 1 ≤ 2 ^ V := Nat.one_le_pow V 2 (by decide)
  have hstrict : u ^ p + (2 ^ V) ^ p < (u + 2 ^ V) ^ p :=
    add_pow_gt_pow_add_pow hu h2V_pos (by omega)
  have hpow_le : (u + 2 ^ V) ^ p ≤ m ^ p := Nat.pow_le_pow_left hm_lower p
  have hshift_free : 2 ^ (p * V) < n.factorial := by
    have hmul_pow : (2 ^ V) ^ p = 2 ^ (p * V) := by
      rw [← pow_mul, Nat.mul_comm]
    rw [← hmul_pow]
    omega
  refine ⟨hm_odd, hdvd_iff, hm_lower, hshift_free, ?_⟩
  intro k hnk
  have hfact_le : n.factorial ≤ 2 ^ (k * n) := by
    calc
      n.factorial ≤ n ^ n := factorial_le_self_pow n
      _ ≤ (2 ^ k) ^ n := Nat.pow_le_pow_left hnk n
      _ = 2 ^ (k * n) := (pow_mul 2 k n).symm
  have hlt_pow : 2 ^ (p * V) < 2 ^ (k * n) := lt_of_lt_of_le hshift_free hfact_le
  by_contra hnot_lt
  have hge : k * n ≤ p * V := not_lt.mp hnot_lt
  have : 2 ^ (k * n) ≤ 2 ^ (p * V) := Nat.pow_le_pow_right (by decide) hge
  omega

/-- **Companion Odd-Power `2`-Adic Concentration and Convexity Bound (`n! = m^p + u^p`)**:
For every `n ≥ 2`, odd exponent `p ≥ 3`, odd `u ≥ 1`, and `m ≥ 1` with `n! = m^p + u^p`:
1. `m` is odd and `∀ e, 2 ^ e ∣ n! ↔ 2 ^ e ∣ (m + u)`,
2. `2 ^ (n - binaryDigitSum n) ≤ m + u`, and
3. `2 ^ (p * (n - binaryDigitSum n - 1) + 1) ≤ n!`. -/
theorem odd_power_add_two_adic_concentration_and_convexity_bound
    {n p u m : ℕ} (hn : 2 ≤ n) (hp : 3 ≤ p) (hp_odd : p % 2 = 1)
    (hu : 1 ≤ u) (hu_odd : u % 2 = 1) (hm : 1 ≤ m) (heq : n.factorial = m ^ p + u ^ p) :
    m % 2 = 1 ∧
      (∀ e : ℕ, 2 ^ e ∣ n.factorial ↔ 2 ^ e ∣ m + u) ∧
      2 ^ (n - binaryDigitSum n) ≤ m + u ∧
      2 ^ (p * (n - binaryDigitSum n - 1) + 1) ≤ n.factorial := by
  have hfact_pos : 1 ≤ n.factorial := Nat.factorial_pos n
  have hfact_even : n.factorial % 2 = 0 := by
    rcases Nat.dvd_factorial (by decide : 0 < 2) hn with ⟨t, ht⟩
    omega
  have hup_odd : (u ^ p) % 2 = 1 := nat_pow_mod_two_of_odd hu_odd p
  have hm_odd : m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · exfalso
      rcases Nat.dvd_of_mod_eq_zero hm0 with ⟨t, rfl⟩
      have hp_pos : 1 ≤ p := by omega
      rcases Nat.exists_eq_add_of_le hp_pos with ⟨d, rfl⟩
      have hmp_even : ((2 * t) ^ (1 + d)) % 2 = 0 := by
        have hmul2 : (2 * t) ^ (1 + d) = 2 * (t * (2 * t) ^ d) := by
          rw [Nat.add_comm 1 d, pow_succ']
          ring
        rw [hmul2]
        omega
      have : n.factorial % 2 = 1 := by
        rw [heq, Nat.add_mod, hmp_even, hup_odd]
      omega
    · exact hm1
  set C : ℤ := homogGeomSumInt (m : ℤ) (-(u : ℤ)) p
  have hfact_int : (n.factorial : ℤ) = ((m + u : ℕ) : ℤ) * C := by
    have hlin : ((m + u : ℕ) : ℤ) = (m : ℤ) - (-(u : ℤ)) := by push_cast; ring
    rw [hlin]
    dsimp [C]
    rw [sub_mul_homogGeomSumInt, neg_nat_odd_pow_int u hp_odd]
    have heq_int : (n.factorial : ℤ) = (m : ℤ) ^ p + (u : ℤ) ^ p := by exact_mod_cast heq
    linarith
  have hC_odd : C % 2 = 1 := by
    dsimp [C]
    have hm_int : (m : ℤ) % 2 = 1 := by exact_mod_cast hm_odd
    have hnegu_int : (-(u : ℤ)) % 2 = 1 := by
      have hu_int : (u : ℤ) % 2 = 1 := by exact_mod_cast hu_odd
      omega
    rw [homogGeomSumInt_emod_two hm_int hnegu_int p]
    exact_mod_cast hp_odd
  have hdvd_iff : ∀ e : ℕ, 2 ^ e ∣ n.factorial ↔ 2 ^ e ∣ m + u :=
    two_pow_dvd_of_int_mul_odd hfact_pos (by omega : 1 ≤ m + u) hfact_int hC_odd
  set V := n - binaryDigitSum n
  have hV_pos : 1 ≤ V := by
    have h2_dvd : 2 ^ 1 ∣ n.factorial := by
      simpa using Nat.dvd_factorial (by decide : 0 < 2) hn
    exact (two_pow_dvd_factorial_iff_le_sub_binaryDigitSum n 1).mp h2_dvd
  have h2V_dvd : 2 ^ V ∣ m + u :=
    (hdvd_iff V).mp ((two_pow_dvd_factorial_iff_le_sub_binaryDigitSum n V).mpr le_rfl)
  have hsum_lower : 2 ^ V ≤ m + u := Nat.le_of_dvd (by omega) h2V_dvd
  have hconv : (m + u) ^ p ≤ 2 ^ (p - 1) * (m ^ p + u ^ p) :=
    pow_add_le_two_pow_mul_add_pow m u (by omega)
  have hpow_lower : 2 ^ (p * V) ≤ 2 ^ (p - 1) * n.factorial := by
    calc
      2 ^ (p * V) = (2 ^ V) ^ p := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ (m + u) ^ p := Nat.pow_le_pow_left hsum_lower p
      _ ≤ 2 ^ (p - 1) * (m ^ p + u ^ p) := hconv
      _ = 2 ^ (p - 1) * n.factorial := by rw [heq]
  have hexp_split : p * V = (p - 1) + (p * (V - 1) + 1) := by
    have hp1 : 1 ≤ p := by omega
    rcases Nat.exists_eq_add_of_le hp1 with ⟨dp, rfl⟩
    rcases Nat.exists_eq_add_of_le hV_pos with ⟨dV, hdV⟩
    rw [hdV]
    simp only [Nat.add_sub_cancel_left]
    ring
  have hmul_le : 2 ^ (p - 1) * 2 ^ (p * (V - 1) + 1) ≤ 2 ^ (p - 1) * n.factorial := by
    rwa [hexp_split, pow_add] at hpow_lower
  have hcancel : 2 ^ (p * (V - 1) + 1) ≤ n.factorial :=
    Nat.le_of_mul_le_mul_left hmul_le (Nat.pos_of_ne_zero (by positivity))
  exact ⟨hm_odd, hdvd_iff, hsum_lower, hcancel⟩

/-- **Barfield's `10!` Even-Quartic Witness vs. Complete Odd-Power Shift Impossibility**:
At `n = 10`, Barfield's Erdős Problem #399 counterexample `10! + 36^4 = 48^4` solves
`10! + u^k = m^k` for even `(k, u) = (4, 36)`, whereas **neither** `10! + u^p = m^p` **nor**
`10! = m^p + u^p` admits **any** solution across all odd shifts `u ≥ 1` and all odd exponents
`p ≥ 3` simultaneously. -/
theorem barfield_ten_factorial_quartic_vs_odd_power_impossibility :
    (10 : ℕ).factorial + 36 ^ 4 = 48 ^ 4 ∧
      (∀ p u m : ℕ, 3 ≤ p → p % 2 = 1 → 1 ≤ u → u % 2 = 1 →
        ¬ ((10 : ℕ).factorial + u ^ p = m ^ p)) ∧
      (∀ p u m : ℕ, 3 ≤ p → p % 2 = 1 → 1 ≤ u → u % 2 = 1 → 1 ≤ m →
        ¬ ((10 : ℕ).factorial = m ^ p + u ^ p)) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro p u m hp hp_odd hu hu_odd heq
    have hlt :=
      (odd_power_sub_two_adic_concentration_and_shift_free_bound
        (by decide : 2 ≤ 10) hp hp_odd hu hu_odd heq).2.2.2.1
    have hV : 10 - binaryDigitSum 10 = 8 := by decide
    rw [hV] at hlt
    have hmono : 2 ^ (3 * 8) ≤ 2 ^ (p * 8) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hbig : (10 : ℕ).factorial ≤ 2 ^ (3 * 8) := by decide
    omega
  · intro p u m hp hp_odd hu hu_odd hm heq
    have hle :=
      (odd_power_add_two_adic_concentration_and_convexity_bound
        (by decide : 2 ≤ 10) hp hp_odd hu hu_odd hm heq).2.2.2
    have hV : 10 - binaryDigitSum 10 - 1 = 7 := by decide
    rw [hV] at hle
    have hmono : 2 ^ (3 * 7 + 1) ≤ 2 ^ (p * 7 + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hbig : (10 : ℕ).factorial < 2 ^ (3 * 7 + 1) := by decide
    omega

/-! ## Section 3: Dabrowski Slope Optimality, Square-Shift Slices, and `2`-Adic Odd-Core Splits -/

/-- **Optimality of Integer Slope `2` in the Universal Non-Square Dabrowski Bound `n < 2 A`**:
Neither `A = 2` (`2! + 2 = 2^2`) nor `A = 3` (`3! + 3 = 3^2`) is a square, yet both admit
solutions with `n = A`. Hence `c = 2` is the minimum integer multiplier for which `n < c * A` holds
across all non-square shifts `A`. -/
theorem dabrowski_linear_slope_two_optimal :
    (¬ IsSquare (2 : ℕ) ∧ (2 : ℕ).factorial + 2 = 2 ^ 2) ∧
      (¬ IsSquare (3 : ℕ) ∧ (3 : ℕ).factorial + 3 = 3 ^ 2) ∧
      ¬ (∀ A n m : ℕ, ¬ IsSquare A → n.factorial + A = m ^ 2 → n < A) := by
  have hnsq2 : ¬ IsSquare (2 : ℕ) := by
    rintro ⟨s, hs⟩
    have hs_le : s ≤ 1 := by nlinarith
    interval_cases s <;> omega
  have hnsq3 : ¬ IsSquare (3 : ℕ) := by
    rintro ⟨s, hs⟩
    have hs_le : s ≤ 1 := by nlinarith
    interval_cases s <;> omega
  refine ⟨⟨hnsq2, by decide⟩, ⟨hnsq3, by decide⟩, ?_⟩
  intro hall
  have hlt := hall 2 2 2 hnsq2 (by decide)
  omega

private theorem self_le_factorial_nat : ∀ n : ℕ, n ≤ n.factorial
  | 0 => by simp
  | n + 1 => by
      rw [Nat.factorial_succ]
      have hpos : 1 ≤ n.factorial := Nat.factorial_pos n
      nlinarith

/-- **Explicit Cutoff and Finiteness on Every Bounded Lower-Cofactor Slice (`m - u ≤ B`)**:
For every `u B : ℕ`, every solution `(n, m)` to `n! + u^2 = m^2` with `m - u ≤ B` satisfies
`n ≤ B * (B + 2 * u)`, so `{n : ℕ | ∃ m, m - u ≤ B ∧ n! + u^2 = m^2}` is unconditionally finite. -/
theorem dabrowski_square_shift_bounded_cofactor_finite (u B : ℕ) :
    (∀ n m : ℕ, m - u ≤ B → n.factorial + u ^ 2 = m ^ 2 → n ≤ B * (B + 2 * u)) ∧
      {n : ℕ | ∃ m : ℕ, m - u ≤ B ∧ n.factorial + u ^ 2 = m ^ 2}.Finite := by
  have hbound : ∀ n m : ℕ, m - u ≤ B → n.factorial + u ^ 2 = m ^ 2 → n ≤ B * (B + 2 * u) := by
    intro n m hle heq
    have hfact_pos : 1 ≤ n.factorial := Nat.factorial_pos n
    have hu_lt_m : u < m := by
      by_contra hnot
      have hge : m ≤ u := not_lt.mp hnot
      have : m ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hge 2
      omega
    have hm_eq : m = (m - u) + u := by omega
    have hm_add : m + u = (m - u) + 2 * u := by omega
    have hsq_split : m ^ 2 = (m - u) * (m + u) + u ^ 2 := by
      conv_lhs => rw [hm_eq]
      rw [hm_add]
      ring
    have hprod : n.factorial = (m - u) * (m + u) := by omega
    have hprod_le : (m - u) * (m + u) ≤ B * (B + 2 * u) :=
      Nat.mul_le_mul hle (by omega)
    exact le_trans (self_le_factorial_nat n) (hprod ▸ hprod_le)
  refine ⟨hbound, ?_⟩
  refine (Set.finite_lt_nat (B * (B + 2 * u) + 1)).subset ?_
  rintro n ⟨m, hle, heq⟩
  have hle_B := hbound n m hle heq
  dsimp
  omega

/-- **Non-Weakening Reduction of Dabrowski Square Shifts to Near-Balanced Cofactors (`K * u < m`)**:
For every `u ≥ 1` and multiplier `K ≥ 1`, the imbalanced slice `m ≤ K * u` of `n! + u^2 = m^2` is
unconditionally finite (bounded by `n ≤ ((K - 1) * u) * ((K + 1) * u)`), so finiteness of
`n! + u^2 = m^2` is equivalent to finiteness on `K * u < m`. -/
theorem dabrowski_square_shift_finite_iff_balanced_cofactors {u K : ℕ}
    (_hu : 1 ≤ u) (hK : 1 ≤ K) :
    {n : ℕ | ∃ m : ℕ, m ≤ K * u ∧ n.factorial + u ^ 2 = m ^ 2}.Finite ∧
      ({n : ℕ | ∃ m : ℕ, n.factorial + u ^ 2 = m ^ 2}.Finite ↔
        {n : ℕ | ∃ m : ℕ, K * u < m ∧ n.factorial + u ^ 2 = m ^ 2}.Finite) := by
  have hlow_fin : {n : ℕ | ∃ m : ℕ, m ≤ K * u ∧ n.factorial + u ^ 2 = m ^ 2}.Finite := by
    refine (dabrowski_square_shift_bounded_cofactor_finite u ((K - 1) * u)).2.subset ?_
    rintro n ⟨m, hm_le, heq⟩
    refine ⟨m, ?_, heq⟩
    have hKu : K * u = (K - 1) * u + u := by
      rcases Nat.exists_eq_add_of_le hK with ⟨d, rfl⟩
      simp only [Nat.add_sub_cancel_left]
      ring
    omega
  refine ⟨hlow_fin, ?_⟩
  constructor
  · intro hfin
    exact hfin.subset (fun _ ⟨m, _, heq⟩ => ⟨m, heq⟩)
  · intro hhigh_fin
    refine (hlow_fin.union hhigh_fin).subset ?_
    rintro n ⟨m, heq⟩
    by_cases hle : m ≤ K * u
    · exact Or.inl ⟨m, hle, heq⟩
    · exact Or.inr ⟨m, by omega, heq⟩

/-- **Exact `2`-Adic Odd-Core Divisor-Split Equivalence for General Square Shifts**:
Let `u = 2 ^ r * u_zero` with `u_zero` odd, and suppose `2 * r + 3 ≤ n - binaryDigitSum n`. Let
`V = n - binaryDigitSum n` and `O_n = n! / 2 ^ V` be the odd core of `n!`. Then
`n! + (2 ^ r * u_zero) ^ 2 = m ^ 2` is solvable in `m : ℕ` if and only if `O_n` factors as
`a * b = O_n` with `|2 ^ (V - 2 * r - 2) * a - b| = u_zero`. -/
theorem dabrowski_square_shift_odd_core_split_iff {n r u_zero : ℕ}
    (_hu_pos : 1 ≤ u_zero) (hu_odd : u_zero % 2 = 1)
    (hrV : 2 * r + 3 ≤ n - binaryDigitSum n) :
    (∃ m : ℕ, n.factorial + (2 ^ r * u_zero) ^ 2 = m ^ 2) ↔
      ∃ a b : ℕ, a * b = n.factorial / 2 ^ (n - binaryDigitSum n) ∧
        (2 ^ (n - binaryDigitSum n - 2 * r - 2) * a + u_zero = b ∨
          b + u_zero = 2 ^ (n - binaryDigitSum n - 2 * r - 2) * a) := by
  set V := n - binaryDigitSum n
  set E := V - 2 * r - 2
  rcases exists_odd_cofactor_factorial_two_pow n with ⟨O, hO_odd, hfact⟩
  have hV_eq : V = 2 * r + 2 + E := by omega
  have hOn_eq : n.factorial / 2 ^ V = O := by
    rw [hfact]
    exact Nat.mul_div_right O (Nat.pos_of_ne_zero (by positivity))
  rw [hOn_eq]
  constructor
  · rintro ⟨m, hm⟩
    have hm_ne0 : m ≠ 0 := by
      rintro rfl
      have : 1 ≤ n.factorial := Nat.factorial_pos n
      omega
    rcases Nat.exists_eq_pow_mul_and_not_dvd hm_ne0 2 (by decide) with
      ⟨a, m_zero, hnot2_m, hm_split⟩
    have hm0_odd : m_zero % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one m_zero with h0 | h1
      · exact False.elim (hnot2_m (Nat.dvd_of_mod_eq_zero h0))
      · exact h1
    have h2r_dvd_m2 : 2 ^ (2 * r) ∣ m ^ 2 := by
      rw [← hm]
      have hd1 : 2 ^ (2 * r) ∣ n.factorial :=
        (two_pow_dvd_factorial_iff_le_sub_binaryDigitSum n (2 * r)).mpr (by omega)
      have hd2 : 2 ^ (2 * r) ∣ (2 ^ r * u_zero) ^ 2 := by
        refine ⟨u_zero ^ 2, ?_⟩
        rw [mul_pow, ← pow_mul, Nat.mul_comm r 2]
      exact Nat.dvd_add hd1 hd2
    have h2r_le_2a : 2 * r ≤ 2 * a := by
      have hm2_eq : m ^ 2 = 2 ^ (2 * a) * m_zero ^ 2 := by
        rw [hm_split, mul_pow, ← pow_mul, Nat.mul_comm a 2]
      rw [hm2_eq] at h2r_dvd_m2
      have hm0_sq_odd : (m_zero ^ 2) % 2 = 1 := nat_pow_mod_two_of_odd hm0_odd 2
      exact (two_pow_dvd_mul_odd_iff hm0_sq_odd).mp h2r_dvd_m2
    have hr_le_a : r ≤ a := by omega
    rcases Nat.exists_eq_add_of_le hr_le_a with ⟨c, rfl⟩
    set M := 2 ^ c * m_zero
    have hm_M : m = 2 ^ r * M := by
      dsimp [M]
      rw [hm_split, pow_add]
      ring
    have hreduced : 2 ^ (2 + E) * O + u_zero ^ 2 = M ^ 2 := by
      have hfact_split : n.factorial = 2 ^ (2 * r) * (2 ^ (2 + E) * O) := by
        rw [hfact, show n - binaryDigitSum n = V from rfl, hV_eq, pow_add]
        ring
      have hrhs_split : m ^ 2 = 2 ^ (2 * r) * M ^ 2 := by
        rw [hm_M, mul_pow, ← pow_mul, Nat.mul_comm r 2]
      have hlhs_u : (2 ^ r * u_zero) ^ 2 = 2 ^ (2 * r) * u_zero ^ 2 := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm r 2]
      have hmul_eq : 2 ^ (2 * r) * (2 ^ (2 + E) * O + u_zero ^ 2) = 2 ^ (2 * r) * M ^ 2 := by
        linarith [hm, hfact_split, hrhs_split, hlhs_u]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by positivity)) hmul_eq
    have hE_pos : 1 ≤ E := by omega
    have hM_odd : M % 2 = 1 := by
      have hM2_odd : (M ^ 2) % 2 = 1 := by
        rw [← hreduced]
        have heven_left : (2 ^ (2 + E) * O) % 2 = 0 := by
          have hmul4 : 2 ^ (2 + E) * O = 2 * (2 * 2 ^ E * O) := by
            rw [pow_add]
            ring
          rw [hmul4]
          omega
        have hodd_u2 : (u_zero ^ 2) % 2 = 1 := nat_pow_mod_two_of_odd hu_odd 2
        rw [Nat.add_mod, heven_left, hodd_u2]
      rcases Nat.mod_two_eq_zero_or_one M with h0 | h1
      · rcases Nat.dvd_of_mod_eq_zero h0 with ⟨t, ht⟩
        have hM2_even : M ^ 2 = 2 * (2 * t ^ 2) := by
          rw [ht]
          ring
        omega
      · exact h1
    have hu_lt_M : u_zero < M := by
      have hO_pos : 1 ≤ O := by omega
      have hpos_left : 1 ≤ 2 ^ (2 + E) * O :=
        Nat.mul_le_mul (Nat.one_le_pow (2 + E) 2 (by decide)) hO_pos
      by_contra hnot
      have hge : M ≤ u_zero := not_lt.mp hnot
      have : M ^ 2 ≤ u_zero ^ 2 := Nat.pow_le_pow_left hge 2
      omega
    set Y := (M - u_zero) / 2
    have hM_eq_Y : M = 2 * Y + u_zero := by omega
    have hYY_eq : Y * (Y + u_zero) = 2 ^ E * O := by
      have h4 : 4 * (Y * (Y + u_zero)) = 4 * (2 ^ E * O) := by
        have h22E : 2 ^ (2 + E) * O = 4 * (2 ^ E * O) := by
          rw [pow_add]
          ring
        have hsqM : M ^ 2 = 4 * (Y * (Y + u_zero)) + u_zero ^ 2 := by
          rw [hM_eq_Y]
          ring
        linarith [hreduced, h22E, hsqM]
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h4
    rcases Nat.mod_two_eq_zero_or_one Y with hY_even | hY_odd
    · have hYu_odd : (Y + u_zero) % 2 = 1 := by omega
      have hcop : Nat.Coprime (2 ^ E) (Y + u_zero) := by
        have hc2 : Nat.Coprime 2 (Y + u_zero) := by
          refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_
          rintro ⟨t, ht⟩
          omega
        exact hc2.pow_left E
      have hdvd_Y : 2 ^ E ∣ Y := by
        have hdvd_prod : 2 ^ E ∣ Y * (Y + u_zero) := ⟨O, hYY_eq⟩
        exact hcop.dvd_of_dvd_mul_right hdvd_prod
      rcases hdvd_Y with ⟨d_one, hd1⟩
      have hd1_mul : d_one * (Y + u_zero) = O := by
        have h1 : 2 ^ E * (d_one * (Y + u_zero)) = 2 ^ E * O := by
          calc
            2 ^ E * (d_one * (Y + u_zero)) = (2 ^ E * d_one) * (Y + u_zero) := by ring
            _ = Y * (Y + u_zero) := by rw [← hd1]
            _ = 2 ^ E * O := hYY_eq
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by positivity)) h1
      exact ⟨d_one, Y + u_zero, hd1_mul, Or.inl (by omega)⟩
    · have hcop : Nat.Coprime (2 ^ E) Y := by
        have hc2 : Nat.Coprime 2 Y := by
          refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_
          rintro ⟨t, ht⟩
          omega
        exact hc2.pow_left E
      have hdvd_Yu : 2 ^ E ∣ Y + u_zero := by
        have hdvd_prod : 2 ^ E ∣ Y * (Y + u_zero) := ⟨O, hYY_eq⟩
        exact hcop.dvd_of_dvd_mul_left hdvd_prod
      rcases hdvd_Yu with ⟨d_one, hd1⟩
      have hd1_mul : d_one * Y = O := by
        have h1 : 2 ^ E * (d_one * Y) = 2 ^ E * O := by
          calc
            2 ^ E * (d_one * Y) = Y * (2 ^ E * d_one) := by ring
            _ = Y * (Y + u_zero) := by rw [← hd1]
            _ = 2 ^ E * O := hYY_eq
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by positivity)) h1
      exact ⟨d_one, Y, hd1_mul, Or.inr hd1⟩
  · rintro ⟨a, b, hab, hsplit | hsplit⟩
    · refine ⟨2 ^ r * (2 * (2 ^ E * a) + u_zero), ?_⟩
      have hfact_V : n.factorial = 2 ^ (2 * r + 2 + E) * (a * b) := by
        rw [hfact, show n - binaryDigitSum n = V from rfl, hV_eq, ← hab]
      rw [hfact_V, ← hsplit]
      simp only [pow_add, mul_pow, ← pow_mul]
      have h2r : r * 2 = 2 * r := Nat.mul_comm r 2
      rw [h2r]
      ring
    · refine ⟨2 ^ r * (2 * b + u_zero), ?_⟩
      have hfact_V : n.factorial = 2 ^ (2 * r + 2 + E) * (a * b) := by
        rw [hfact, show n - binaryDigitSum n = V from rfl, hV_eq, ← hab]
      rw [hfact_V]
      have h2Ea : 2 ^ E * a = b + u_zero := hsplit.symm
      calc
        2 ^ (2 * r + 2 + E) * (a * b) + (2 ^ r * u_zero) ^ 2
            = 2 ^ (2 * r) * 4 * ((2 ^ E * a) * b) + (2 ^ r) ^ 2 * u_zero ^ 2 := by
              rw [pow_add, pow_add, mul_pow]
              ring
        _ = 2 ^ (2 * r) * 4 * ((b + u_zero) * b) + 2 ^ (2 * r) * u_zero ^ 2 := by
              rw [h2Ea, ← pow_mul, Nat.mul_comm r 2]
        _ = (2 ^ r * (2 * b + u_zero)) ^ 2 := by
              rw [mul_pow, ← pow_mul, Nat.mul_comm r 2]
              ring

/-- **Unconditional Square-Shift Exclusion for Odd `2`-Adic Factorial Valuations**:
Whenever `(n - binaryDigitSum n) % 2 = 1`, the equation `n! + u^2 = m^2` has **no** solution
`m : ℕ` for any shift `u` divisible by `2 ^ ((n - binaryDigitSum n + 1) / 2)`. -/
theorem not_dabrowski_square_shift_of_odd_two_adic_factorial {n u : ℕ}
    (hodd_V : (n - binaryDigitSum n) % 2 = 1)
    (hdvd_u : 2 ^ ((n - binaryDigitSum n + 1) / 2) ∣ u) :
    ¬ ∃ m : ℕ, n.factorial + u ^ 2 = m ^ 2 := by
  rintro ⟨m, hm⟩
  set V := n - binaryDigitSum n
  rcases exists_odd_cofactor_factorial_two_pow n with ⟨O, hO_odd, hfact⟩
  rcases hdvd_u with ⟨t, rfl⟩
  have hu_sq : (2 ^ ((V + 1) / 2) * t) ^ 2 = 2 ^ V * (2 * t ^ 2) := by
    rw [mul_pow, ← pow_mul]
    have hexp : ((V + 1) / 2) * 2 = V + 1 := by omega
    rw [hexp, pow_succ]
    ring
  have hm2_eq : m ^ 2 = 2 ^ V * (O + 2 * t ^ 2) := by
    rw [← hm, hfact, show n - binaryDigitSum n = V from rfl, hu_sq]
    ring
  have hW_odd : (O + 2 * t ^ 2) % 2 = 1 := by omega
  have hm_ne0 : m ≠ 0 := by
    rintro rfl
    have hO1 : 1 ≤ O + 2 * t ^ 2 := by omega
    have h2V1 : 1 ≤ 2 ^ V := Nat.one_le_pow V 2 (by decide)
    have : 1 ≤ 2 ^ V * (O + 2 * t ^ 2) := Nat.mul_le_mul h2V1 hO1
    omega
  rcases Nat.exists_eq_pow_mul_and_not_dvd hm_ne0 2 (by decide) with
    ⟨a, m_zero, hnot2_m, hm_split⟩
  have hm0_odd : m_zero % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m_zero with h0 | h1
    · exact False.elim (hnot2_m (Nat.dvd_of_mod_eq_zero h0))
    · exact h1
  have hm0_sq_odd : (m_zero ^ 2) % 2 = 1 := nat_pow_mod_two_of_odd hm0_odd 2
  have h2a_eq : 2 ^ (2 * a) * m_zero ^ 2 = 2 ^ V * (O + 2 * t ^ 2) := by
    calc
      2 ^ (2 * a) * m_zero ^ 2 = (2 ^ a * m_zero) ^ 2 := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm a 2]
      _ = m ^ 2 := by rw [← hm_split]
      _ = 2 ^ V * (O + 2 * t ^ 2) := hm2_eq
  have hle1 : 2 * a ≤ V :=
    (two_pow_dvd_mul_odd_iff hW_odd).mp ⟨m_zero ^ 2, h2a_eq.symm⟩
  have hle2 : V ≤ 2 * a :=
    (two_pow_dvd_mul_odd_iff hm0_sq_odd).mp ⟨O + 2 * t ^ 2, h2a_eq⟩
  omega

/-- **Infinite High-`2`-Adic Square-Shift Impossibility at Every Power-of-Two Factorial `(2^k)!`**:
For every `k ≥ 1` and every `u` divisible by `2 ^ (2 ^ (k - 1))`, `(2^k)! + u^2 = m^2` has no
natural-number solution `m`. -/
theorem not_dabrowski_two_pow_factorial_high_even_square_shift {k u : ℕ}
    (hk : 1 ≤ k) (hdvd_u : 2 ^ (2 ^ (k - 1)) ∣ u) :
    ¬ ∃ m : ℕ, (2 ^ k).factorial + u ^ 2 = m ^ 2 := by
  have hs : binaryDigitSum (2 ^ k) = 1 := binaryDigitSum_two_pow k
  have h2k_even : (2 ^ k) % 2 = 0 := by
    rcases Nat.exists_eq_add_of_le hk with ⟨d, rfl⟩
    rw [Nat.add_comm 1 d, pow_succ']
    omega
  have h2k_ge2 : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hV_odd : (2 ^ k - binaryDigitSum (2 ^ k)) % 2 = 1 := by
    rw [hs]
    omega
  have hhalf : (2 ^ k - binaryDigitSum (2 ^ k) + 1) / 2 = 2 ^ (k - 1) := by
    rw [hs]
    rcases Nat.exists_eq_add_of_le hk with ⟨d, rfl⟩
    simp only [Nat.add_sub_cancel_left]
    rw [Nat.add_comm 1 d, pow_succ']
    omega
  apply not_dabrowski_square_shift_of_odd_two_adic_factorial hV_odd
  rwa [hhalf]

end TruthMines.BrocardRamanujanFactorialSquares
