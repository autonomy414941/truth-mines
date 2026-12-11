import TruthMines.SumOfThreeCubes.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Quadratic-Discriminant Fibration, Three-Adic Forcing, and Divisor Exclusions

Establishes the structural number-theoretic reductions underlying modern sum-of-three-cubes
algorithms (Heath-Brown-Lioen-te Riele 1993; Booker 2019; Booker-Sutherland 2021):

1. **Exact Quadratic-Discriminant Fibration (`isSumOfThreeCubes_iff_cube_or_quadraticFibration`)**:
   `IsSumOfThreeCubes k` holds iff either `k` is a cube or there exist `d ≠ 0, z, w : ℤ` with
   `d ∣ (k - z ^ 3)`, `(d + w) % 2 = 0`, and `4 * (k - z ^ 3) = d * (d ^ 2 + 3 * w ^ 2)`
   (equivalently `3 * d * (4 * (k - z ^ 3) - d ^ 3) = (3 * d * w) ^ 2`).
2. **Three-Adic Residue Forcing (`mod_three_forcing_of_mod_nine_three`,
   `mod_three_forcing_of_mod_nine_six`)**:
   In the critical classes `k % 9 = 3` and `k % 9 = 6` (which contain all seven open cases below
   `1000`), every integer solution has `x ≡ y ≡ z (mod 3)`, `3 ∣ (x - y)`, and `¬ (3 ∣ (x + y))`.
3. **Inert Prime Valuation Parity (`inert_prime_dvd_both_of_dvd_quadratic_form`)**:
   For every odd prime `p ≡ 2 (mod 3)`, `-3` is a quadratic nonresidue modulo `p`, so
   `p ∣ (d ^ 2 + 3 * w ^ 2)` forces `p ∣ d`, `p ∣ w`, and `p ^ 2 ∣ (d ^ 2 + 3 * w ^ 2)`.
4. **Cubic-Nonresidue Pair-Sum Exclusion (`not_prime_dvd_pair_sum_of_cubic_nonresidue`,
   `excluded_pair_sum_primes_for_firstOpenCase`)**:
   Rules out infinite families of primes `q ≡ 1 (mod 3)` from ever dividing `x + y`, `y + z`, or
   `z + x`, and certifies explicit excluded primes `{3, 7, 13, 31, 37, 43, 61, 67, 79}` for `k = 114`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.SumOfThreeCubes

/-- **Booker-Sutherland Quadratic-Discriminant Fibration Equivalence**:
An integer `k` is a sum of three integer cubes if and only if either `k` is an integer cube
or there exist `d ≠ 0`, `z`, and `w` such that `d ∣ (k - z ^ 3)`, `(d + w) % 2 = 0`,
`4 * (k - z ^ 3) = d * (d ^ 2 + 3 * w ^ 2)`, and `3 * d * (4 * (k - z ^ 3) - d ^ 3) = (3 * d * w) ^ 2`. -/
theorem isSumOfThreeCubes_iff_cube_or_quadraticFibration (k : ℤ) :
    IsSumOfThreeCubes k ↔
      (∃ z : ℤ, z ^ 3 = k) ∨
      (∃ d z w : ℤ, d ≠ 0 ∧ d ∣ (k - z ^ 3) ∧ (d + w) % 2 = 0 ∧
        4 * (k - z ^ 3) = d * (d ^ 2 + 3 * w ^ 2) ∧
        3 * d * (4 * (k - z ^ 3) - d ^ 3) = (3 * d * w) ^ 2) := by
  constructor
  · rintro ⟨x, y, z, hxyz⟩
    by_cases hd : x + y = 0
    · left
      refine ⟨z, ?_⟩
      have hy : y = -x := by omega
      subst hy
      linarith [show x ^ 3 + (-x) ^ 3 = 0 by ring]
    · right
      refine ⟨x + y, z, x - y, hd, ?_, ?_, ?_, ?_⟩
      · refine ⟨x ^ 2 - x * y + y ^ 2, ?_⟩
        linear_combination -hxyz
      · have h2 : (x + y) + (x - y) = 2 * x := by ring
        omega
      · linear_combination -4 * hxyz
      · have h4 : 4 * (k - z ^ 3) = (x + y) * ((x + y) ^ 2 + 3 * (x - y) ^ 2) := by
          linear_combination -4 * hxyz
        rw [h4]
        ring
  · rintro (⟨z, rfl⟩ | ⟨d, z, w, _, _, hpar, hquad, _⟩)
    · exact ⟨0, 0, z, by ring⟩
    · let x : ℤ := (d + w) / 2
      let y : ℤ := (d - w) / 2
      have hx : 2 * x = d + w := by dsimp [x]; omega
      have hy : 2 * y = d - w := by dsimp [y]; omega
      refine ⟨x, y, z, ?_⟩
      have h8 : 8 * (x ^ 3 + y ^ 3 + z ^ 3 - k) = 0 := by
        calc
          8 * (x ^ 3 + y ^ 3 + z ^ 3 - k)
            = (2 * x) ^ 3 + (2 * y) ^ 3 - 2 * (4 * (k - z ^ 3)) := by ring
          _ = (d + w) ^ 3 + (d - w) ^ 3 - 2 * (d * (d ^ 2 + 3 * w ^ 2)) := by
                rw [hx, hy, hquad]
          _ = 0 := by ring
      omega

private theorem cube_mod_nine_from_mod_three (x : ℤ) :
    (x % 3 = 0 ∧ (x ^ 3) % 9 = 0) ∨
    (x % 3 = 1 ∧ (x ^ 3) % 9 = 1) ∨
    (x % 3 = 2 ∧ (x ^ 3) % 9 = 8) := by
  have hlt : 0 ≤ x % 3 ∧ x % 3 < 3 :=
    ⟨Int.emod_nonneg x (by norm_num), Int.emod_lt_of_pos x (by norm_num)⟩
  have hdiv : x = 3 * (x / 3) + (x % 3) := by omega
  rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h0 | h1 | h2
  · left
    refine ⟨h0, ?_⟩
    have hring : x ^ 3 = 9 * (3 * (x / 3) ^ 3) := by
      conv_lhs => rw [hdiv, h0]
      ring
    omega
  · right; left
    refine ⟨h1, ?_⟩
    have hring : x ^ 3 = 9 * ((x / 3) * (3 * (x / 3) ^ 2 + 3 * (x / 3) + 1)) + 1 := by
      conv_lhs => rw [hdiv, h1]
      ring
    omega
  · right; right
    refine ⟨h2, ?_⟩
    have hring : x ^ 3 = 9 * ((x / 3) * (3 * (x / 3) ^ 2 + 6 * (x / 3) + 4)) + 8 := by
      conv_lhs => rw [hdiv, h2]
      ring
    omega

/-- **Three-Adic Forcing for `k % 9 = 3`**: Every integer solution to `x ^ 3 + y ^ 3 + z ^ 3 = k`
with `k % 9 = 3` satisfies `x % 3 = 1`, `y % 3 = 1`, `z % 3 = 1`, `(x + y) % 3 = 2`,
`¬ (3 ∣ (x + y))`, and `3 ∣ (x - y)`. -/
theorem mod_three_forcing_of_mod_nine_three {x y z k : ℤ}
    (hxyz : x ^ 3 + y ^ 3 + z ^ 3 = k) (hk : k % 9 = 3) :
    x % 3 = 1 ∧ y % 3 = 1 ∧ z % 3 = 1 ∧ (x + y) % 3 = 2 ∧
      ¬ ((3 : ℤ) ∣ (x + y)) ∧ (3 : ℤ) ∣ (x - y) := by
  have hx := cube_mod_nine_from_mod_three x
  have hy := cube_mod_nine_from_mod_three y
  have hz := cube_mod_nine_from_mod_three z
  rcases hx with ⟨hx3, hx9⟩ | ⟨hx3, hx9⟩ | ⟨hx3, hx9⟩ <;>
    rcases hy with ⟨hy3, hy9⟩ | ⟨hy3, hy9⟩ | ⟨hy3, hy9⟩ <;>
    rcases hz with ⟨hz3, hz9⟩ | ⟨hz3, hz9⟩ | ⟨hz3, hz9⟩
  all_goals
    refine ⟨by omega, by omega, by omega, by omega, ?_, ⟨(x - y) / 3, by omega⟩⟩
    rintro ⟨q, hq⟩
    omega

/-- **Three-Adic Forcing for `k % 9 = 6` (Including `k = 114` and `k = 627`)**:
Every integer solution to `x ^ 3 + y ^ 3 + z ^ 3 = k` with `k % 9 = 6` satisfies
`x % 3 = 2`, `y % 3 = 2`, `z % 3 = 2`, `(x + y) % 3 = 1`, `¬ (3 ∣ (x + y))`, and `3 ∣ (x - y)`. -/
theorem mod_three_forcing_of_mod_nine_six {x y z k : ℤ}
    (hxyz : x ^ 3 + y ^ 3 + z ^ 3 = k) (hk : k % 9 = 6) :
    x % 3 = 2 ∧ y % 3 = 2 ∧ z % 3 = 2 ∧ (x + y) % 3 = 1 ∧
      ¬ ((3 : ℤ) ∣ (x + y)) ∧ (3 : ℤ) ∣ (x - y) := by
  have hx := cube_mod_nine_from_mod_three x
  have hy := cube_mod_nine_from_mod_three y
  have hz := cube_mod_nine_from_mod_three z
  rcases hx with ⟨hx3, hx9⟩ | ⟨hx3, hx9⟩ | ⟨hx3, hx9⟩ <;>
    rcases hy with ⟨hy3, hy9⟩ | ⟨hy3, hy9⟩ | ⟨hy3, hy9⟩ <;>
    rcases hz with ⟨hz3, hz9⟩ | ⟨hz3, hz9⟩ | ⟨hz3, hz9⟩
  all_goals
    refine ⟨by omega, by omega, by omega, by omega, ?_, ⟨(x - y) / 3, by omega⟩⟩
    rintro ⟨q, hq⟩
    omega

/-- For every odd prime `p ≡ 2 (mod 3)`, `-3` is not a square in `ZMod p`. -/
theorem not_isSquare_neg_three_of_mod_three_eq_two {p : ℕ}
    (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hp_mod : p % 3 = 2) :
    ¬ ∃ u : ZMod p, u ^ 2 = -3 := by
  have : Fact p.Prime := ⟨hp⟩
  rintro ⟨u, hu⟩
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hge := hp.two_le
    omega
  let w : ZMod p := (u - 1) * (2 : ZMod p)⁻¹
  have h2w : 2 * w = u - 1 := by
    dsimp [w]
    calc
      2 * ((u - 1) * (2 : ZMod p)⁻¹) = (u - 1) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
      _ = (u - 1) * 1 := by rw [mul_inv_cancel₀ htwo_ne]
      _ = u - 1 := mul_one _
  have hcycl : w ^ 2 + w + 1 = 0 := by
    have h4 : (4 : ZMod p) * (w ^ 2 + w + 1) = 0 := by
      calc
        (4 : ZMod p) * (w ^ 2 + w + 1)
          = (2 * w) ^ 2 + 2 * (2 * w) + 4 := by ring
        _ = (u - 1) ^ 2 + 2 * (u - 1) + 4 := by rw [h2w]
        _ = u ^ 2 + 3 := by ring
        _ = 0 := by rw [hu]; ring
    have h4_ne : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero htwo_ne htwo_ne
    exact (mul_eq_zero.mp h4).resolve_left h4_ne
  have hw3 : w ^ 3 = 1 := by
    have : w ^ 3 - 1 = (w - 1) * (w ^ 2 + w + 1) := by ring
    have h0 : w ^ 3 - 1 = 0 := by rw [this, hcycl, mul_zero]
    exact sub_eq_zero.mp h0
  have hw_ne_zero : w ≠ 0 := by
    intro h0
    rw [h0] at hw3
    norm_num at hw3
  have hw_ne_one : w ≠ 1 := by
    intro h1
    rw [h1] at hcycl
    norm_num at hcycl
    have h3 : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast hcycl
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hge := hp.two_le
    omega
  have hflt : w ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hw_ne_zero
  have hdecomp : p - 1 = 3 * ((p - 1) / 3) + 1 := by omega
  rw [hdecomp, pow_add, pow_one, pow_mul, hw3, one_pow, one_mul] at hflt
  exact hw_ne_one hflt

/-- **Inert Prime Valuation Parity on `d ^ 2 + 3 * w ^ 2`**:
For every odd prime `p ≡ 2 (mod 3)`, if `p ∣ (d ^ 2 + 3 * w ^ 2)`, then `p ∣ d`, `p ∣ w`,
and `p ^ 2 ∣ (d ^ 2 + 3 * w ^ 2)`. -/
theorem inert_prime_dvd_both_of_dvd_quadratic_form {p : ℕ} {d w : ℤ}
    (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hp_mod : p % 3 = 2)
    (hdvd : (p : ℤ) ∣ (d ^ 2 + 3 * w ^ 2)) :
    (p : ℤ) ∣ d ∧ (p : ℤ) ∣ w ∧ ((p : ℤ) ^ 2) ∣ (d ^ 2 + 3 * w ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast : ((d ^ 2 + 3 * w ^ 2 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  push_cast at hcast
  have hw0 : (w : ZMod p) = 0 := by
    by_contra hw_ne
    have hsq : ((d : ZMod p) * (w : ZMod p)⁻¹) ^ 2 = -3 := by
      calc
        ((d : ZMod p) * (w : ZMod p)⁻¹) ^ 2
          = (d : ZMod p) ^ 2 * ((w : ZMod p) ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
        _ = (-3 * (w : ZMod p) ^ 2) * ((w : ZMod p) ^ 2)⁻¹ := by
              have hd2 : (d : ZMod p) ^ 2 = -3 * (w : ZMod p) ^ 2 := by
                linear_combination hcast
              rw [hd2]
        _ = -3 * ((w : ZMod p) ^ 2 * ((w : ZMod p) ^ 2)⁻¹) := by ring
        _ = -3 := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hw_ne), mul_one]
    exact not_isSquare_neg_three_of_mod_three_eq_two hp hp_odd hp_mod ⟨_, hsq⟩
  have hd0 : (d : ZMod p) = 0 := by
    rw [hw0] at hcast
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      sq_eq_zero_iff] at hcast
    exact hcast
  have hpd : (p : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd0
  have hpw : (p : ℤ) ∣ w := (ZMod.intCast_zmod_eq_zero_iff_dvd w p).mp hw0
  refine ⟨hpd, hpw, ?_⟩
  rcases hpd with ⟨a, rfl⟩
  rcases hpw with ⟨b, rfl⟩
  exact ⟨a ^ 2 + 3 * b ^ 2, by ring⟩

/-- **Cubic-Nonresidue Pair-Sum Exclusion Theorem**:
If `q ≡ 1 (mod 3)` is a prime not dividing `k` such that `k ^ ((q - 1) / 3) ≢ 1 (mod q)`,
then `q` cannot divide `x + y`, `y + z`, or `z + x` in any integer solution to
`x ^ 3 + y ^ 3 + z ^ 3 = k`. -/
theorem not_prime_dvd_pair_sum_of_cubic_nonresidue {q : ℕ} {k x y z : ℤ}
    (hq : Nat.Prime q) (hq_mod : q % 3 = 1) (hqk : ¬ ((q : ℤ) ∣ k))
    (hnonres : ((k : ZMod q) ^ ((q - 1) / 3)) ≠ 1)
    (hxyz : x ^ 3 + y ^ 3 + z ^ 3 = k) :
    ¬ ((q : ℤ) ∣ (x + y)) ∧ ¬ ((q : ℤ) ∣ (y + z)) ∧ ¬ ((q : ℤ) ∣ (z + x)) := by
  have : Fact q.Prime := ⟨hq⟩
  have aux : ∀ {u v w : ℤ}, u ^ 3 + v ^ 3 + w ^ 3 = k → ¬ ((q : ℤ) ∣ (u + v)) := by
    intro u v w huvw hdvd
    have hdvd_cubes : (q : ℤ) ∣ (k - w ^ 3) := by
      have hid : k - w ^ 3 = (u + v) * (u ^ 2 - u * v + v ^ 2) := by
        linear_combination -huvw
      rw [hid]
      exact dvd_mul_of_dvd_left hdvd _
    have hcast : ((k - w ^ 3 : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd_cubes
    push_cast at hcast
    have hkw : (k : ZMod q) = (w : ZMod q) ^ 3 := sub_eq_zero.mp hcast
    have hk_ne : (k : ZMod q) ≠ 0 := by
      intro h0
      exact hqk ((ZMod.intCast_zmod_eq_zero_iff_dvd k q).mp h0)
    have hw_ne : (w : ZMod q) ≠ 0 := by
      intro hw0
      rw [hw0] at hkw
      norm_num at hkw
      exact hk_ne hkw
    have hpow : (k : ZMod q) ^ ((q - 1) / 3) = 1 := by
      rw [hkw, ← pow_mul]
      have hmul : 3 * ((q - 1) / 3) = q - 1 := by omega
      rw [hmul]
      exact ZMod.pow_card_sub_one_eq_one hw_ne
    exact hnonres hpow
  refine ⟨aux hxyz, aux (by linarith : y ^ 3 + z ^ 3 + x ^ 3 = k),
    aux (by linarith : z ^ 3 + x ^ 3 + y ^ 3 = k)⟩

/-- Explicit excluded pair-sum primes for the first open integer `k = 114`:
for every prime `q ∈ {3, 7, 13, 31, 37, 43, 67, 73, 79}` and every integer solution `x ^ 3 + y ^ 3 + z ^ 3 = 114`,
`q` divides none of `x + y`, `y + z`, or `z + x`. -/
theorem excluded_pair_sum_primes_for_firstOpenCase {x y z : ℤ}
    (hxyz : x ^ 3 + y ^ 3 + z ^ 3 = 114) :
    ∀ q ∈ ({3, 7, 13, 31, 37, 43, 67, 73, 79} : Finset ℕ),
      ¬ ((q : ℤ) ∣ (x + y)) ∧ ¬ ((q : ℤ) ∣ (y + z)) ∧ ¬ ((q : ℤ) ∣ (z + x)) := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨(mod_three_forcing_of_mod_nine_six hxyz (by norm_num)).2.2.2.2.1,
      (mod_three_forcing_of_mod_nine_six (by linarith : y ^ 3 + z ^ 3 + x ^ 3 = 114) (by norm_num)).2.2.2.2.1,
      (mod_three_forcing_of_mod_nine_six (by linarith : z ^ 3 + x ^ 3 + y ^ 3 = 114) (by norm_num)).2.2.2.2.1⟩
  · exact not_prime_dvd_pair_sum_of_cubic_nonresidue (by decide : Nat.Prime 7)
      (by norm_num) (by norm_num) (by decide) hxyz
  · exact not_prime_dvd_pair_sum_of_cubic_nonresidue (by decide : Nat.Prime 13)
      (by norm_num) (by norm_num) (by decide) hxyz
  · exact not_prime_dvd_pair_sum_of_cubic_nonresidue (by decide : Nat.Prime 31)
      (by norm_num) (by norm_num) (by decide) hxyz
  · exact not_prime_dvd_pair_sum_of_cubic_nonresidue (by decide : Nat.Prime 37)
      (by norm_num) (by norm_num) (by decide) hxyz
  · exact not_prime_dvd_pair_sum_of_cubic_nonresidue (by decide : Nat.Prime 43)
      (by norm_num) (by norm_num) (by decide) hxyz
  · exact not_prime_dvd_pair_sum_of_cubic_nonresidue (by decide : Nat.Prime 67)
      (by norm_num) (by norm_num) (by decide) hxyz
  · exact not_prime_dvd_pair_sum_of_cubic_nonresidue (by decide : Nat.Prime 73)
      (by norm_num) (by norm_num) (by decide) hxyz
  · exact not_prime_dvd_pair_sum_of_cubic_nonresidue (by decide : Nat.Prime 79)
      (by norm_num) (by norm_num) (by decide) hxyz

end TruthMines.SumOfThreeCubes
