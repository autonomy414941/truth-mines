import TruthMines.PerfectCuboid.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq

/-!
# Local-Global (Hasse Principle) and Finite-Modulus Method Barriers

Proves the **Universal Finite-Modulus / Hensel Local-Solvability Barrier** for the Perfect Cuboid
system: for **every** prime `p` (both `p = 2` and every odd prime `p`) and **every** exponent
`k ≥ 1`, there exist positive integers `(a, b, c, dab, dac, dbc, g)` with `¬ (p ∣ a)` (locally
primitive at `p`) satisfying `b^2 + c^2 = dbc^2` identically in `ℕ` and all four cuboid equations
modulo `p^k`. Consequently, no single-prime `p`-adic or finite congruence obstruction modulo `p^k`
can ever refute `ExistsPerfectCuboid`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PerfectCuboid

private theorem exists_sq_modEq_odd_prime_pow {p x : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hx : x ≡ 1 [MOD p]) (k : ℕ) :
    ∃ r : ℕ, r ≡ 1 [MOD p] ∧ r ^ 2 ≡ x [MOD p ^ k] := by
  have : NeZero p := ⟨hp.ne_zero⟩
  suffices h : ∀ m : ℕ, 1 ≤ m → ∃ r : ℕ, r ≡ 1 [MOD p] ∧ r ^ 2 ≡ x [MOD p ^ m] by
    by_cases hk : 1 ≤ k
    · exact h k hk
    · have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨1, rfl, by simp [Nat.ModEq, Nat.mod_one]⟩
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm1 : m = 0
    · subst hm1
      refine ⟨1, rfl, ?_⟩
      simpa using hx.symm
    · rcases ih (by omega) with ⟨r, hr1, hrm⟩
      have hdvd_z : ((p : ℤ) ^ m) ∣ ((r : ℤ) ^ 2 - (x : ℤ)) := by
        exact_mod_cast (Nat.modEq_iff_dvd.mp hrm.symm)
      rcases hdvd_z with ⟨q, hq⟩
      have hp_odd_mod : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with rfl | hodd
        · exact absurd rfl hp_odd
        · exact hodd
      let inv2 : ℕ := (p + 1) / 2
      have hinv2 : 2 * inv2 = p + 1 := by omega
      let t_z : ZMod p := -(q : ZMod p) * (inv2 : ZMod p)
      let t : ℕ := t_z.val
      let r' : ℕ := r + t * p ^ m
      refine ⟨r', ?_, ?_⟩
      · have hpm : p ∣ p ^ m := dvd_pow_self p hm1
        have hmod : (r + t * p ^ m) % p = r % p := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hpm, mul_zero, Nat.zero_mod,
            add_zero, Nat.mod_mod]
        exact hmod.trans hr1
      · have hr_one : (r : ZMod p) = 1 := by
          rw [← Nat.cast_one]
          exact (ZMod.natCast_eq_natCast_iff r 1 p).mpr hr1
        have h2inv : (2 : ZMod p) * (inv2 : ZMod p) = 1 := by
          have hcast : ((2 * inv2 : ℕ) : ZMod p) = ((p + 1 : ℕ) : ZMod p) := by rw [hinv2]
          push_cast at hcast
          simpa [ZMod.natCast_self] using hcast
        have htz : (2 * (r : ZMod p) * (t : ZMod p) + (q : ZMod p)) = 0 := by
          have ht_cast : (t : ZMod p) = t_z := ZMod.natCast_zmod_val t_z
          rw [ht_cast, hr_one, mul_one]
          dsimp [t_z]
          calc
            (2 : ZMod p) * (-(q : ZMod p) * (inv2 : ZMod p)) + (q : ZMod p)
              = -(q : ZMod p) * ((2 : ZMod p) * (inv2 : ZMod p)) + (q : ZMod p) := by ring
            _ = -(q : ZMod p) * 1 + (q : ZMod p) := by rw [h2inv]
            _ = 0 := by ring
        have hp_dvd_coeff : (p : ℤ) ∣ (q + 2 * (r : ℤ) * (t : ℤ)) := by
          have hcast : ((q + 2 * (r : ℤ) * (t : ℤ) : ℤ) : ZMod p) = 0 := by
            push_cast
            rw [add_comm]
            exact htz
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast
        rcases hp_dvd_coeff with ⟨s, hs⟩
        have hdvd_next : ((p : ℤ) ^ (m + 1)) ∣ ((r' : ℤ) ^ 2 - (x : ℤ)) := by
          refine ⟨s + (t : ℤ) ^ 2 * (p : ℤ) ^ (m - 1), ?_⟩
          have hr'_z : (r' : ℤ) = (r : ℤ) + (t : ℤ) * (p : ℤ) ^ m := by simp [r']
          rw [hr'_z]
          have h2m : (p : ℤ) ^ (2 * m) = (p : ℤ) ^ (m + 1) * (p : ℤ) ^ (m - 1) := by
            rw [← pow_add]
            congr 1
            omega
          have hpow : (p : ℤ) ^ (m + 1) = (p : ℤ) * (p : ℤ) ^ m := by rw [pow_succ']
          calc
            ((r : ℤ) + (t : ℤ) * (p : ℤ) ^ m) ^ 2 - (x : ℤ)
              = ((r : ℤ) ^ 2 - (x : ℤ)) + 2 * (r : ℤ) * (t : ℤ) * (p : ℤ) ^ m +
                  (t : ℤ) ^ 2 * (p : ℤ) ^ (2 * m) := by ring
            _ = (p : ℤ) ^ m * q + 2 * (r : ℤ) * (t : ℤ) * (p : ℤ) ^ m +
                  (t : ℤ) ^ 2 * ((p : ℤ) ^ (m + 1) * (p : ℤ) ^ (m - 1)) := by
                    rw [hq, h2m]
            _ = (q + 2 * (r : ℤ) * (t : ℤ)) * (p : ℤ) ^ m +
                  (p : ℤ) ^ (m + 1) * ((t : ℤ) ^ 2 * (p : ℤ) ^ (m - 1)) := by ring
            _ = ((p : ℤ) * s) * (p : ℤ) ^ m +
                  (p : ℤ) ^ (m + 1) * ((t : ℤ) ^ 2 * (p : ℤ) ^ (m - 1)) := by rw [hs]
            _ = (p : ℤ) ^ (m + 1) * (s + (t : ℤ) ^ 2 * (p : ℤ) ^ (m - 1)) := by
                    rw [hpow]; ring
        exact (Nat.modEq_iff_dvd.mpr (by exact_mod_cast hdvd_next)).symm

private theorem exists_sq_modEq_two_pow {x : ℕ} (hx : x ≡ 1 [MOD 8]) (k : ℕ) :
    ∃ r : ℕ, r % 2 = 1 ∧ r ^ 2 ≡ x [MOD 2 ^ k] := by
  suffices h : ∀ m : ℕ, 3 ≤ m → ∃ r : ℕ, r % 2 = 1 ∧ r ^ 2 ≡ x [MOD 2 ^ m] by
    by_cases hk : 3 ≤ k
    · exact h k hk
    · rcases h 3 (by norm_num) with ⟨r, hr1, hr3⟩
      refine ⟨r, hr1, ?_⟩
      have hdvd : 2 ^ k ∣ 2 ^ 3 := Nat.pow_dvd_pow 2 (by omega)
      exact hr3.of_dvd hdvd
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm3 : m < 3
    · have hm2 : m = 2 := by omega
      subst hm2
      refine ⟨1, rfl, ?_⟩
      simpa using hx.symm
    · rcases ih (by omega) with ⟨r, hr_odd, hrm⟩
      have hdvd_z : ((2 : ℤ) ^ m) ∣ ((r : ℤ) ^ 2 - (x : ℤ)) := by
        exact_mod_cast (Nat.modEq_iff_dvd.mp hrm.symm)
      rcases hdvd_z with ⟨q, hq⟩
      let t : ℕ := (q % 2).natAbs
      have ht_mod : (t : ℤ) = q % 2 := by
        dsimp [t]
        exact Int.natAbs_of_nonneg (Int.emod_nonneg q (by norm_num))
      have ht_le : t ≤ 1 := by
        dsimp [t]
        have h1 := Int.emod_lt_of_pos q (by norm_num : (0 : ℤ) < 2)
        have h0 := Int.emod_nonneg q (by norm_num : (2 : ℤ) ≠ 0)
        omega
      let r' : ℕ := r + t * 2 ^ (m - 1)
      refine ⟨r', ?_, ?_⟩
      · have hm1 : 1 ≤ m - 1 := by omega
        have h2d : 2 ∣ 2 ^ (m - 1) := dvd_pow_self 2 (by omega)
        have hmod : (r + t * 2 ^ (m - 1)) % 2 = r % 2 := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd h2d, mul_zero, Nat.zero_mod,
            add_zero, Nat.mod_mod]
        exact hmod.trans hr_odd
      · have h2_dvd : (2 : ℤ) ∣ (q + (r : ℤ) * (t : ℤ)) := by
          have hr_z : (r : ℤ) % 2 = 1 := by exact_mod_cast hr_odd
          have hmod_sum : (q + (r : ℤ) * (t : ℤ)) % 2 = 0 := by
            rw [Int.add_emod, Int.mul_emod, ht_mod, hr_z, Int.emod_emod]
            have hq2 := Int.emod_nonneg q (by norm_num : (2 : ℤ) ≠ 0)
            have hq2' := Int.emod_lt_of_pos q (by norm_num : (0 : ℤ) < 2)
            omega
          exact Int.dvd_of_emod_eq_zero hmod_sum
        rcases h2_dvd with ⟨s, hs⟩
        have hdvd_next : ((2 : ℤ) ^ (m + 1)) ∣ ((r' : ℤ) ^ 2 - (x : ℤ)) := by
          refine ⟨s + (t : ℤ) ^ 2 * (2 : ℤ) ^ (m - 3), ?_⟩
          have hr'_z : (r' : ℤ) = (r : ℤ) + (t : ℤ) * (2 : ℤ) ^ (m - 1) := by
            simp [r']
          rw [hr'_z]
          have hm_ge : 3 ≤ m := by omega
          have hpow1 : 2 * (2 : ℤ) ^ (m - 1) = (2 : ℤ) ^ m := by
            have : m = (m - 1) + 1 := by omega
            conv_rhs => rw [this, pow_succ']
          have hpow2 : (2 : ℤ) ^ (2 * (m - 1)) = (2 : ℤ) ^ (m + 1) * (2 : ℤ) ^ (m - 3) := by
            rw [← pow_add]
            congr 1
            omega
          have hpow3 : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ']
          calc
            ((r : ℤ) + (t : ℤ) * (2 : ℤ) ^ (m - 1)) ^ 2 - (x : ℤ)
              = ((r : ℤ) ^ 2 - (x : ℤ)) +
                  (r : ℤ) * (t : ℤ) * (2 * (2 : ℤ) ^ (m - 1)) +
                  (t : ℤ) ^ 2 * (2 : ℤ) ^ (2 * (m - 1)) := by ring
            _ = (2 : ℤ) ^ m * q + (r : ℤ) * (t : ℤ) * (2 : ℤ) ^ m +
                  (t : ℤ) ^ 2 * ((2 : ℤ) ^ (m + 1) * (2 : ℤ) ^ (m - 3)) := by
                    rw [hq, hpow1, hpow2]
            _ = (q + (r : ℤ) * (t : ℤ)) * (2 : ℤ) ^ m +
                  (2 : ℤ) ^ (m + 1) * ((t : ℤ) ^ 2 * (2 : ℤ) ^ (m - 3)) := by ring
            _ = (2 * s) * (2 : ℤ) ^ m +
                  (2 : ℤ) ^ (m + 1) * ((t : ℤ) ^ 2 * (2 : ℤ) ^ (m - 3)) := by rw [hs]
            _ = (2 : ℤ) ^ (m + 1) * (s + (t : ℤ) ^ 2 * (2 : ℤ) ^ (m - 3)) := by
                    rw [hpow3]; ring
        exact (Nat.modEq_iff_dvd.mpr (by exact_mod_cast hdvd_next)).symm

/-- **Universal `p`-adic / Finite-Modulus Local-Solvability Barrier**:
For **every** prime `p` and **every** exponent `k ≥ 1`, the perfect cuboid system admits a
locally primitive positive integer solution `(a, b, c, dab, dac, dbc, g)` modulo `p ^ k`
(with `¬ (p ∣ a)` and `b ^ 2 + c ^ 2 = dbc ^ 2` identically in `ℕ`).
Thus no single-prime congruence obstruction modulo `p ^ k` can refute `ExistsPerfectCuboid`. -/
theorem local_solvability_all_prime_powers (p k : ℕ) (hp : Nat.Prime p) (_ : 1 ≤ k) :
    ∃ a b c dab dac dbc g : ℕ,
      0 < a ∧ 0 < b ∧ 0 < c ∧ ¬ (p ∣ a) ∧
      b ^ 2 + c ^ 2 = dbc ^ 2 ∧
      dab ^ 2 ≡ a ^ 2 + b ^ 2 [MOD p ^ k] ∧
      dac ^ 2 ≡ a ^ 2 + c ^ 2 [MOD p ^ k] ∧
      g ^ 2 ≡ a ^ 2 + b ^ 2 + c ^ 2 [MOD p ^ k] := by
  by_cases hp2 : p = 2
  · subst hp2
    have h1 : 1 ^ 2 + (3 * 16) ^ 2 ≡ 1 [MOD 8] := by decide
    have h2 : 1 ^ 2 + (4 * 16) ^ 2 ≡ 1 [MOD 8] := by decide
    have h3 : 1 ^ 2 + (3 * 16) ^ 2 + (4 * 16) ^ 2 ≡ 1 [MOD 8] := by decide
    rcases exists_sq_modEq_two_pow h1 k with ⟨dab, _, hdab⟩
    rcases exists_sq_modEq_two_pow h2 k with ⟨dac, _, hdac⟩
    rcases exists_sq_modEq_two_pow h3 k with ⟨g, _, hg⟩
    refine ⟨1, 3 * 16, 4 * 16, dab, dac, 5 * 16, g,
      by omega, by omega, by omega, by omega, by norm_num, hdab, hdac, hg⟩
  · have h1 : (1 ^ 2 + (3 * p) ^ 2) ≡ 1 [MOD p] := by
      rw [Nat.ModEq, show 1 ^ 2 + (3 * p) ^ 2 = 1 + p * (9 * p) by ring,
        Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]
    have h2 : (1 ^ 2 + (4 * p) ^ 2) ≡ 1 [MOD p] := by
      rw [Nat.ModEq, show 1 ^ 2 + (4 * p) ^ 2 = 1 + p * (16 * p) by ring,
        Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]
    have h3 : (1 ^ 2 + (3 * p) ^ 2 + (4 * p) ^ 2) ≡ 1 [MOD p] := by
      rw [Nat.ModEq, show 1 ^ 2 + (3 * p) ^ 2 + (4 * p) ^ 2 = 1 + p * (25 * p) by ring,
        Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]
    rcases exists_sq_modEq_odd_prime_pow hp hp2 h1 k with ⟨dab, _, hdab⟩
    rcases exists_sq_modEq_odd_prime_pow hp hp2 h2 k with ⟨dac, _, hdac⟩
    rcases exists_sq_modEq_odd_prime_pow hp hp2 h3 k with ⟨g, _, hg⟩
    refine ⟨1, 3 * p, 4 * p, dab, dac, 5 * p, g,
      by omega, Nat.mul_pos (by omega) hp.pos, Nat.mul_pos (by omega) hp.pos,
      hp.not_dvd_one, by ring, hdab, hdac, hg⟩

end TruthMines.PerfectCuboid
