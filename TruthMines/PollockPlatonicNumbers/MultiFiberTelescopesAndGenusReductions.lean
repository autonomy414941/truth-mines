import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import TruthMines.PollockPlatonicNumbers.QuadraticDescentAndSingleFiberBarriers

/-!
# Three-Smooth Single-Shift Classification, Weight-18 All-Prime Genus Pairs, and Bounded Cutoffs

This module deepens the arithmetic theory of Pollock's 1850 tetrahedral (`5`-summand) and
octahedral (`7`-summand) conjectures along four fronts:

1. **Exact All-Moduli `3`-Smooth Classification of Single-Shift Surjectivity
   (`isSeqSurjectiveMod_tetrahedral_iff_three_smooth`,
   `isSeqSurjectiveMod_octahedral_iff_three_smooth`)**:
   Unlike pure cubes `x^3` (which surject modulo every prime `p ≡ 2 (mod 3)`, enabling single-cube
   micro-prime congruence shifts in Waring's problem), **neither `T_n` nor `O_n` surjects modulo
   any prime `p ≥ 5`**:
   * for `T_n`, `T_0 ≡ T_{p - 1} ≡ 0 (mod p)` forces non-injectivity of the period-`p` residue map;
   * for `O_n`, Cauchy–Davenport pigeonhole on `{u^2}` and `{-2 - 3 y^2}` in `ZMod p` produces a
     chord root `(2 x_0 + y_0)^2 + 3 y_0^2 = -2` of `(2 x^3 + x - (2 y^3 + y)) / (x - y) = 0`, and
     whenever that root lies on the diagonal `x_0 = y_0` (`6 y_0^2 = -1`), flipping `(u_0, y_0)` to
     `(3 y_0, -y_0)` produces the explicit off-diagonal collision `(2 y_0, -y_0)` with
     `2 y_0 - (-y_0) = 3 y_0 ≠ 0`.
   Conversely, explicit `2`-adic and `3`-adic Hensel lifting and coprime-period CRT gluing prove
   surjectivity modulo `2^k * 3^m` for all `k, m : ℕ`, characterizing all single-shift surjective
   moduli `M ≥ 1` for both Pollock sequences as **precisely the `3`-smooth integers**.

2. **Sharp Minimum Weight `18` for `4a`-Compatible `2`-Adically Universal `7`-Octahedral Multi-Fiber
   Ansätze and All-Prime Complementary Universality of `(2, 7, 9)` and `(1, 2, 15)`**:
   * In the three-fiber `7`-octahedral ansatz `O_z + ∑_{i=1}^3 (O(c_i a + b_i) + O(c_i a - b_i))`,
     the base offset `2(O(c_1 a) + O(c_2 a) + O(c_3 a))` is divisible by `4a` for all `a : ℕ` if
     and only if `6 ∣ (c_1 + c_2 + c_3)`.
   * **Sharp weight-`18` lower bound**: **every** positive triple `(c_1, c_2, c_3)` with
     `6 ∣ (c_1 + c_2 + c_3)` and `c_1 + c_2 + c_3 < 18` fails to surject onto `ℤ/16ℤ`.
   * **Exact single-prime complementary universality at weight `18`**:
     * `(2, 7, 9)` (`2(O_{2a} + O_{7a} + O_{9a}) = 4a(360 a^2 + 3)`, automatic nonnegativity on
       `M ≤ 8 a^2`) satisfies `(∀ k, IsTernaryDiagSurjectiveMod 2 7 9 (p ^ k)) ↔ p ≠ 7` across
       **all** primes `p` (obstructed strictly at `21, 35, 42 mod 49`).
     * `(1, 2, 15)` (`2(O_a + O_{2a} + O_{15a}) = 4a(1128 a^2 + 3)`) satisfies
       `(∀ k, IsTernaryDiagSurjectiveMod 1 2 15 (p ^ k)) ↔ p ≠ 5` across **all** primes `p`
       (obstructed strictly at `5, 20 mod 25`).
     Together, `(2, 7, 9)` and `(1, 2, 15)` cover every prime power `p^k` in `ℕ`.

3. **Single-Stage Shift Overflow (`O_{4a - 1} > 8 O_a + 4 a^3`), Two-Stage `(r < 4, z = 4k)`
   Micro-Scale Escape, and Boundary-Collapse (`T_0 = 0`) Five/Six-Tetrahedral Infinite Families**.

4. **Pure-Kernel Exact Six-Octahedral Exception Classification and Five-Tetrahedral /
   Seven-Octahedral Certification Across `N ≤ 600` (Zero `native_decide`)**:
   certifies `IsSumOfTetrahedral 5 N` and `IsSumOfOctahedral 7 N` for all `N ≤ 600` and proves
   `∀ N ≤ 600, IsSumOfOctahedral 6 N ↔ N ∉ {17, 35, 55, 61, 73, 79, 80, 200, 206, 213, 225, 309}`
   (in particular `∀ N ∈ [310, 600], IsSumOfOctahedral 6 N`).
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.PollockPlatonicNumbers

/-! ## Section 1: Exact `3`-Smooth Classification of Single-Shift Surjective Moduli -/

/-- `IsSeqSurjectiveMod f M` means `M ≥ 1` and values `f z` hit every residue class modulo `M`. -/
def IsSeqSurjectiveMod (f : ℕ → ℕ) (M : ℕ) : Prop :=
  1 ≤ M ∧ ∀ Q : ℕ, ∃ z : ℕ, f z % M = Q % M

theorem isSeqSurjectiveMod_one (f : ℕ → ℕ) : IsSeqSurjectiveMod f 1 :=
  ⟨le_rfl, fun _ => ⟨0, by simp [Nat.mod_one]⟩⟩

theorem isSeqSurjectiveMod_of_dvd {f : ℕ → ℕ} {M d : ℕ}
    (hM : IsSeqSurjectiveMod f M) (hd1 : 1 ≤ d) (hdvd : d ∣ M) :
    IsSeqSurjectiveMod f d := by
  refine ⟨hd1, fun Q => ?_⟩
  rcases hM.2 Q with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  have hmod : f z ≡ Q [MOD M] := hz
  exact hmod.of_dvd hdvd

private theorem mod_two_mul_cases {a b P : ℕ} (hP : 0 < P) (h : a % P = b % P) :
    a % (2 * P) = b % (2 * P) ∨ (a + P) % (2 * P) = b % (2 * P) := by
  set r₁ := a % (2 * P)
  set r₂ := b % (2 * P)
  have hr₁ : r₁ < 2 * P := Nat.mod_lt _ (by omega)
  have hr₂ : r₂ < 2 * P := Nat.mod_lt _ (by omega)
  have hm₁ : r₁ % P = a % P := Nat.mod_mul_left_mod a 2 P
  have hm₂ : r₂ % P = b % P := Nat.mod_mul_left_mod b 2 P
  have hd₁ := Nat.div_add_mod r₁ P
  have hd₂ := Nat.div_add_mod r₂ P
  set q₁ := r₁ / P
  set q₂ := r₂ / P
  have hq₁ : q₁ < 2 := (Nat.div_lt_iff_lt_mul hP).mpr (by linarith)
  have hq₂ : q₂ < 2 := (Nat.div_lt_iff_lt_mul hP).mpr (by linarith)
  have hadd : (a + P) % (2 * P) = (r₁ + P) % (2 * P) := by
    dsimp [r₁]; rw [Nat.mod_add_mod]
  have hsplit : r₁ = r₂ ∨ r₁ + P = r₂ ∨ r₁ = r₂ + P := by
    change P * q₁ + r₁ % P = r₁ at hd₁
    change P * q₂ + r₂ % P = r₂ at hd₂
    interval_cases q₁ <;> interval_cases q₂ <;> omega
  rcases hsplit with h0 | h1 | h2
  · exact Or.inl h0
  · exact Or.inr (by rw [hadd, h1, Nat.mod_eq_of_lt hr₂])
  · refine Or.inr ?_
    have hrew : r₁ + P = r₂ + (2 * P) * 1 := by omega
    rw [hadd, hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₂]

private theorem mod_three_mul_cases_one {a b P : ℕ} (hP : 0 < P) (h : a % P = b % P) :
    a % (3 * P) = b % (3 * P) ∨
      (a + P) % (3 * P) = b % (3 * P) ∨
      (a + 2 * P) % (3 * P) = b % (3 * P) := by
  set r₁ := a % (3 * P)
  set r₂ := b % (3 * P)
  have hr₁ : r₁ < 3 * P := Nat.mod_lt _ (by omega)
  have hr₂ : r₂ < 3 * P := Nat.mod_lt _ (by omega)
  have hm₁ : r₁ % P = a % P := Nat.mod_mul_left_mod a 3 P
  have hm₂ : r₂ % P = b % P := Nat.mod_mul_left_mod b 3 P
  have hd₁ := Nat.div_add_mod r₁ P
  have hd₂ := Nat.div_add_mod r₂ P
  set q₁ := r₁ / P
  set q₂ := r₂ / P
  have hq₁ : q₁ < 3 := (Nat.div_lt_iff_lt_mul hP).mpr (by linarith)
  have hq₂ : q₂ < 3 := (Nat.div_lt_iff_lt_mul hP).mpr (by linarith)
  have hadd1 : (a + P) % (3 * P) = (r₁ + P) % (3 * P) := by
    dsimp [r₁]; rw [Nat.mod_add_mod]
  have hadd2 : (a + 2 * P) % (3 * P) = (r₁ + 2 * P) % (3 * P) := by
    dsimp [r₁]; rw [Nat.mod_add_mod]
  have hsplit :
      r₁ = r₂ ∨ r₁ + P = r₂ ∨ r₁ + 2 * P = r₂ ∨ r₁ = r₂ + P ∨ r₁ = r₂ + 2 * P := by
    change P * q₁ + r₁ % P = r₁ at hd₁
    change P * q₂ + r₂ % P = r₂ at hd₂
    interval_cases q₁ <;> interval_cases q₂ <;> omega
  rcases hsplit with h0 | h1 | h2 | h3 | h4
  · exact Or.inl h0
  · exact Or.inr (Or.inl (by rw [hadd1, h1, Nat.mod_eq_of_lt hr₂]))
  · exact Or.inr (Or.inr (by rw [hadd2, h2, Nat.mod_eq_of_lt hr₂]))
  · refine Or.inr (Or.inr ?_)
    have hrew : r₁ + 2 * P = r₂ + (3 * P) * 1 := by omega
    rw [hadd2, hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₂]
  · refine Or.inr (Or.inl ?_)
    have hrew : r₁ + P = r₂ + (3 * P) * 1 := by omega
    rw [hadd1, hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₂]

private theorem mod_three_mul_cases_two {a b P : ℕ} (hP : 0 < P) (h : a % P = b % P) :
    a % (3 * P) = b % (3 * P) ∨
      (a + 2 * P) % (3 * P) = b % (3 * P) ∨
      (a + 4 * P) % (3 * P) = b % (3 * P) := by
  have h4 : (a + 4 * P) % (3 * P) = (a + P) % (3 * P) := by
    have hrew : a + 4 * P = (a + P) + (3 * P) * 1 := by ring
    rw [hrew, Nat.add_mul_mod_self_left]
  rcases mod_three_mul_cases_one hP h with h0 | h1 | h2
  · exact Or.inl h0
  · exact Or.inr (Or.inr (by rw [h4, h1]))
  · exact Or.inr (Or.inl h2)

theorem isSeqSurjectiveMod_octahedral_two_pow :
    ∀ k : ℕ, IsSeqSurjectiveMod octahedralNumber (2 ^ k)
  | 0 => by simpa using isSeqSurjectiveMod_one octahedralNumber
  | 1 => by
      refine ⟨by decide, fun Q => ?_⟩
      rcases Nat.mod_two_eq_zero_or_one Q with h0 | h1
      · exact ⟨0, by simp [h0]⟩
      · exact ⟨1, by norm_num [octahedralNumber, h1]⟩
  | m + 2 => by
      refine ⟨Nat.one_le_pow (m + 2) 2 (by decide), fun Q => ?_⟩
      rcases (isSeqSurjectiveMod_octahedral_two_pow (m + 1)).2 Q with ⟨z, hz⟩
      set P := 2 ^ (m + 1)
      have hP_pos : 0 < P := by positivity
      have hP2 : 2 ^ (m + 2) = 2 * P := by simp [P, pow_succ, Nat.mul_comm]
      rw [hP2]
      have hle : octahedralNumber z ≤ octahedralNumber (z + P) :=
        octahedralNumber_mono (Nat.le_add_right _ _)
      have hstep : (octahedralNumber (z + P) - octahedralNumber z) % (2 * P) = P := by
        have h3a := three_mul_octahedralNumber (z + P)
        have h3b := three_mul_octahedralNumber z
        set D := octahedralNumber (z + P) - octahedralNumber z
        have h3diff : 3 * D = P * (1 + 2 * P * (3 * z + P) + 6 * z ^ 2) := by
          have hmul : 3 * D = 3 * octahedralNumber (z + P) - 3 * octahedralNumber z :=
            Nat.mul_sub 3 _ _
          rw [hmul, h3a, h3b]
          have hpoly : (z + P) * (2 * (z + P) ^ 2 + 1) =
              z * (2 * z ^ 2 + 1) + P * (1 + 2 * P * (3 * z + P) + 6 * z ^ 2) := by ring
          rw [hpoly, Nat.add_sub_cancel_left]
        have hD_dvd : P ∣ D := by
          have hcop : Nat.Coprime P 3 :=
            Nat.Coprime.pow_left (m + 1) (by decide : Nat.Coprime 2 3)
          refine hcop.dvd_of_dvd_mul_left ?_
          rw [h3diff]
          exact dvd_mul_right P _
        rcases hD_dvd with ⟨q, hDq⟩
        have hq_odd : q % 2 = 1 := by
          have hcancel : 3 * q = 1 + 2 * P * (3 * z + P) + 6 * z ^ 2 := by
            apply Nat.eq_of_mul_eq_mul_left hP_pos
            calc
              P * (3 * q) = 3 * (P * q) := by ring
              _ = 3 * D := by rw [← hDq]
              _ = P * (1 + 2 * P * (3 * z + P) + 6 * z ^ 2) := h3diff
          have hrhs : 1 + 2 * P * (3 * z + P) + 6 * z ^ 2 =
              1 + 2 * (P * (3 * z + P) + 3 * z ^ 2) := by ring
          rw [hrhs] at hcancel
          omega
        rw [hDq]
        have hq_decomp : q = 2 * (q / 2) + 1 := by omega
        rw [hq_decomp]
        have hrew : P * (2 * (q / 2) + 1) = P + (2 * P) * (q / 2) := by ring
        rw [hrew, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      rcases mod_two_mul_cases hP_pos hz with hsame | hshift
      · exact ⟨z, hsame⟩
      · refine ⟨z + P, ?_⟩
        have hdecomp : octahedralNumber (z + P) =
            octahedralNumber z + (octahedralNumber (z + P) - octahedralNumber z) := by omega
        rw [hdecomp, Nat.add_mod, hstep, Nat.mod_add_mod, hshift]

theorem isSeqSurjectiveMod_tetrahedral_two_pow_odd :
    ∀ k : ℕ, 1 ≤ k → ∀ Q : ℕ, ∃ z : ℕ, z % 2 = 1 ∧ tetrahedralNumber z % 2 ^ k = Q % 2 ^ k
  | 0, hk, _ => by omega
  | 1, _, Q => by
      rcases Nat.mod_two_eq_zero_or_one Q with h0 | h1
      · exact ⟨3, by decide, by norm_num [tetrahedralNumber, h0]⟩
      · exact ⟨1, by decide, by norm_num [tetrahedralNumber, h1]⟩
  | m + 2, _, Q => by
      rcases isSeqSurjectiveMod_tetrahedral_two_pow_odd (m + 1) (by omega) Q with ⟨z, hz_odd, hz⟩
      set P := 2 ^ (m + 1)
      have hP_pos : 0 < P := by positivity
      have hP2 : 2 ^ (m + 2) = 2 * P := by simp [P, pow_succ, Nat.mul_comm]
      have hle : tetrahedralNumber z ≤ tetrahedralNumber (z + 2 * P) :=
        tetrahedralNumber_mono (Nat.le_add_right _ _)
      have hstep : (tetrahedralNumber (z + 2 * P) - tetrahedralNumber z) % (2 * P) = P := by
        set D := tetrahedralNumber (z + 2 * P) - tetrahedralNumber z
        have h6a := six_mul_tetrahedralNumber (z + 2 * P)
        have h6b := six_mul_tetrahedralNumber z
        rcases (by exact ⟨z / 2, by omega⟩ : ∃ u : ℕ, z = 2 * u + 1) with ⟨u, hzu⟩
        have h6diff : 6 * D = (2 * P) * (12 * u ^ 2 + 24 * u + 11 +
            6 * P * (2 * u + 2) + 4 * P ^ 2) := by
          have hmul : 6 * D = 6 * tetrahedralNumber (z + 2 * P) - 6 * tetrahedralNumber z :=
            Nat.mul_sub 6 _ _
          rw [hmul, h6a, h6b, hzu]
          have hpoly : (2 * u + 1 + 2 * P) * (2 * u + 1 + 2 * P + 1) *
              (2 * u + 1 + 2 * P + 2) =
              (2 * u + 1) * (2 * u + 1 + 1) * (2 * u + 1 + 2) +
                (2 * P) * (12 * u ^ 2 + 24 * u + 11 + 6 * P * (2 * u + 2) + 4 * P ^ 2) := by ring
          rw [hpoly, Nat.add_sub_cancel_left]
        have h3diff : 3 * D = P * (12 * u ^ 2 + 24 * u + 11 +
            6 * P * (2 * u + 2) + 4 * P ^ 2) := by
          have h2x : 2 * (3 * D) =
              2 * (P * (12 * u ^ 2 + 24 * u + 11 + 6 * P * (2 * u + 2) + 4 * P ^ 2)) := by
            linarith
          omega
        have hD_dvd : P ∣ D := by
          have hcop : Nat.Coprime P 3 :=
            Nat.Coprime.pow_left (m + 1) (by decide : Nat.Coprime 2 3)
          refine hcop.dvd_of_dvd_mul_left ?_
          rw [h3diff]
          exact dvd_mul_right P _
        rcases hD_dvd with ⟨q, hDq⟩
        have hq_odd : q % 2 = 1 := by
          have hcancel : 3 * q = 12 * u ^ 2 + 24 * u + 11 + 6 * P * (2 * u + 2) + 4 * P ^ 2 := by
            apply Nat.eq_of_mul_eq_mul_left hP_pos
            calc
              P * (3 * q) = 3 * (P * q) := by ring
              _ = 3 * D := by rw [← hDq]
              _ = P * (12 * u ^ 2 + 24 * u + 11 + 6 * P * (2 * u + 2) + 4 * P ^ 2) := h3diff
          have hrhs : 12 * u ^ 2 + 24 * u + 11 + 6 * P * (2 * u + 2) + 4 * P ^ 2 =
              1 + 2 * (6 * u ^ 2 + 12 * u + 5 + 3 * P * (2 * u + 2) + 2 * P ^ 2) := by ring
          rw [hrhs] at hcancel
          omega
        rw [hDq]
        have hq_decomp : q = 2 * (q / 2) + 1 := by omega
        rw [hq_decomp]
        have hrew : P * (2 * (q / 2) + 1) = P + (2 * P) * (q / 2) := by ring
        rw [hrew, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hP2]
      rcases mod_two_mul_cases hP_pos hz with hsame | hshift
      · exact ⟨z, hz_odd, hsame⟩
      · refine ⟨z + 2 * P, by omega, ?_⟩
        have hdecomp : tetrahedralNumber (z + 2 * P) =
            tetrahedralNumber z + (tetrahedralNumber (z + 2 * P) - tetrahedralNumber z) := by omega
        rw [hdecomp, Nat.add_mod, hstep, Nat.mod_add_mod, hshift]

theorem isSeqSurjectiveMod_tetrahedral_two_pow (k : ℕ) :
    IsSeqSurjectiveMod tetrahedralNumber (2 ^ k) := by
  rcases k with _ | m
  · simpa using isSeqSurjectiveMod_one tetrahedralNumber
  · refine ⟨Nat.one_le_pow (m + 1) 2 (by decide), fun Q => ?_⟩
    rcases isSeqSurjectiveMod_tetrahedral_two_pow_odd (m + 1) (by omega) Q with ⟨z, _, hz⟩
    exact ⟨z, hz⟩

theorem isSeqSurjectiveMod_octahedral_three_pow :
    ∀ k : ℕ, IsSeqSurjectiveMod octahedralNumber (3 ^ k)
  | 0 => by simpa using isSeqSurjectiveMod_one octahedralNumber
  | 1 => by
      refine ⟨by decide, fun Q => ?_⟩
      set r := Q % 3
      have hr : r < 3 := Nat.mod_lt _ (by decide)
      change ∃ z : ℕ, octahedralNumber z % 3 = r
      interval_cases r
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨4, by decide⟩
  | m + 2 => by
      refine ⟨Nat.one_le_pow (m + 2) 3 (by decide), fun Q => ?_⟩
      rcases (isSeqSurjectiveMod_octahedral_three_pow (m + 1)).2 Q with ⟨z, hz⟩
      set P := 3 ^ (m + 1)
      have hP_pos : 0 < P := by positivity
      have hP3 : 3 ^ (m + 2) = 3 * P := by simp [P, pow_succ, Nat.mul_comm]
      rw [hP3]
      have hshift : ∀ w : ℕ, octahedralNumber (w + 3 * P) % (3 * P) =
          (octahedralNumber w + P) % (3 * P) := by
        intro w
        have h3a := three_mul_octahedralNumber (w + 3 * P)
        have h3b := three_mul_octahedralNumber w
        have h3eq : 3 * octahedralNumber (w + 3 * P) =
            3 * (octahedralNumber w + P + (3 * P) * (2 * w ^ 2 + 6 * w * P + 6 * P ^ 2)) := by
          have hpoly : (w + 3 * P) * (2 * (w + 3 * P) ^ 2 + 1) =
              w * (2 * w ^ 2 + 1) +
                3 * (P + (3 * P) * (2 * w ^ 2 + 6 * w * P + 6 * P ^ 2)) := by ring
          calc
            3 * octahedralNumber (w + 3 * P)
                = (w + 3 * P) * (2 * (w + 3 * P) ^ 2 + 1) := h3a
            _ = w * (2 * w ^ 2 + 1) +
                  3 * (P + (3 * P) * (2 * w ^ 2 + 6 * w * P + 6 * P ^ 2)) := hpoly
            _ = 3 * octahedralNumber w +
                  3 * (P + (3 * P) * (2 * w ^ 2 + 6 * w * P + 6 * P ^ 2)) := by rw [← h3b]
            _ = 3 * (octahedralNumber w + P +
                  (3 * P) * (2 * w ^ 2 + 6 * w * P + 6 * P ^ 2)) := by ring
        have heq : octahedralNumber (w + 3 * P) =
            (octahedralNumber w + P) + (3 * P) * (2 * w ^ 2 + 6 * w * P + 6 * P ^ 2) := by omega
        rw [heq, Nat.add_mul_mod_self_left]
      rcases mod_three_mul_cases_one hP_pos hz with h0 | h1 | h2
      · exact ⟨z, h0⟩
      · exact ⟨z + 3 * P, by rw [hshift z, h1]⟩
      · refine ⟨(z + 3 * P) + 3 * P, ?_⟩
        rw [hshift (z + 3 * P), Nat.add_mod (octahedralNumber (z + 3 * P)),
            hshift z, ← Nat.add_mod]
        simpa [Nat.add_assoc, Nat.two_mul] using h2

theorem isSeqSurjectiveMod_tetrahedral_three_pow :
    ∀ k : ℕ, IsSeqSurjectiveMod tetrahedralNumber (3 ^ k)
  | 0 => by simpa using isSeqSurjectiveMod_one tetrahedralNumber
  | 1 => by
      refine ⟨by decide, fun Q => ?_⟩
      set r := Q % 3
      have hr : r < 3 := Nat.mod_lt _ (by decide)
      change ∃ z : ℕ, tetrahedralNumber z % 3 = r
      interval_cases r
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨4, by decide⟩
  | m + 2 => by
      refine ⟨Nat.one_le_pow (m + 2) 3 (by decide), fun Q => ?_⟩
      rcases (isSeqSurjectiveMod_tetrahedral_three_pow (m + 1)).2 Q with ⟨z, hz⟩
      set P := 3 ^ (m + 1)
      have hP_pos : 0 < P := by positivity
      have hP3 : 3 ^ (m + 2) = 3 * P := by simp [P, pow_succ, Nat.mul_comm]
      rw [hP3]
      have hshift : ∀ w : ℕ, tetrahedralNumber (w + 6 * P) % (3 * P) =
          (tetrahedralNumber w + 2 * P) % (3 * P) := by
        intro w
        have h6a := six_mul_tetrahedralNumber (w + 6 * P)
        have h6b := six_mul_tetrahedralNumber w
        have h6eq : 6 * tetrahedralNumber (w + 6 * P) =
            6 * (tetrahedralNumber w + 2 * P +
              (3 * P) * (w ^ 2 + 2 * w + 6 * P * w + 6 * P + 12 * P ^ 2)) := by
          have hpoly : (w + 6 * P) * (w + 6 * P + 1) * (w + 6 * P + 2) =
              w * (w + 1) * (w + 2) +
                6 * (2 * P + (3 * P) * (w ^ 2 + 2 * w + 6 * P * w + 6 * P + 12 * P ^ 2)) := by
            ring
          calc
            6 * tetrahedralNumber (w + 6 * P)
                = (w + 6 * P) * (w + 6 * P + 1) * (w + 6 * P + 2) := h6a
            _ = w * (w + 1) * (w + 2) +
                  6 * (2 * P + (3 * P) * (w ^ 2 + 2 * w + 6 * P * w + 6 * P + 12 * P ^ 2)) := hpoly
            _ = 6 * tetrahedralNumber w +
                  6 * (2 * P + (3 * P) * (w ^ 2 + 2 * w + 6 * P * w + 6 * P + 12 * P ^ 2)) := by
                rw [← h6b]
            _ = 6 * (tetrahedralNumber w + 2 * P +
                  (3 * P) * (w ^ 2 + 2 * w + 6 * P * w + 6 * P + 12 * P ^ 2)) := by ring
        have heq : tetrahedralNumber (w + 6 * P) =
            (tetrahedralNumber w + 2 * P) +
              (3 * P) * (w ^ 2 + 2 * w + 6 * P * w + 6 * P + 12 * P ^ 2) := by omega
        rw [heq, Nat.add_mul_mod_self_left]
      rcases mod_three_mul_cases_two hP_pos hz with h0 | h1 | h2
      · exact ⟨z, h0⟩
      · exact ⟨z + 6 * P, by rw [hshift z, h1]⟩
      · refine ⟨(z + 6 * P) + 6 * P, ?_⟩
        rw [hshift (z + 6 * P), Nat.add_mod (tetrahedralNumber (z + 6 * P)),
            hshift z, ← Nat.add_mod]
        have h4 : tetrahedralNumber z + 2 * P + 2 * P = tetrahedralNumber z + 4 * P := by ring
        rw [h4, h2]

private theorem modEq_mul_of_coprime {a b M₁ M₂ : ℕ}
    (hcop : Nat.Coprime M₁ M₂) (h1 : a ≡ b [MOD M₁]) (h2 : a ≡ b [MOD M₂]) :
    a ≡ b [MOD M₁ * M₂] := by
  rcases le_total a b with hle | hle
  · rw [Nat.modEq_iff_dvd'] at h1 h2 ⊢
    · exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
    · exact hle
    · exact hle
    · exact hle
  · symm
    have h1' : b ≡ a [MOD M₁] := h1.symm
    have h2' : b ≡ a [MOD M₂] := h2.symm
    rw [Nat.modEq_iff_dvd'] at h1' h2' ⊢
    · exact hcop.mul_dvd_of_dvd_of_dvd h1' h2'
    · exact hle
    · exact hle
    · exact hle

private theorem octahedralNumber_periodic_two_pow (k z q : ℕ) :
    octahedralNumber (z + q * 2 ^ k) % 2 ^ k = octahedralNumber z % 2 ^ k := by
  set M := 2 ^ k
  have hle : octahedralNumber z ≤ octahedralNumber (z + q * M) :=
    octahedralNumber_mono (Nat.le_add_right _ _)
  have h3a := three_mul_octahedralNumber (z + q * M)
  have h3b := three_mul_octahedralNumber z
  have h3diff : 3 * (octahedralNumber (z + q * M) - octahedralNumber z) =
      M * (q * (6 * z ^ 2 + 6 * z * q * M + 2 * q ^ 2 * M ^ 2 + 1)) := by
    rw [Nat.mul_sub, h3a, h3b]
    have hpoly : (z + q * M) * (2 * (z + q * M) ^ 2 + 1) =
        z * (2 * z ^ 2 + 1) +
          M * (q * (6 * z ^ 2 + 6 * z * q * M + 2 * q ^ 2 * M ^ 2 + 1)) := by ring
    rw [hpoly, Nat.add_sub_cancel_left]
  have hcop : Nat.Coprime M 3 := Nat.Coprime.pow_left k (by decide : Nat.Coprime 2 3)
  have hdvd : M ∣ octahedralNumber (z + q * M) - octahedralNumber z := by
    refine hcop.dvd_of_dvd_mul_left ?_
    rw [h3diff]
    exact dvd_mul_right M _
  rcases hdvd with ⟨t, ht⟩
  have heq : octahedralNumber (z + q * M) = octahedralNumber z + M * t := by omega
  rw [heq, Nat.add_mul_mod_self_left]

private theorem octahedralNumber_periodic_three_pow (m z q : ℕ) :
    octahedralNumber (z + q * 3 ^ (m + 1)) % 3 ^ m = octahedralNumber z % 3 ^ m := by
  set M := 3 ^ m
  have h3a := three_mul_octahedralNumber (z + q * (3 * M))
  have h3b := three_mul_octahedralNumber z
  have h3eq : 3 * octahedralNumber (z + q * (3 * M)) =
      3 * (octahedralNumber z +
        M * (q * (6 * z ^ 2 + 18 * z * q * M + 18 * q ^ 2 * M ^ 2 + 1))) := by
    have hpoly : (z + q * (3 * M)) * (2 * (z + q * (3 * M)) ^ 2 + 1) =
        z * (2 * z ^ 2 + 1) +
          3 * (M * (q * (6 * z ^ 2 + 18 * z * q * M + 18 * q ^ 2 * M ^ 2 + 1))) := by ring
    calc
      3 * octahedralNumber (z + q * (3 * M))
          = (z + q * (3 * M)) * (2 * (z + q * (3 * M)) ^ 2 + 1) := h3a
      _ = z * (2 * z ^ 2 + 1) +
            3 * (M * (q * (6 * z ^ 2 + 18 * z * q * M + 18 * q ^ 2 * M ^ 2 + 1))) := hpoly
      _ = 3 * (octahedralNumber z +
            M * (q * (6 * z ^ 2 + 18 * z * q * M + 18 * q ^ 2 * M ^ 2 + 1))) := by
          rw [← h3b]; ring
  have heq : octahedralNumber (z + q * (3 * M)) =
      octahedralNumber z + M * (q * (6 * z ^ 2 + 18 * z * q * M + 18 * q ^ 2 * M ^ 2 + 1)) := by
    omega
  have hpow : 3 ^ (m + 1) = 3 * M := by simp [M, pow_succ, Nat.mul_comm]
  rw [hpow, heq, Nat.add_mul_mod_self_left]

private theorem tetrahedralNumber_periodic_two_pow (k z q : ℕ) :
    tetrahedralNumber (z + q * 2 ^ (k + 1)) % 2 ^ k = tetrahedralNumber z % 2 ^ k := by
  set M := 2 ^ k
  have hle : tetrahedralNumber z ≤ tetrahedralNumber (z + q * (2 * M)) :=
    tetrahedralNumber_mono (Nat.le_add_right _ _)
  have h6a := six_mul_tetrahedralNumber (z + q * (2 * M))
  have h6b := six_mul_tetrahedralNumber z
  have h6diff : 6 * (tetrahedralNumber (z + q * (2 * M)) - tetrahedralNumber z) =
      (2 * M) * (q * (3 * z ^ 2 + 6 * z + 2 + 6 * q * M * z + 6 * q * M + 4 * q ^ 2 * M ^ 2)) := by
    rw [Nat.mul_sub, h6a, h6b]
    have hpoly : (z + q * (2 * M)) * (z + q * (2 * M) + 1) * (z + q * (2 * M) + 2) =
        z * (z + 1) * (z + 2) +
          (2 * M) * (q * (3 * z ^ 2 + 6 * z + 2 +
            6 * q * M * z + 6 * q * M + 4 * q ^ 2 * M ^ 2)) := by ring
    rw [hpoly, Nat.add_sub_cancel_left]
  have h3diff : 3 * (tetrahedralNumber (z + q * (2 * M)) - tetrahedralNumber z) =
      M * (q * (3 * z ^ 2 + 6 * z + 2 + 6 * q * M * z + 6 * q * M + 4 * q ^ 2 * M ^ 2)) := by
    have h2x : 2 * (3 * (tetrahedralNumber (z + q * (2 * M)) - tetrahedralNumber z)) =
        2 * (M * (q * (3 * z ^ 2 + 6 * z + 2 +
          6 * q * M * z + 6 * q * M + 4 * q ^ 2 * M ^ 2))) := by linarith
    omega
  have hcop : Nat.Coprime M 3 := Nat.Coprime.pow_left k (by decide : Nat.Coprime 2 3)
  have hdvd : M ∣ tetrahedralNumber (z + q * (2 * M)) - tetrahedralNumber z := by
    refine hcop.dvd_of_dvd_mul_left ?_
    rw [h3diff]
    exact dvd_mul_right M _
  rcases hdvd with ⟨t, ht⟩
  have hpow : 2 ^ (k + 1) = 2 * M := by simp [M, pow_succ, Nat.mul_comm]
  have heq : tetrahedralNumber (z + q * (2 * M)) = tetrahedralNumber z + M * t := by omega
  rw [hpow, heq, Nat.add_mul_mod_self_left]

private theorem tetrahedralNumber_periodic_three_pow (m z q : ℕ) :
    tetrahedralNumber (z + q * 3 ^ (m + 1)) % 3 ^ m = tetrahedralNumber z % 3 ^ m := by
  set M := 3 ^ m
  have hle : tetrahedralNumber z ≤ tetrahedralNumber (z + q * (3 * M)) :=
    tetrahedralNumber_mono (Nat.le_add_right _ _)
  have h6a := six_mul_tetrahedralNumber (z + q * (3 * M))
  have h6b := six_mul_tetrahedralNumber z
  have h6diff : 6 * (tetrahedralNumber (z + q * (3 * M)) - tetrahedralNumber z) =
      (3 * M) * (q * (3 * z ^ 2 + 6 * z + 2 + 9 * q * M * z + 9 * q * M + 9 * q ^ 2 * M ^ 2)) := by
    rw [Nat.mul_sub, h6a, h6b]
    have hpoly : (z + q * (3 * M)) * (z + q * (3 * M) + 1) * (z + q * (3 * M) + 2) =
        z * (z + 1) * (z + 2) +
          (3 * M) * (q * (3 * z ^ 2 + 6 * z + 2 +
            9 * q * M * z + 9 * q * M + 9 * q ^ 2 * M ^ 2)) := by ring
    rw [hpoly, Nat.add_sub_cancel_left]
  have h2diff : 2 * (tetrahedralNumber (z + q * (3 * M)) - tetrahedralNumber z) =
      M * (q * (3 * z ^ 2 + 6 * z + 2 + 9 * q * M * z + 9 * q * M + 9 * q ^ 2 * M ^ 2)) := by
    have h3x : 3 * (2 * (tetrahedralNumber (z + q * (3 * M)) - tetrahedralNumber z)) =
        3 * (M * (q * (3 * z ^ 2 + 6 * z + 2 +
          9 * q * M * z + 9 * q * M + 9 * q ^ 2 * M ^ 2))) := by linarith
    omega
  have hcop : Nat.Coprime M 2 := Nat.Coprime.pow_left m (by decide : Nat.Coprime 3 2)
  have hdvd : M ∣ tetrahedralNumber (z + q * (3 * M)) - tetrahedralNumber z := by
    refine hcop.dvd_of_dvd_mul_left ?_
    rw [h2diff]
    exact dvd_mul_right M _
  rcases hdvd with ⟨t, ht⟩
  have hpow : 3 ^ (m + 1) = 3 * M := by simp [M, pow_succ, Nat.mul_comm]
  have heq : tetrahedralNumber (z + q * (3 * M)) = tetrahedralNumber z + M * t := by omega
  rw [hpow, heq, Nat.add_mul_mod_self_left]

private theorem mod_eq_of_periodic {f : ℕ → ℕ} {P M u v : ℕ}
    (hper : ∀ z q : ℕ, f (z + q * P) % M = f z % M) (huv : u ≡ v [MOD P]) :
    f u % M = f v % M := by
  have hu : u = u % P + (u / P) * P := by
    have h := Nat.div_add_mod u P; linarith
  have hv : v = v % P + (v / P) * P := by
    have h := Nat.div_add_mod v P; linarith
  have hrem : u % P = v % P := huv
  calc
    f u % M = f (u % P + (u / P) * P) % M := by rw [← hu]
    _ = f (u % P) % M := hper (u % P) (u / P)
    _ = f (v % P) % M := by rw [hrem]
    _ = f (v % P + (v / P) * P) % M := (hper (v % P) (v / P)).symm
    _ = f v % M := by rw [← hv]

theorem isSeqSurjectiveMod_octahedral_two_pow_mul_three_pow (k m : ℕ) :
    IsSeqSurjectiveMod octahedralNumber (2 ^ k * 3 ^ m) := by
  refine ⟨Nat.mul_pos (by positivity) (by positivity), fun Q => ?_⟩
  rcases (isSeqSurjectiveMod_octahedral_two_pow k).2 Q with ⟨z₁, hz₁⟩
  rcases (isSeqSurjectiveMod_octahedral_three_pow m).2 Q with ⟨z₂, hz₂⟩
  have hcopP : Nat.Coprime (2 ^ k) (3 ^ (m + 1)) :=
    Nat.Coprime.pow k (m + 1) (by decide : Nat.Coprime 2 3)
  let c := Nat.chineseRemainder hcopP z₁ z₂
  refine ⟨c.val, ?_⟩
  have hc1 : octahedralNumber c.val % 2 ^ k = Q % 2 ^ k := by
    rw [mod_eq_of_periodic (octahedralNumber_periodic_two_pow k) c.property.1, hz₁]
  have hc2 : octahedralNumber c.val % 3 ^ m = Q % 3 ^ m := by
    rw [mod_eq_of_periodic (octahedralNumber_periodic_three_pow m) c.property.2, hz₂]
  have hcopM : Nat.Coprime (2 ^ k) (3 ^ m) :=
    Nat.Coprime.pow k m (by decide : Nat.Coprime 2 3)
  exact modEq_mul_of_coprime hcopM hc1 hc2

theorem isSeqSurjectiveMod_tetrahedral_two_pow_mul_three_pow (k m : ℕ) :
    IsSeqSurjectiveMod tetrahedralNumber (2 ^ k * 3 ^ m) := by
  refine ⟨Nat.mul_pos (by positivity) (by positivity), fun Q => ?_⟩
  rcases (isSeqSurjectiveMod_tetrahedral_two_pow k).2 Q with ⟨z₁, hz₁⟩
  rcases (isSeqSurjectiveMod_tetrahedral_three_pow m).2 Q with ⟨z₂, hz₂⟩
  have hcopP : Nat.Coprime (2 ^ (k + 1)) (3 ^ (m + 1)) :=
    Nat.Coprime.pow (k + 1) (m + 1) (by decide : Nat.Coprime 2 3)
  let c := Nat.chineseRemainder hcopP z₁ z₂
  refine ⟨c.val, ?_⟩
  have hc1 : tetrahedralNumber c.val % 2 ^ k = Q % 2 ^ k := by
    rw [mod_eq_of_periodic (tetrahedralNumber_periodic_two_pow k) c.property.1, hz₁]
  have hc2 : tetrahedralNumber c.val % 3 ^ m = Q % 3 ^ m := by
    rw [mod_eq_of_periodic (tetrahedralNumber_periodic_three_pow m) c.property.2, hz₂]
  have hcopM : Nat.Coprime (2 ^ k) (3 ^ m) :=
    Nat.Coprime.pow k m (by decide : Nat.Coprime 2 3)
  exact modEq_mul_of_coprime hcopM hc1 hc2

theorem eq_two_pow_mul_three_pow_of_three_smooth :
    ∀ M : ℕ, 1 ≤ M → (∀ p : ℕ, p.Prime → p ∣ M → p = 2 ∨ p = 3) →
      ∃ k m : ℕ, M = 2 ^ k * 3 ^ m := by
  intro M
  refine Nat.strongRecOn M fun n ih hn1 hsmooth => ?_
  rcases eq_or_lt_of_le hn1 with rfl | hgt
  · exact ⟨0, 0, by simp⟩
  · set p := n.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ n := Nat.minFac_dvd n
    have hp_two_gt : 1 < p := hp_prime.one_lt
    rcases hp_dvd with ⟨n', hn'⟩
    have hn'1 : 1 ≤ n' := by
      rcases Nat.eq_zero_or_pos n' with rfl | hpos
      · simp at hn'; omega
      · exact hpos
    have hn'_lt : n' < n := by
      calc
        n' = 1 * n' := by ring
        _ < p * n' := Nat.mul_lt_mul_of_pos_right hp_two_gt hn'1
        _ = n := hn'.symm
    have hsmooth' : ∀ q : ℕ, q.Prime → q ∣ n' → q = 2 ∨ q = 3 := by
      intro q hq hqd
      exact hsmooth q hq (dvd_trans hqd ⟨p, by rw [hn', Nat.mul_comm]⟩)
    rcases ih n' hn'_lt hn'1 hsmooth' with ⟨k, m, hkm⟩
    rcases hsmooth p hp_prime (Nat.minFac_dvd n) with hp2 | hp3
    · refine ⟨k + 1, m, ?_⟩
      rw [hn', hp2, hkm, pow_succ']
      ring
    · refine ⟨k, m + 1, ?_⟩
      rw [hn', hp3, hkm, pow_succ']
      ring

theorem not_isSeqSurjectiveMod_of_periodic_collision {f : ℕ → ℕ} {p x y : ℕ}
    (hp : 2 ≤ p)
    (hper : ∀ z : ℕ, f z % p = f (z % p) % p)
    (hx : x < p) (hy : y < p) (hxy : x ≠ y)
    (hcoll : f x % p = f y % p) :
    ¬ IsSeqSurjectiveMod f p := by
  intro hsurj
  let g : Fin p → Fin p := fun i => ⟨f i.val % p, Nat.mod_lt _ (by omega)⟩
  have hgsurj : Function.Surjective g := by
    intro r
    rcases hsurj.2 r.val with ⟨z, hz⟩
    refine ⟨⟨z % p, Nat.mod_lt _ (by omega)⟩, ?_⟩
    apply Fin.ext
    dsimp [g]
    rw [← hper z, hz, Nat.mod_eq_of_lt r.isLt]
  have hginj : Function.Injective g := Finite.injective_iff_surjective.mpr hgsurj
  have heq : g ⟨x, hx⟩ = g ⟨y, hy⟩ := by
    apply Fin.ext
    exact hcoll
  have hfin_eq := hginj heq
  exact hxy (congrArg Fin.val hfin_eq)

/-- **Universal Prime Non-Surjectivity of Tetrahedral Numbers (`p ≥ 5`)**:
For every prime `p ≥ 5`, `T_0 ≡ T_{p - 1} ≡ 0 (mod p)` with `0 ≠ p - 1 < p`, so `z ↦ T_z mod p`
cannot be surjective. -/
theorem not_isSeqSurjectiveMod_tetrahedral_of_prime_ge_five {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ IsSeqSurjectiveMod tetrahedralNumber p := by
  have hcop6 : Nat.Coprime 6 p := by
    have hcop2 : Nat.Coprime 2 p :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd => by
        rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | h2 <;> omega
    have hcop3 : Nat.Coprime 3 p :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun hd => by
        rcases hp.eq_one_or_self_of_dvd 3 hd with h1 | h2 <;> omega
    exact hcop2.mul_left hcop3
  have hper : ∀ z : ℕ, tetrahedralNumber z % p = tetrahedralNumber (z % p) % p := by
    intro z
    set r := z % p
    set q := z / p
    have hz : z = r + q * p := by
      have h := Nat.div_add_mod z p; dsimp [r, q]; linarith
    have hle : tetrahedralNumber r ≤ tetrahedralNumber (r + q * p) :=
      tetrahedralNumber_mono (Nat.le_add_right _ _)
    have h6a := six_mul_tetrahedralNumber (r + q * p)
    have h6b := six_mul_tetrahedralNumber r
    have h6diff : 6 * (tetrahedralNumber (r + q * p) - tetrahedralNumber r) =
        p * (q * (3 * r ^ 2 + 6 * r + 2 + 3 * q * p * r + 3 * q * p + q ^ 2 * p ^ 2)) := by
      rw [Nat.mul_sub, h6a, h6b]
      have hpoly : (r + q * p) * (r + q * p + 1) * (r + q * p + 2) =
          r * (r + 1) * (r + 2) +
            p * (q * (3 * r ^ 2 + 6 * r + 2 + 3 * q * p * r + 3 * q * p + q ^ 2 * p ^ 2)) := by
        ring
      rw [hpoly, Nat.add_sub_cancel_left]
    have hdvd : p ∣ tetrahedralNumber (r + q * p) - tetrahedralNumber r := by
      refine hcop6.symm.dvd_of_dvd_mul_left ?_
      rw [h6diff]
      exact dvd_mul_right p _
    rcases hdvd with ⟨t, ht⟩
    have heq : tetrahedralNumber z = tetrahedralNumber r + p * t := by rw [hz]; omega
    rw [heq, Nat.add_mul_mod_self_left]
  refine not_isSeqSurjectiveMod_of_periodic_collision (x := 0) (y := p - 1)
    (by omega) hper (by omega) (by omega) (by omega) ?_
  have h6 : 6 * tetrahedralNumber (p - 1) = p * ((p - 1) * (p + 1)) := by
    have h := six_mul_tetrahedralNumber (p - 1)
    have hp1 : p - 1 + 1 = p := by omega
    have hp2 : p - 1 + 2 = p + 1 := by omega
    rw [hp1, hp2] at h
    linarith
  have hdvd : p ∣ tetrahedralNumber (p - 1) :=
    hcop6.symm.dvd_of_dvd_mul_left ⟨(p - 1) * (p + 1), h6⟩
  simp [Nat.mod_eq_zero_of_dvd hdvd]

/-- **Cauchy–Davenport Squared-Set Cardinality Bound in `ZMod p`**:
For every odd prime `p`, the set of squares `S = {u^2 : u ∈ ZMod p}` satisfies `p + 1 ≤ 2 * S.card`. -/
theorem zmod_squares_two_mul_card_ge {p : ℕ} [Fact p.Prime] :
    p + 1 ≤ 2 * (Finset.univ.image (fun u : ZMod p => u ^ 2)).card := by
  classical
  have hp_prime : p.Prime := Fact.out
  set S : Finset (ZMod p) := Finset.univ.image (fun u : ZMod p => u ^ 2)
  have h0_mem : (0 : ZMod p) ∈ S :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by ring⟩
  have hS_card : (S.erase 0).card + 1 = S.card := Finset.card_erase_add_one h0_mem
  let pair : ZMod p → Finset (ZMod p) := fun s =>
    if hs : ∃ u : ZMod p, u ^ 2 = s then {Classical.choose hs, -Classical.choose hs} else ∅
  have hpair_card : ∀ s ∈ S.erase 0, (pair s).card ≤ 2 := by
    intro s _
    dsimp [pair]
    split_ifs with hs
    · exact le_trans (Finset.card_insert_le _ _) (by simp)
    · simp
  have hsub : (Finset.univ.erase (0 : ZMod p)) ⊆ (S.erase 0).biUnion pair := by
    intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    have hu2_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
    have hu2_mem : u ^ 2 ∈ S.erase 0 :=
      Finset.mem_erase.mpr ⟨hu2_ne, Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩
    refine Finset.mem_biUnion.mpr ⟨u ^ 2, hu2_mem, ?_⟩
    have hex : ∃ v : ZMod p, v ^ 2 = u ^ 2 := ⟨u, rfl⟩
    dsimp [pair]
    simp only [hex, ↓reduceDIte]
    set v := Classical.choose hex
    have hv : v ^ 2 = u ^ 2 := Classical.choose_spec hex
    have hfac : (u - v) * (u + v) = 0 := by
      calc
        (u - v) * (u + v) = u ^ 2 - v ^ 2 := by ring
        _ = 0 := by rw [hv, sub_self]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
    · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
      exact eq_neg_of_add_eq_zero_left h2
  have huniv_erase : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hbi : ((S.erase 0).biUnion pair).card ≤ (S.erase 0).card * 2 := by
    calc
      ((S.erase 0).biUnion pair).card
          ≤ ∑ s ∈ S.erase 0, (pair s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ S.erase 0, 2 := Finset.sum_le_sum hpair_card
      _ = (S.erase 0).card * 2 := by simp
  have hle : p - 1 ≤ (S.erase 0).card * 2 := by
    rw [← huniv_erase]
    exact le_trans (Finset.card_le_card hsub) hbi
  have hp_pos : 1 ≤ p := hp_prime.one_le
  omega

/-- **Universal Prime Non-Surjectivity of Octahedral Numbers (`p ≥ 5`)**:
For every prime `p ≥ 5`, Cauchy–Davenport intersection of `{u^2}` and `{-2 - 3 y^2}` in `ZMod p`
produces an explicit off-diagonal collision `x ≠ y` with `2 x^3 + x = 2 y^3 + y` (flipping
`(y_0, y_0)` to `(2 y_0, -y_0)` if `6 y_0^2 = -1`), proving `¬ IsSeqSurjectiveMod octahedralNumber p`. -/
theorem not_isSeqSurjectiveMod_octahedral_of_prime_ge_five {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ IsSeqSurjectiveMod octahedralNumber p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hcop3 : Nat.Coprime 3 p :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun hd => by
      rcases hp.eq_one_or_self_of_dvd 3 hd with h1 | h2 <;> omega
  have hper : ∀ z : ℕ, octahedralNumber z % p = octahedralNumber (z % p) % p := by
    intro z
    set r := z % p
    set q := z / p
    have hz : z = r + q * p := by
      have h := Nat.div_add_mod z p; dsimp [r, q]; linarith
    have hle : octahedralNumber r ≤ octahedralNumber (r + q * p) :=
      octahedralNumber_mono (Nat.le_add_right _ _)
    have h3a := three_mul_octahedralNumber (r + q * p)
    have h3b := three_mul_octahedralNumber r
    have h3diff : 3 * (octahedralNumber (r + q * p) - octahedralNumber r) =
        p * (q * (6 * r ^ 2 + 6 * r * q * p + 2 * q ^ 2 * p ^ 2 + 1)) := by
      rw [Nat.mul_sub, h3a, h3b]
      have hpoly : (r + q * p) * (2 * (r + q * p) ^ 2 + 1) =
          r * (2 * r ^ 2 + 1) +
            p * (q * (6 * r ^ 2 + 6 * r * q * p + 2 * q ^ 2 * p ^ 2 + 1)) := by ring
      rw [hpoly, Nat.add_sub_cancel_left]
    have hdvd : p ∣ octahedralNumber (r + q * p) - octahedralNumber r := by
      refine hcop3.symm.dvd_of_dvd_mul_left ?_
      rw [h3diff]
      exact dvd_mul_right p _
    rcases hdvd with ⟨t, ht⟩
    have heq : octahedralNumber z = octahedralNumber r + p * t := by rw [hz]; omega
    rw [heq, Nat.add_mul_mod_self_left]
  set S : Finset (ZMod p) := Finset.univ.image (fun u : ZMod p => u ^ 2)
  have hScard : p + 1 ≤ 2 * S.card := zmod_squares_two_mul_card_ge
  let φ : ZMod p → ZMod p := fun s => -2 - 3 * s
  have hφ_inj : Function.Injective φ := by
    intro s₁ s₂ h
    dsimp [φ] at h
    have h3s : (3 : ZMod p) * (s₁ - s₂) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h3s with h30 | hsub
    · exact False.elim (h3_ne h30)
    · exact sub_eq_zero.mp hsub
  set T : Finset (ZMod p) := S.image φ
  have hTcard : T.card = S.card := Finset.card_image_of_injective S hφ_inj
  have hunion_le : (S ∪ T).card ≤ p := by
    calc
      (S ∪ T).card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = p := by rw [Finset.card_univ, ZMod.card]
  have hinter_pos : 0 < (S ∩ T).card := by
    have hsum := Finset.card_union_add_card_inter S T
    omega
  rcases Finset.card_pos.mp hinter_pos with ⟨w, hw⟩
  rcases Finset.mem_inter.mp hw with ⟨hwS, hwT⟩
  rcases Finset.mem_image.mp hwS with ⟨u₀, _, rfl⟩
  rcases Finset.mem_image.mp hwT with ⟨s₀, hs₀S, hφs₀⟩
  rcases Finset.mem_image.mp hs₀S with ⟨y₀, _, rfl⟩
  have hchord : u₀ ^ 2 + 3 * y₀ ^ 2 + 2 = 0 := by
    dsimp [φ] at hφs₀
    linear_combination -hφs₀
  have hcoll_zmod : ∃ x y : ZMod p, x ≠ y ∧ 2 * x ^ 3 + x = 2 * y ^ 3 + y := by
    set x₀ : ZMod p := (2 : ZMod p)⁻¹ * (u₀ - y₀)
    have h2x₀ : 2 * x₀ + y₀ = u₀ := by
      dsimp [x₀]
      calc
        2 * ((2 : ZMod p)⁻¹ * (u₀ - y₀)) + y₀
            = (2 * (2 : ZMod p)⁻¹) * (u₀ - y₀) + y₀ := by ring
        _ = 1 * (u₀ - y₀) + y₀ := by rw [mul_inv_cancel₀ h2_ne]
        _ = u₀ := by ring
    by_cases hxy : x₀ = y₀
    · have hdiag : 6 * y₀ ^ 2 + 1 = 0 := by
        have h12 : (2 : ZMod p) * (6 * y₀ ^ 2 + 1) = 0 := by
          calc
            (2 : ZMod p) * (6 * y₀ ^ 2 + 1)
                = (2 * y₀ + y₀) ^ 2 + 3 * y₀ ^ 2 + 2 := by ring
            _ = (2 * x₀ + y₀) ^ 2 + 3 * y₀ ^ 2 + 2 := by rw [hxy]
            _ = u₀ ^ 2 + 3 * y₀ ^ 2 + 2 := by rw [h2x₀]
            _ = 0 := hchord
        rcases mul_eq_zero.mp h12 with h20 | h61
        · exact False.elim (h2_ne h20)
        · exact h61
      have hy₀_ne : y₀ ≠ 0 := by
        intro hy0
        rw [hy0] at hdiag
        norm_num at hdiag
      refine ⟨2 * y₀, -y₀, ?_, ?_⟩
      · intro heq
        have h3y : (3 : ZMod p) * y₀ = 0 := by linear_combination heq
        rcases mul_eq_zero.mp h3y with h30 | hy0
        · exact h3_ne h30
        · exact hy₀_ne hy0
      · have hdiff : (2 * (2 * y₀) ^ 3 + 2 * y₀) - (2 * (-y₀) ^ 3 + (-y₀)) = 0 := by
          calc
            (2 * (2 * y₀) ^ 3 + 2 * y₀) - (2 * (-y₀) ^ 3 + (-y₀))
                = 3 * y₀ * (6 * y₀ ^ 2 + 1) := by ring
            _ = 3 * y₀ * 0 := by rw [hdiag]
            _ = 0 := by ring
        exact sub_eq_zero.mp hdiff
    · refine ⟨x₀, y₀, hxy, ?_⟩
      have h2diff : (2 : ZMod p) * ((2 * x₀ ^ 3 + x₀) - (2 * y₀ ^ 3 + y₀)) = 0 := by
        calc
          (2 : ZMod p) * ((2 * x₀ ^ 3 + x₀) - (2 * y₀ ^ 3 + y₀))
              = (x₀ - y₀) * ((2 * x₀ + y₀) ^ 2 + 3 * y₀ ^ 2 + 2) := by ring
          _ = (x₀ - y₀) * (u₀ ^ 2 + 3 * y₀ ^ 2 + 2) := by rw [h2x₀]
          _ = (x₀ - y₀) * 0 := by rw [hchord]
          _ = 0 := by ring
      rcases mul_eq_zero.mp h2diff with h20 | hsub
      · exact False.elim (h2_ne h20)
      · exact sub_eq_zero.mp hsub
  rcases hcoll_zmod with ⟨x, y, hxy, hcubic⟩
  refine not_isSeqSurjectiveMod_of_periodic_collision (x := x.val) (y := y.val)
    (by omega) hper (ZMod.val_lt x) (ZMod.val_lt y) ?_ ?_
  · intro hval
    exact hxy (ZMod.val_injective p hval)
  · have hcast : ∀ z : ZMod p, ((3 * octahedralNumber z.val : ℕ) : ZMod p) = 2 * z ^ 3 + z := by
      intro z
      have h3 := three_mul_octahedralNumber z.val
      rw [h3]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    have h3eq : ((octahedralNumber x.val : ℕ) : ZMod p) =
        ((octahedralNumber y.val : ℕ) : ZMod p) := by
      have hm : (3 : ZMod p) * ((octahedralNumber x.val : ℕ) : ZMod p) =
          (3 : ZMod p) * ((octahedralNumber y.val : ℕ) : ZMod p) := by
        have hx := hcast x
        have hy := hcast y
        push_cast at hx hy
        rw [hx, hy, hcubic]
      exact mul_left_cancel₀ h3_ne hm
    exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp h3eq

/-- **Exact `3`-Smooth Classification of Tetrahedral Single-Shift Surjectivity**:
For `M ≥ 1`, `T_z` hits every residue class modulo `M` if and only if every prime dividing `M`
belongs to `{2, 3}`. -/
theorem isSeqSurjectiveMod_tetrahedral_iff_three_smooth {M : ℕ} (hM : 1 ≤ M) :
    IsSeqSurjectiveMod tetrahedralNumber M ↔
      ∀ p : ℕ, p.Prime → p ∣ M → p = 2 ∨ p = 3 := by
  constructor
  · intro hsurj p hp hdvd
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · by_cases hp3 : p = 3
      · exact Or.inr hp3
      · exfalso
        have hp5 : 5 ≤ p := by
          have := hp.two_le
          have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
          omega
        exact not_isSeqSurjectiveMod_tetrahedral_of_prime_ge_five hp hp5
          (isSeqSurjectiveMod_of_dvd hsurj hp.one_le hdvd)
  · intro hsmooth
    rcases eq_two_pow_mul_three_pow_of_three_smooth M hM hsmooth with ⟨k, m, rfl⟩
    exact isSeqSurjectiveMod_tetrahedral_two_pow_mul_three_pow k m

/-- **Exact `3`-Smooth Classification of Octahedral Single-Shift Surjectivity**:
For `M ≥ 1`, `O_z` hits every residue class modulo `M` if and only if every prime dividing `M`
belongs to `{2, 3}`. -/
theorem isSeqSurjectiveMod_octahedral_iff_three_smooth {M : ℕ} (hM : 1 ≤ M) :
    IsSeqSurjectiveMod octahedralNumber M ↔
      ∀ p : ℕ, p.Prime → p ∣ M → p = 2 ∨ p = 3 := by
  constructor
  · intro hsurj p hp hdvd
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · by_cases hp3 : p = 3
      · exact Or.inr hp3
      · exfalso
        have hp5 : 5 ≤ p := by
          have := hp.two_le
          have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
          omega
        exact not_isSeqSurjectiveMod_octahedral_of_prime_ge_five hp hp5
          (isSeqSurjectiveMod_of_dvd hsurj hp.one_le hdvd)
  · intro hsmooth
    rcases eq_two_pow_mul_three_pow_of_three_smooth M hM hsmooth with ⟨k, m, rfl⟩
    exact isSeqSurjectiveMod_octahedral_two_pow_mul_three_pow k m

/-! ## Section 2: Sharp Weight-`18` Lower Bound and All-Prime Genus Pair `(2, 7, 9)` + `(1, 2, 15)` -/

/-- `IsTernaryDiagSurjectiveMod c₁ c₂ c₃ M` means `c₁ b₁^2 + c₂ b₂^2 + c₃ b₃^2` hits every residue
class modulo `M`. -/
def IsTernaryDiagSurjectiveMod (c₁ c₂ c₃ M : ℕ) : Prop :=
  ∀ Q : ℕ, ∃ b₁ b₂ b₃ : ℕ, (c₁ * b₁ ^ 2 + c₂ * b₂ ^ 2 + c₃ * b₃ ^ 2) % M = Q % M

theorem isTernaryDiagSurjectiveMod_one (c₁ c₂ c₃ : ℕ) :
    IsTernaryDiagSurjectiveMod c₁ c₂ c₃ 1 :=
  fun _ => ⟨0, 0, 0, by simp [Nat.mod_one]⟩

theorem isTernaryDiagSurjectiveMod_of_dvd {c₁ c₂ c₃ M d : ℕ}
    (hM : IsTernaryDiagSurjectiveMod c₁ c₂ c₃ M) (hd : d ∣ M) :
    IsTernaryDiagSurjectiveMod c₁ c₂ c₃ d := by
  intro Q
  rcases hM Q with ⟨b₁, b₂, b₃, h⟩
  refine ⟨b₁, b₂, b₃, ?_⟩
  have hmod : c₁ * b₁ ^ 2 + c₂ * b₂ ^ 2 + c₃ * b₃ ^ 2 ≡ Q [MOD M] := h
  exact hmod.of_dvd hd

theorem isTernaryDiagSurjectiveMod_swap_first_two {c₁ c₂ c₃ M : ℕ}
    (h : IsTernaryDiagSurjectiveMod c₁ c₂ c₃ M) :
    IsTernaryDiagSurjectiveMod c₂ c₁ c₃ M := by
  intro Q
  rcases h Q with ⟨b₁, b₂, b₃, hQ⟩
  exact ⟨b₂, b₁, b₃, by simpa [Nat.add_comm, Nat.add_left_comm] using hQ⟩

theorem isTernaryDiagSurjectiveMod_swap_last_two {c₁ c₂ c₃ M : ℕ}
    (h : IsTernaryDiagSurjectiveMod c₁ c₂ c₃ M) :
    IsTernaryDiagSurjectiveMod c₁ c₃ c₂ M := by
  intro Q
  rcases h Q with ⟨b₁, b₂, b₃, hQ⟩
  exact ⟨b₁, b₃, b₂, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hQ⟩

/-- **Exact `4a`-Divisibility Criterion for Three-Fiber `7`-Octahedral Base Offsets**:
`4a ∣ 2(O(c₁ a) + O(c₂ a) + O(c₃ a))` holds for all `a : ℕ` if and only if `6 ∣ (c₁ + c₂ + c₃)`. -/
theorem four_mul_dvd_two_octahedral_triple_iff_six_dvd_sum (c₁ c₂ c₃ : ℕ) :
    (∀ a : ℕ, 4 * a ∣
      2 * (octahedralNumber (c₁ * a) + octahedralNumber (c₂ * a) + octahedralNumber (c₃ * a))) ↔
      6 ∣ (c₁ + c₂ + c₃) := by
  have hcube_mod6 : ∀ c : ℕ, (c ^ 3) % 6 = c % 6 := by
    intro c
    set r := c % 6
    have hr : r < 6 := Nat.mod_lt _ (by decide)
    have hpow : (c ^ 3) % 6 = (r ^ 3) % 6 := Nat.pow_mod c 3 6
    rw [hpow]
    change (r ^ 3) % 6 = r
    interval_cases r <;> decide
  constructor
  · intro hdvd
    rcases hdvd 3 with ⟨k, hk⟩
    have ho : ∀ c : ℕ, octahedralNumber (c * 3) = 18 * c ^ 3 + c := by
      intro c
      have h3 := three_mul_octahedralNumber (c * 3)
      have hpoly : (c * 3) * (2 * (c * 3) ^ 2 + 1) = 3 * (18 * c ^ 3 + c) := by ring
      omega
    rw [ho c₁, ho c₂, ho c₃] at hk
    omega
  · intro h6 a
    have hsum_cubes6 : 6 ∣ (c₁ ^ 3 + c₂ ^ 3 + c₃ ^ 3) := by
      have hm1 := hcube_mod6 c₁
      have hm2 := hcube_mod6 c₂
      have hm3 := hcube_mod6 c₃
      have hmod0 : (c₁ + c₂ + c₃) % 6 = 0 := Nat.mod_eq_zero_of_dvd h6
      have hcmod : (c₁ ^ 3 + c₂ ^ 3 + c₃ ^ 3) % 6 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero hcmod
    rcases h6 with ⟨q₁, hq₁⟩
    rcases hsum_cubes6 with ⟨q₃, hq₃⟩
    have ho1 := three_mul_octahedralNumber (c₁ * a)
    have ho2 := three_mul_octahedralNumber (c₂ * a)
    have ho3 := three_mul_octahedralNumber (c₃ * a)
    have h3eq : 3 * (2 * (octahedralNumber (c₁ * a) +
        octahedralNumber (c₂ * a) + octahedralNumber (c₃ * a))) =
        3 * ((4 * a) * (2 * a ^ 2 * q₃ + q₁)) := by
      calc
        3 * (2 * (octahedralNumber (c₁ * a) +
            octahedralNumber (c₂ * a) + octahedralNumber (c₃ * a)))
            = 2 * (3 * octahedralNumber (c₁ * a) +
                3 * octahedralNumber (c₂ * a) + 3 * octahedralNumber (c₃ * a)) := by ring
        _ = 2 * ((c₁ * a) * (2 * (c₁ * a) ^ 2 + 1) +
                (c₂ * a) * (2 * (c₂ * a) ^ 2 + 1) +
                (c₃ * a) * (2 * (c₃ * a) ^ 2 + 1)) := by rw [ho1, ho2, ho3]
        _ = 2 * a * (2 * a ^ 2 * (c₁ ^ 3 + c₂ ^ 3 + c₃ ^ 3) + (c₁ + c₂ + c₃)) := by ring
        _ = 2 * a * (2 * a ^ 2 * (6 * q₃) + 6 * q₁) := by rw [hq₃, hq₁]
        _ = 3 * ((4 * a) * (2 * a ^ 2 * q₃ + q₁)) := by ring
    exact ⟨2 * a ^ 2 * q₃ + q₁, by omega⟩

private def missesModSixteenResidue (c₁ c₂ c₃ : ℕ) : Bool :=
  (List.range 16).any fun r =>
    ([0, 1, 4, 9] : List ℕ).all fun s₁ =>
      ([0, 1, 4, 9] : List ℕ).all fun s₂ =>
        ([0, 1, 4, 9] : List ℕ).all fun s₃ =>
          (c₁ * s₁ + c₂ * s₂ + c₃ * s₃) % 16 != r

private theorem sq_mod_sixteen_mem_list (b : ℕ) :
    (b ^ 2) % 16 ∈ ([0, 1, 4, 9] : List ℕ) := by
  set r := b % 16
  have hr : r < 16 := Nat.mod_lt _ (by decide)
  have hpow : (b ^ 2) % 16 = (r ^ 2) % 16 := Nat.pow_mod b 2 16
  rw [hpow]
  interval_cases r <;> decide

private theorem not_isTernaryDiagSurjectiveMod_sixteen_of_misses {c₁ c₂ c₃ : ℕ}
    (h : missesModSixteenResidue c₁ c₂ c₃ = true) :
    ¬ IsTernaryDiagSurjectiveMod c₁ c₂ c₃ 16 := by
  unfold missesModSixteenResidue at h
  rw [List.any_eq_true] at h
  rcases h with ⟨r, hr_mem, hall1⟩
  have hr_lt : r < 16 := List.mem_range.mp hr_mem
  intro hsurj
  rcases hsurj r with ⟨b₁, b₂, b₃, hQ⟩
  rw [Nat.mod_eq_of_lt hr_lt] at hQ
  have hs₁ := sq_mod_sixteen_mem_list b₁
  have hs₂ := sq_mod_sixteen_mem_list b₂
  have hs₃ := sq_mod_sixteen_mem_list b₃
  have hall2 := (List.all_eq_true.mp hall1) ((b₁ ^ 2) % 16) hs₁
  have hall3 := (List.all_eq_true.mp hall2) ((b₂ ^ 2) % 16) hs₂
  have hne_bool := (List.all_eq_true.mp hall3) ((b₃ ^ 2) % 16) hs₃
  have hne : (c₁ * ((b₁ ^ 2) % 16) + c₂ * ((b₂ ^ 2) % 16) + c₃ * ((b₃ ^ 2) % 16)) % 16 ≠ r := by
    simpa [bne_iff_ne] using hne_bool
  have hmod_eq : (c₁ * ((b₁ ^ 2) % 16) + c₂ * ((b₂ ^ 2) % 16) + c₃ * ((b₃ ^ 2) % 16)) % 16 =
      (c₁ * b₁ ^ 2 + c₂ * b₂ ^ 2 + c₃ * b₃ ^ 2) % 16 := by
    have hm1 : (c₁ * ((b₁ ^ 2) % 16)) % 16 = (c₁ * b₁ ^ 2) % 16 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hm2 : (c₂ * ((b₂ ^ 2) % 16)) % 16 = (c₂ * b₂ ^ 2) % 16 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hm3 : (c₃ * ((b₃ ^ 2) % 16)) % 16 = (c₃ * b₃ ^ 2) % 16 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    omega
  exact hne (hmod_eq.trans hQ)

private theorem no_sorted_four_a_compatible_mod_sixteen_lt_eighteen {c₁ c₂ c₃ : ℕ}
    (hc₁ : 1 ≤ c₁) (h12 : c₁ ≤ c₂) (h23 : c₂ ≤ c₃)
    (h6 : 6 ∣ (c₁ + c₂ + c₃)) (hlt : c₁ + c₂ + c₃ < 18) :
    ¬ IsTernaryDiagSurjectiveMod c₁ c₂ c₃ 16 := by
  have hc₁_hi : c₁ ≤ 4 := by omega
  have hc₂_hi : c₂ ≤ 5 := by omega
  have hsum_cases : c₃ = 6 - c₁ - c₂ ∨ c₃ = 12 - c₁ - c₂ := by omega
  rcases hsum_cases with hsum6 | hsum12
  · have hc₁_2 : c₁ ≤ 2 := by omega
    have hc₂_2 : c₂ ≤ 2 := by omega
    subst hsum6
    interval_cases c₁ <;> interval_cases c₂ <;>
      exact not_isTernaryDiagSurjectiveMod_sixteen_of_misses (by decide)
  · subst hsum12
    interval_cases c₁ <;> interval_cases c₂
    all_goals
      try omega
      try exact not_isTernaryDiagSurjectiveMod_sixteen_of_misses (by decide)

/-- **Sharp Weight-`18` Lower Bound for `4a`-Compatible `2`-Adically Universal `7`-Octahedral
Three-Fiber Forms**:
Every positive triple `(c₁, c₂, c₃)` with `6 ∣ (c₁ + c₂ + c₃)` and `c₁ + c₂ + c₃ < 18` fails to
surject onto `ℤ/16ℤ`. -/
theorem no_four_a_compatible_mod_sixteen_universal_lt_eighteen {c₁ c₂ c₃ : ℕ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hc₃ : 1 ≤ c₃)
    (h6 : 6 ∣ (c₁ + c₂ + c₃)) (hlt : c₁ + c₂ + c₃ < 18) :
    ¬ IsTernaryDiagSurjectiveMod c₁ c₂ c₃ 16 := by
  intro hsurj
  rcases le_total c₁ c₂ with h12 | h21
  · rcases le_total c₂ c₃ with h23 | h32
    · exact no_sorted_four_a_compatible_mod_sixteen_lt_eighteen hc₁ h12 h23 h6 hlt hsurj
    · rcases le_total c₁ c₃ with h13 | h31
      · exact no_sorted_four_a_compatible_mod_sixteen_lt_eighteen hc₁ h13 h32
          (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h6)
          (by omega) (isTernaryDiagSurjectiveMod_swap_last_two hsurj)
      · exact no_sorted_four_a_compatible_mod_sixteen_lt_eighteen hc₃ h31 h12
          (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h6)
          (by omega)
          (isTernaryDiagSurjectiveMod_swap_first_two
            (isTernaryDiagSurjectiveMod_swap_last_two hsurj))
  · rcases le_total c₁ c₃ with h13 | h31
    · exact no_sorted_four_a_compatible_mod_sixteen_lt_eighteen hc₂ h21 h13
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h6)
        (by omega) (isTernaryDiagSurjectiveMod_swap_first_two hsurj)
    · rcases le_total c₂ c₃ with h23 | h32
      · exact no_sorted_four_a_compatible_mod_sixteen_lt_eighteen hc₂ h23 h31
          (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h6)
          (by omega)
          (isTernaryDiagSurjectiveMod_swap_last_two
            (isTernaryDiagSurjectiveMod_swap_first_two hsurj))
      · exact no_sorted_four_a_compatible_mod_sixteen_lt_eighteen hc₃ h32 h21
          (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h6)
          (by omega)
          (isTernaryDiagSurjectiveMod_swap_first_two
            (isTernaryDiagSurjectiveMod_swap_last_two
              (isTernaryDiagSurjectiveMod_swap_first_two hsurj)))

/-- **Weight-`18` `(2, 7, 9)` Base Offset Identity**:
`2(O_{2a} + O_{7a} + O_{9a}) = 4a(360 a^2 + 3)`. -/
theorem two_octahedral_two_seven_nine_base (a : ℕ) :
    2 * (octahedralNumber (2 * a) + octahedralNumber (7 * a) + octahedralNumber (9 * a)) =
      4 * a * (360 * a ^ 2 + 3) := by
  have h1 := three_mul_octahedralNumber (2 * a)
  have h2 := three_mul_octahedralNumber (7 * a)
  have h3 := three_mul_octahedralNumber (9 * a)
  have h3eq : 3 * (2 * (octahedralNumber (2 * a) +
      octahedralNumber (7 * a) + octahedralNumber (9 * a))) =
      3 * (4 * a * (360 * a ^ 2 + 3)) := by
    calc
      3 * (2 * (octahedralNumber (2 * a) +
          octahedralNumber (7 * a) + octahedralNumber (9 * a)))
          = 2 * (3 * octahedralNumber (2 * a) +
              3 * octahedralNumber (7 * a) + 3 * octahedralNumber (9 * a)) := by ring
      _ = 2 * ((2 * a) * (2 * (2 * a) ^ 2 + 1) +
              (7 * a) * (2 * (7 * a) ^ 2 + 1) +
              (9 * a) * (2 * (9 * a) ^ 2 + 1)) := by rw [h1, h2, h3]
      _ = 3 * (4 * a * (360 * a ^ 2 + 3)) := by ring
  omega

/-- **Weight-`18` `(2, 7, 9)` Seven-Octahedral Reduction with `8×` Automatic-Nonnegativity Band**:
Whenever `2 b₁^2 + 7 b₂^2 + 9 b₃^2 = M ≤ 8 a^2`, automatic nonnegativity
`b₁ ≤ 2a, b₂ ≤ 7a, b₃ ≤ 9a` holds and `O_c + 4a(360 a^2 + 3 + M)` is a sum of `7` octahedral
numbers. -/
theorem isSumOfOctahedral_seven_of_weight_eighteen_two_seven_nine {a c M b₁ b₂ b₃ : ℕ}
    (hM : M ≤ 8 * a ^ 2) (hb : 2 * b₁ ^ 2 + 7 * b₂ ^ 2 + 9 * b₃ ^ 2 = M) :
    IsSumOfOctahedral 7 (octahedralNumber c + 4 * a * (360 * a ^ 2 + 3 + M)) := by
  have hb₁ : b₁ ≤ 2 * a := le_of_sq_le_sq (by nlinarith)
  have hb₂ : b₂ ≤ 7 * a := le_of_sq_le_sq (by nlinarith)
  have hb₃ : b₃ ≤ 9 * a := le_of_sq_le_sq (by nlinarith)
  refine ⟨![c, 2 * a + b₁, 2 * a - b₁, 7 * a + b₂, 7 * a - b₂, 9 * a + b₃, 9 * a - b₃], ?_⟩
  have hp₁ := octahedral_even_pair_quadratic hb₁
  have hp₂ := octahedral_even_pair_quadratic hb₂
  have hp₃ := octahedral_even_pair_quadratic hb₃
  have hsum7 : ∀ f : Fin 7 → ℕ,
      (∑ i : Fin 7, f i) = f 0 + (f 1 + f 2) + (f 3 + f 4) + (f 5 + f 6) := by
    intro f; rw [Fin.sum_univ_seven]; ring
  rw [hsum7]
  dsimp
  rw [hp₁, hp₂, hp₃]
  have hbase := two_octahedral_two_seven_nine_base a
  linarith [show 2 * octahedralNumber (2 * a) + 4 * (2 * a) * b₁ ^ 2 +
      (2 * octahedralNumber (7 * a) + 4 * (7 * a) * b₂ ^ 2) +
      (2 * octahedralNumber (9 * a) + 4 * (9 * a) * b₃ ^ 2) =
      2 * (octahedralNumber (2 * a) + octahedralNumber (7 * a) + octahedralNumber (9 * a)) +
        4 * a * (2 * b₁ ^ 2 + 7 * b₂ ^ 2 + 9 * b₃ ^ 2) by ring,
    show 4 * a * (360 * a ^ 2 + 3 + M) =
      4 * a * (360 * a ^ 2 + 3) + 4 * a * M by ring,
    congrArg (4 * a * ·) hb]

/-- **Weight-`18` `(1, 2, 15)` Base Offset Identity**:
`2(O_a + O_{2a} + O_{15a}) = 4a(1128 a^2 + 3)`. -/
theorem two_octahedral_one_two_fifteen_base (a : ℕ) :
    2 * (octahedralNumber a + octahedralNumber (2 * a) + octahedralNumber (15 * a)) =
      4 * a * (1128 * a ^ 2 + 3) := by
  have h1 := three_mul_octahedralNumber a
  have h2 := three_mul_octahedralNumber (2 * a)
  have h3 := three_mul_octahedralNumber (15 * a)
  have h3eq : 3 * (2 * (octahedralNumber a +
      octahedralNumber (2 * a) + octahedralNumber (15 * a))) =
      3 * (4 * a * (1128 * a ^ 2 + 3)) := by
    calc
      3 * (2 * (octahedralNumber a +
          octahedralNumber (2 * a) + octahedralNumber (15 * a)))
          = 2 * (3 * octahedralNumber a +
              3 * octahedralNumber (2 * a) + 3 * octahedralNumber (15 * a)) := by ring
      _ = 2 * (a * (2 * a ^ 2 + 1) +
              (2 * a) * (2 * (2 * a) ^ 2 + 1) +
              (15 * a) * (2 * (15 * a) ^ 2 + 1)) := by rw [h1, h2, h3]
      _ = 3 * (4 * a * (1128 * a ^ 2 + 3)) := by ring
  omega

/-- **Weight-`18` `(1, 2, 15)` Seven-Octahedral Reduction**:
Whenever `b₁^2 + 2 b₂^2 + 15 b₃^2 = M` with `b₁ ≤ a, b₂ ≤ 2a, b₃ ≤ 15a` (in particular whenever
`M ≤ a^2`), `O_c + 4a(1128 a^2 + 3 + M)` is a sum of `7` octahedral numbers. -/
theorem isSumOfOctahedral_seven_of_weight_eighteen_one_two_fifteen {a c M b₁ b₂ b₃ : ℕ}
    (hb₁ : b₁ ≤ a) (hb₂ : b₂ ≤ 2 * a) (hb₃ : b₃ ≤ 15 * a)
    (hb : b₁ ^ 2 + 2 * b₂ ^ 2 + 15 * b₃ ^ 2 = M) :
    IsSumOfOctahedral 7 (octahedralNumber c + 4 * a * (1128 * a ^ 2 + 3 + M)) := by
  refine ⟨![c, a + b₁, a - b₁, 2 * a + b₂, 2 * a - b₂, 15 * a + b₃, 15 * a - b₃], ?_⟩
  have hp₁ := octahedral_even_pair_quadratic hb₁
  have hp₂ := octahedral_even_pair_quadratic hb₂
  have hp₃ := octahedral_even_pair_quadratic hb₃
  have hsum7 : ∀ f : Fin 7 → ℕ,
      (∑ i : Fin 7, f i) = f 0 + (f 1 + f 2) + (f 3 + f 4) + (f 5 + f 6) := by
    intro f; rw [Fin.sum_univ_seven]; ring
  rw [hsum7]
  dsimp
  rw [hp₁, hp₂, hp₃]
  have hbase := two_octahedral_one_two_fifteen_base a
  linarith [show 2 * octahedralNumber a + 4 * a * b₁ ^ 2 +
      (2 * octahedralNumber (2 * a) + 4 * (2 * a) * b₂ ^ 2) +
      (2 * octahedralNumber (15 * a) + 4 * (15 * a) * b₃ ^ 2) =
      2 * (octahedralNumber a + octahedralNumber (2 * a) + octahedralNumber (15 * a)) +
        4 * a * (b₁ ^ 2 + 2 * b₂ ^ 2 + 15 * b₃ ^ 2) by ring,
    show 4 * a * (1128 * a ^ 2 + 3 + M) =
      4 * a * (1128 * a ^ 2 + 3) + 4 * a * M by ring,
    congrArg (4 * a * ·) hb]

private theorem lift_odd_second_from_eight {c₂ c₃ b₁ b₂₀ b₃ Q : ℕ}
    (hc₂ : c₂ % 2 = 1) (hb₂₀ : b₂₀ % 2 = 1)
    (hbase : (2 * b₁ ^ 2 + c₂ * b₂₀ ^ 2 + c₃ * b₃ ^ 2) % 8 = Q % 8) :
    ∀ m : ℕ, ∃ b₂ : ℕ, b₂ % 2 = 1 ∧
      (2 * b₁ ^ 2 + c₂ * b₂ ^ 2 + c₃ * b₃ ^ 2) % 2 ^ (m + 3) = Q % 2 ^ (m + 3)
  | 0 => ⟨b₂₀, hb₂₀, hbase⟩
  | m + 1 => by
      rcases lift_odd_second_from_eight hc₂ hb₂₀ hbase m with ⟨b₂, hb₂_odd, hm⟩
      set P := 2 ^ (m + 3)
      have hP_pos : 0 < P := by positivity
      have hP2 : 2 ^ (m + 4) = 2 * P := by simp [P, pow_succ, Nat.mul_comm]
      rw [hP2]
      set V := 2 * b₁ ^ 2 + c₂ * b₂ ^ 2 + c₃ * b₃ ^ 2
      have hcases : V % (2 * P) = Q % (2 * P) ∨ (V + P) % (2 * P) = Q % (2 * P) :=
        mod_two_mul_cases hP_pos hm
      rcases hcases with hsame | hshift
      · exact ⟨b₂, hb₂_odd, hsame⟩
      · refine ⟨b₂ + 2 ^ (m + 2), ?_, ?_⟩
        · have heven : 2 ^ (m + 2) % 2 = 0 := by
            rw [pow_succ]; omega
          omega
        · have hstep : (2 * b₁ ^ 2 + c₂ * (b₂ + 2 ^ (m + 2)) ^ 2 + c₃ * b₃ ^ 2) % (2 * P) =
              (V + P) % (2 * P) := by
            have hpow1 : 2 * 2 ^ (m + 2) = P := by simp [P, pow_succ, Nat.mul_comm]
            have hpow2 : (2 ^ (m + 2)) ^ 2 = (2 * P) * 2 ^ m := by
              dsimp [P]
              ring
            have hcb_odd : (c₂ * b₂) % 2 = 1 := by
              rw [Nat.mul_mod, hc₂, hb₂_odd]
            have hcb_eq : c₂ * b₂ = 2 * ((c₂ * b₂) / 2) + 1 := by omega
            have hexp : 2 * b₁ ^ 2 + c₂ * (b₂ + 2 ^ (m + 2)) ^ 2 + c₃ * b₃ ^ 2 =
                (V + P) + (2 * P) * ((c₂ * b₂) / 2 + c₂ * 2 ^ m) := by
              calc
                2 * b₁ ^ 2 + c₂ * (b₂ + 2 ^ (m + 2)) ^ 2 + c₃ * b₃ ^ 2
                    = V + (c₂ * b₂) * (2 * 2 ^ (m + 2)) + c₂ * (2 ^ (m + 2)) ^ 2 := by
                        dsimp [V]; ring
                _ = V + (c₂ * b₂) * P + c₂ * ((2 * P) * 2 ^ m) := by rw [hpow1, hpow2]
                _ = V + (2 * ((c₂ * b₂) / 2) + 1) * P + c₂ * ((2 * P) * 2 ^ m) := by
                        rw [← hcb_eq]
                _ = (V + P) + (2 * P) * ((c₂ * b₂) / 2 + c₂ * 2 ^ m) := by ring
            rw [hexp, Nat.add_mul_mod_self_left]
          rw [hstep, hshift]

private theorem lift_odd_first_from_sixteen {c₂ c₃ b₁₀ b₂ b₃ Q : ℕ}
    (hb₁₀ : b₁₀ % 2 = 1)
    (hbase : (2 * b₁₀ ^ 2 + c₂ * b₂ ^ 2 + c₃ * b₃ ^ 2) % 16 = Q % 16) :
    ∀ m : ℕ, ∃ b₁ : ℕ, b₁ % 2 = 1 ∧
      (2 * b₁ ^ 2 + c₂ * b₂ ^ 2 + c₃ * b₃ ^ 2) % 2 ^ (m + 4) = Q % 2 ^ (m + 4)
  | 0 => ⟨b₁₀, hb₁₀, hbase⟩
  | m + 1 => by
      rcases lift_odd_first_from_sixteen hb₁₀ hbase m with ⟨b₁, hb₁_odd, hm⟩
      set P := 2 ^ (m + 4)
      have hP_pos : 0 < P := by positivity
      have hP2 : 2 ^ (m + 5) = 2 * P := by simp [P, pow_succ, Nat.mul_comm]
      rw [hP2]
      set V := 2 * b₁ ^ 2 + c₂ * b₂ ^ 2 + c₃ * b₃ ^ 2
      have hcases : V % (2 * P) = Q % (2 * P) ∨ (V + P) % (2 * P) = Q % (2 * P) :=
        mod_two_mul_cases hP_pos hm
      rcases hcases with hsame | hshift
      · exact ⟨b₁, hb₁_odd, hsame⟩
      · refine ⟨b₁ + 2 ^ (m + 2), ?_, ?_⟩
        · have heven : 2 ^ (m + 2) % 2 = 0 := by rw [pow_succ]; omega
          omega
        · have hstep : (2 * (b₁ + 2 ^ (m + 2)) ^ 2 + c₂ * b₂ ^ 2 + c₃ * b₃ ^ 2) % (2 * P) =
              (V + P) % (2 * P) := by
            have hpow1 : 4 * 2 ^ (m + 2) = P := by
              dsimp [P]; ring
            have hpow2 : 2 * (2 ^ (m + 2)) ^ 2 = (2 * P) * 2 ^ m := by
              dsimp [P]; ring
            have hb₁_eq : b₁ = 2 * (b₁ / 2) + 1 := by omega
            have hexp : 2 * (b₁ + 2 ^ (m + 2)) ^ 2 + c₂ * b₂ ^ 2 + c₃ * b₃ ^ 2 =
                (V + P) + (2 * P) * (b₁ / 2 + 2 ^ m) := by
              calc
                2 * (b₁ + 2 ^ (m + 2)) ^ 2 + c₂ * b₂ ^ 2 + c₃ * b₃ ^ 2
                    = V + b₁ * (4 * 2 ^ (m + 2)) + 2 * (2 ^ (m + 2)) ^ 2 := by
                        dsimp [V]; ring
                _ = V + b₁ * P + (2 * P) * 2 ^ m := by rw [hpow1, hpow2]
                _ = V + (2 * (b₁ / 2) + 1) * P + (2 * P) * 2 ^ m := by rw [← hb₁_eq]
                _ = (V + P) + (2 * P) * (b₁ / 2 + 2 ^ m) := by ring
            rw [hexp, Nat.add_mul_mod_self_left]
          rw [hstep, hshift]

theorem isTernaryDiagSurjectiveMod_two_odd_two_pow {c₂ c₃ : ℕ}
    (hc₂ : c₂ % 2 = 1)
    (hbase8 : ∀ r ∈ ([0, 1, 2, 3, 5, 7] : List ℕ),
      ∃ b₁ ∈ List.range 4, ∃ b₃ ∈ List.range 4,
        (2 * b₁ ^ 2 + c₂ * 1 ^ 2 + c₃ * b₃ ^ 2) % 8 = r)
    (hbase16 : ∀ r ∈ ([6, 14] : List ℕ),
      ∃ b₂ ∈ List.range 4, ∃ b₃ ∈ List.range 4,
        (2 * 1 ^ 2 + c₂ * b₂ ^ 2 + c₃ * b₃ ^ 2) % 16 = r) :
    ∀ k : ℕ, IsTernaryDiagSurjectiveMod 2 c₂ c₃ (2 ^ k) := by
  have hsurj8 : IsTernaryDiagSurjectiveMod 2 c₂ c₃ 8 := by
    intro Q
    set r := Q % 8
    have hr : r < 8 := Nat.mod_lt _ (by decide)
    by_cases hmem : r ∈ ([0, 1, 2, 3, 5, 7] : List ℕ)
    · rcases hbase8 r hmem with ⟨b₁, _, b₃, _, hb⟩
      exact ⟨b₁, 1, b₃, hb⟩
    · have hr46 : r = 4 ∨ r = 6 := by
        interval_cases r <;> simp at hmem ⊢
      rcases hr46 with hr4 | hr6
      · refine ⟨0, 2, 0, ?_⟩
        rw [hr4]
        omega
      · rcases hbase16 6 (by decide) with ⟨b₂, _, b₃, _, hb⟩
        refine ⟨1, b₂, b₃, ?_⟩
        rw [hr6]
        omega
  intro k
  refine Nat.strongRecOn k fun n ih => ?_
  by_cases hn3 : n ≤ 3
  · interval_cases n
    · simpa using isTernaryDiagSurjectiveMod_one 2 c₂ c₃
    · exact isTernaryDiagSurjectiveMod_of_dvd hsurj8 (by decide)
    · exact isTernaryDiagSurjectiveMod_of_dvd hsurj8 (by decide)
    · exact hsurj8
  · intro Q
    set r := Q % 8
    have hr : r < 8 := Nat.mod_lt _ (by decide)
    by_cases hmem : r ∈ ([0, 1, 2, 3, 5, 7] : List ℕ)
    · rcases hbase8 r hmem with ⟨b₁, _, b₃, _, hb⟩
      rcases lift_odd_second_from_eight (Q := Q) hc₂ (by decide) hb (n - 3) with ⟨b₂, _, hm⟩
      have hn_eq : n - 3 + 3 = n := by omega
      rw [hn_eq] at hm
      exact ⟨b₁, b₂, b₃, hm⟩
    · have hr46 : r = 4 ∨ r = 6 := by
        interval_cases r <;> simp at hmem ⊢
      rcases hr46 with hr4 | hr6
      · have hQ4 : 4 ∣ Q := by omega
        rcases hQ4 with ⟨Q', rfl⟩
        rcases ih (n - 2) (by omega) Q' with ⟨b₁', b₂', b₃', hQ'⟩
        refine ⟨2 * b₁', 2 * b₂', 2 * b₃', ?_⟩
        have hpow : 2 ^ n = 4 * 2 ^ (n - 2) := by
          have hn2 : n = (n - 2) + 2 := by omega
          conv_lhs => rw [hn2]
          ring
        have h4 : 2 * (2 * b₁') ^ 2 + c₂ * (2 * b₂') ^ 2 + c₃ * (2 * b₃') ^ 2 =
            4 * (2 * b₁' ^ 2 + c₂ * b₂' ^ 2 + c₃ * b₃' ^ 2) := by ring
        rw [h4, hpow, Nat.mul_mod_mul_left, hQ', ← Nat.mul_mod_mul_left]
      · have h16 : Q % 16 ∈ ([6, 14] : List ℕ) := by
          have h614 : Q % 16 = 6 ∨ Q % 16 = 14 := by omega
          rcases h614 with h6 | h14
          · simp [h6]
          · simp [h14]
        rcases hbase16 (Q % 16) h16 with ⟨b₂, _, b₃, _, hb⟩
        rcases lift_odd_first_from_sixteen (Q := Q) (b₁₀ := 1) (by decide) hb (n - 4) with
          ⟨b₁, _, hm⟩
        have hn_eq : n - 4 + 4 = n := by omega
        rw [hn_eq] at hm
        exact ⟨b₁, b₂, b₃, hm⟩

private theorem lift_first_coord_odd_prime_pow {c₁ c₂ c₃ p b₁₀ b₂ b₃ Q : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hcop : Nat.Coprime (c₁ * b₁₀) p)
    (hbase : (c₁ * b₁₀ ^ 2 + c₂ * b₂ ^ 2 + c₃ * b₃ ^ 2) % p = Q % p) :
    ∀ m : ℕ, ∃ b₁ : ℕ, b₁ % p = b₁₀ % p ∧
      (c₁ * b₁ ^ 2 + c₂ * b₂ ^ 2 + c₃ * b₃ ^ 2) % p ^ (m + 1) = Q % p ^ (m + 1)
  | 0 => ⟨b₁₀, rfl, by simpa using hbase⟩
  | m + 1 => by
      have : Fact p.Prime := ⟨hp⟩
      rcases lift_first_coord_odd_prime_pow hp hp_odd hcop hbase m with ⟨b₁, hb₁_mod, hm⟩
      set P := p ^ (m + 1)
      have hP_pos : 0 < P := Nat.pos_of_ne_zero (pow_ne_zero (m + 1) hp.ne_zero)
      have hp_dvd_P : p ∣ P := dvd_pow_self p (by omega)
      have hPp : p ^ (m + 2) = p * P := by simp [P, pow_succ, Nat.mul_comm]
      rw [hPp]
      set V := c₁ * b₁ ^ 2 + c₂ * b₂ ^ 2 + c₃ * b₃ ^ 2
      have h2_ne : (2 : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
        have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
        have hp2 : 2 ≤ p := hp.two_le
        omega
      have hcb_ne : ((c₁ * b₁ : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hcb0 : ((c₁ * b₁₀ : ℕ) : ZMod p) = 0 := by
          have hb_eq : (b₁ : ZMod p) = (b₁₀ : ZMod p) :=
            (ZMod.natCast_eq_natCast_iff' b₁ b₁₀ p).mpr hb₁_mod
          push_cast at h0 ⊢
          rw [← hb_eq]
          exact h0
        have hdvd : p ∣ c₁ * b₁₀ := (ZMod.natCast_eq_zero_iff _ p).mp hcb0
        have hg : p ∣ Nat.gcd (c₁ * b₁₀) p := Nat.dvd_gcd hdvd (dvd_refl p)
        rw [hcop] at hg
        exact absurd (Nat.le_of_dvd (by decide) hg) (by linarith [hp.two_le])
      have hunit_ne : ((2 * c₁ * b₁ : ℕ) : ZMod p) ≠ 0 := by
        have hcast : ((2 * c₁ * b₁ : ℕ) : ZMod p) = (2 : ZMod p) * ((c₁ * b₁ : ℕ) : ZMod p) := by
          push_cast; ring
        rw [hcast]
        exact mul_ne_zero h2_ne hcb_ne
      set tz : ZMod p :=
        ((2 * c₁ * b₁ : ℕ) : ZMod p)⁻¹ * (((Q / P : ℕ) : ZMod p) - ((V / P : ℕ) : ZMod p))
      set t : ℕ := tz.val
      have ht_zmod : ((V / P + 2 * c₁ * b₁ * t : ℕ) : ZMod p) = ((Q / P : ℕ) : ZMod p) := by
        push_cast
        dsimp [t, tz]
        rw [ZMod.natCast_zmod_val]
        calc
          ((V / P : ℕ) : ZMod p) +
              (2 : ZMod p) * (c₁ : ZMod p) * (b₁ : ZMod p) *
                (((2 * c₁ * b₁ : ℕ) : ZMod p)⁻¹ *
                  (((Q / P : ℕ) : ZMod p) - ((V / P : ℕ) : ZMod p)))
              = ((V / P : ℕ) : ZMod p) +
                  (((2 * c₁ * b₁ : ℕ) : ZMod p) * ((2 * c₁ * b₁ : ℕ) : ZMod p)⁻¹) *
                    (((Q / P : ℕ) : ZMod p) - ((V / P : ℕ) : ZMod p)) := by push_cast; ring
          _ = ((V / P : ℕ) : ZMod p) +
                1 * (((Q / P : ℕ) : ZMod p) - ((V / P : ℕ) : ZMod p)) := by
                rw [mul_inv_cancel₀ hunit_ne]
          _ = ((Q / P : ℕ) : ZMod p) := by ring
      have hquot_mod : (V / P + 2 * c₁ * b₁ * t) % p = (Q / P) % p :=
        (ZMod.natCast_eq_natCast_iff' _ _ p).mp ht_zmod
      refine ⟨b₁ + t * P, ?_, ?_⟩
      · rcases hp_dvd_P with ⟨u, hu⟩
        have hrew : b₁ + t * P = b₁ + p * (t * u) := by rw [hu]; ring
        rw [hrew, Nat.add_mul_mod_self_left, hb₁_mod]
      · have hP_pow : P ^ 2 = (p * P) * p ^ m := by
          dsimp [P]; ring
        have hexp : c₁ * (b₁ + t * P) ^ 2 + c₂ * b₂ ^ 2 + c₃ * b₃ ^ 2 =
            (V + (2 * c₁ * b₁ * t) * P) + (p * P) * (c₁ * t ^ 2 * p ^ m) := by
          calc
            c₁ * (b₁ + t * P) ^ 2 + c₂ * b₂ ^ 2 + c₃ * b₃ ^ 2
                = V + (2 * c₁ * b₁ * t) * P + c₁ * t ^ 2 * P ^ 2 := by dsimp [V]; ring
            _ = (V + (2 * c₁ * b₁ * t) * P) + (p * P) * (c₁ * t ^ 2 * p ^ m) := by
                rw [hP_pow]; ring
        rw [hexp, Nat.add_mul_mod_self_left]
        have hV_div : V = P * (V / P) + V % P := (Nat.div_add_mod V P).symm
        have hQ_div : Q = P * (Q / P) + Q % P := (Nat.div_add_mod Q P).symm
        have hVp : V + (2 * c₁ * b₁ * t) * P =
            (((V / P + 2 * c₁ * b₁ * t) % p) * P + V % P) +
              (p * P) * ((V / P + 2 * c₁ * b₁ * t) / p) := by
          have hd := (Nat.div_add_mod (V / P + 2 * c₁ * b₁ * t) p).symm
          have h1 : V + (2 * c₁ * b₁ * t) * P = (V / P + 2 * c₁ * b₁ * t) * P + V % P := by
            linarith
          rw [h1]
          conv_lhs => rw [hd]
          ring
        have hQp : Q = (((Q / P) % p) * P + Q % P) + (p * P) * ((Q / P) / p) := by
          have hd := (Nat.div_add_mod (Q / P) p).symm
          have h1 : Q = (Q / P) * P + Q % P := by linarith
          conv_lhs => rw [h1]
          conv_lhs => rw [hd]
          ring
        rw [hVp, Nat.add_mul_mod_self_left]
        conv_rhs => rw [hQp, Nat.add_mul_mod_self_left]
        rw [hquot_mod, hm]

private theorem isTernaryDiagSurjectiveMod_odd_prime_pow_of_seeds {c₁ c₂ c₃ p : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hseeds : ∀ r ∈ List.range p,
      ∃ b₁ ∈ List.range p, ∃ b₂ ∈ List.range p, ∃ b₃ ∈ List.range p,
        (Nat.Coprime (c₁ * b₁) p ∨ Nat.Coprime (c₂ * b₂) p ∨ Nat.Coprime (c₃ * b₃) p) ∧
        (c₁ * b₁ ^ 2 + c₂ * b₂ ^ 2 + c₃ * b₃ ^ 2) % p = r) :
    ∀ k : ℕ, IsTernaryDiagSurjectiveMod c₁ c₂ c₃ (p ^ k)
  | 0 => by simpa using isTernaryDiagSurjectiveMod_one c₁ c₂ c₃
  | m + 1 => by
      intro Q
      rcases hseeds (Q % p) (List.mem_range.mpr (Nat.mod_lt _ hp.pos)) with
        ⟨b₁, _, b₂, _, b₃, _, hcop, hmod⟩
      rcases hcop with hc1 | hc2 | hc3
      · rcases lift_first_coord_odd_prime_pow hp hp_odd hc1 hmod m with ⟨b₁', _, hm⟩
        exact ⟨b₁', b₂, b₃, hm⟩
      · have hmod' : (c₂ * b₂ ^ 2 + c₁ * b₁ ^ 2 + c₃ * b₃ ^ 2) % p = Q % p := by
          simpa [Nat.add_comm, Nat.add_left_comm] using hmod
        rcases lift_first_coord_odd_prime_pow hp hp_odd hc2 hmod' m with ⟨b₂', _, hm⟩
        exact ⟨b₁, b₂', b₃, by simpa [Nat.add_comm, Nat.add_left_comm] using hm⟩
      · have hmod' : (c₃ * b₃ ^ 2 + c₂ * b₂ ^ 2 + c₁ * b₁ ^ 2) % p = Q % p := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmod
        rcases lift_first_coord_odd_prime_pow hp hp_odd hc3 hmod' m with ⟨b₃', _, hm⟩
        exact ⟨b₁, b₂, b₃', by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm⟩

private theorem isTernaryDiagSurjectiveMod_odd_prime_pow_of_coprime {c₁ c₂ c₃ p : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hc₁ : Nat.Coprime c₁ p) (hc₂ : Nat.Coprime c₂ p) (hc₃ : Nat.Coprime c₃ p) :
    ∀ k : ℕ, IsTernaryDiagSurjectiveMod c₁ c₂ c₃ (p ^ k)
  | 0 => by simpa using isTernaryDiagSurjectiveMod_one c₁ c₂ c₃
  | m + 1 => by
      classical
      have : Fact p.Prime := ⟨hp⟩
      intro Q
      have hc₁_ne : (c₁ : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ c₁ := (ZMod.natCast_eq_zero_iff c₁ p).mp h0
        have hg : p ∣ Nat.gcd c₁ p := Nat.dvd_gcd hd (dvd_refl p)
        rw [hc₁] at hg
        exact absurd (Nat.le_of_dvd (by decide) hg) (by linarith [hp.two_le])
      have hc₂_ne : (c₂ : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ c₂ := (ZMod.natCast_eq_zero_iff c₂ p).mp h0
        have hg : p ∣ Nat.gcd c₂ p := Nat.dvd_gcd hd (dvd_refl p)
        rw [hc₂] at hg
        exact absurd (Nat.le_of_dvd (by decide) hg) (by linarith [hp.two_le])
      set S : Finset (ZMod p) := Finset.univ.image (fun u : ZMod p => u ^ 2)
      have hScard : p + 1 ≤ 2 * S.card := zmod_squares_two_mul_card_ge
      let φ₁ : ZMod p → ZMod p := fun s => (c₁ : ZMod p) * s
      let φ₂ : ZMod p → ZMod p := fun s => (Q : ZMod p) - (c₃ : ZMod p) - (c₂ : ZMod p) * s
      have hφ₁ : Function.Injective φ₁ := fun _ _ h => mul_left_cancel₀ hc₁_ne h
      have hφ₂ : Function.Injective φ₂ := by
        intro s₁ s₂ h
        dsimp [φ₂] at h
        have hm : (c₂ : ZMod p) * (s₁ - s₂) = 0 := by linear_combination -h
        rcases mul_eq_zero.mp hm with hc0 | hsub
        · exact False.elim (hc₂_ne hc0)
        · exact sub_eq_zero.mp hsub
      set A : Finset (ZMod p) := S.image φ₁
      set B : Finset (ZMod p) := S.image φ₂
      have hA : A.card = S.card := Finset.card_image_of_injective S hφ₁
      have hB : B.card = S.card := Finset.card_image_of_injective S hφ₂
      have hunion : (A ∪ B).card ≤ p := by
        calc
          (A ∪ B).card ≤ (Finset.univ : Finset (ZMod p)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = p := by rw [Finset.card_univ, ZMod.card]
      have hinter_pos : 0 < (A ∩ B).card := by
        have hsum := Finset.card_union_add_card_inter A B
        omega
      rcases Finset.card_pos.mp hinter_pos with ⟨w, hw⟩
      rcases Finset.mem_inter.mp hw with ⟨hwA, hwB⟩
      rcases Finset.mem_image.mp hwA with ⟨s₁, hs₁S, rfl⟩
      rcases Finset.mem_image.mp hwB with ⟨s₂, hs₂S, hφ₂eq⟩
      rcases Finset.mem_image.mp hs₁S with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hs₂S with ⟨y, _, rfl⟩
      have hsum_zmod : ((c₃ * 1 ^ 2 + c₂ * y.val ^ 2 + c₁ * x.val ^ 2 : ℕ) : ZMod p) =
          (Q : ZMod p) := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        dsimp [φ₁, φ₂] at hφ₂eq
        linear_combination -hφ₂eq
      have hbase_mod : (c₃ * 1 ^ 2 + c₂ * y.val ^ 2 + c₁ * x.val ^ 2) % p = Q % p :=
        (ZMod.natCast_eq_natCast_iff' _ _ p).mp hsum_zmod
      have hcop3 : Nat.Coprime (c₃ * 1) p := by simpa using hc₃
      rcases lift_first_coord_odd_prime_pow hp hp_odd hcop3 hbase_mod m with ⟨b₃', _, hm⟩
      exact ⟨x.val, y.val, b₃', by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm⟩

theorem not_isTernaryDiagSurjectiveMod_two_seven_nine_fortyNine :
    ¬ IsTernaryDiagSurjectiveMod 2 7 9 49 := by
  intro hsurj
  rcases hsurj 21 with ⟨b₁, b₂, b₃, h49⟩
  have hmod7 : (2 * (b₁ % 7) ^ 2 + 2 * (b₃ % 7) ^ 2) % 7 = 0 := by
    have h7 : (2 * b₁ ^ 2 + 7 * b₂ ^ 2 + 9 * b₃ ^ 2) % 7 = 21 % 7 := by
      have hm : 2 * b₁ ^ 2 + 7 * b₂ ^ 2 + 9 * b₃ ^ 2 ≡ 21 [MOD 49] := h49
      exact hm.of_dvd (by decide : 7 ∣ 49)
    have hb1 : (b₁ ^ 2) % 7 = ((b₁ % 7) ^ 2) % 7 := Nat.pow_mod b₁ 2 7
    have hb3 : (b₃ ^ 2) % 7 = ((b₃ % 7) ^ 2) % 7 := Nat.pow_mod b₃ 2 7
    omega
  set r₁ := b₁ % 7
  set r₃ := b₃ % 7
  have hr₁ : r₁ < 7 := Nat.mod_lt _ (by decide)
  have hr₃ : r₃ < 7 := Nat.mod_lt _ (by decide)
  have hzero13 : r₁ = 0 ∧ r₃ = 0 := by
    interval_cases r₁ <;> interval_cases r₃ <;> first | exact ⟨rfl, rfl⟩ | exfalso; revert hmod7; decide
  have hd1 : 7 ∣ b₁ := Nat.dvd_of_mod_eq_zero hzero13.1
  have hd3 : 7 ∣ b₃ := Nat.dvd_of_mod_eq_zero hzero13.2
  rcases hd1 with ⟨q₁, rfl⟩
  rcases hd3 with ⟨q₃, rfl⟩
  have h49_red : (7 * ((b₂ % 7) ^ 2)) % 49 = 21 := by
    have hrew : 2 * (7 * q₁) ^ 2 + 7 * b₂ ^ 2 + 9 * (7 * q₃) ^ 2 =
        7 * b₂ ^ 2 + 49 * (2 * q₁ ^ 2 + 9 * q₃ ^ 2) := by ring
    rw [hrew, Nat.add_mul_mod_self_left] at h49
    have hb2_7 : (7 * b₂ ^ 2) % 49 = 7 * ((b₂ ^ 2) % 7) := by
      simpa using Nat.mul_mod_mul_left 7 (b₂ ^ 2) 7
    have hb2_pow : (b₂ ^ 2) % 7 = ((b₂ % 7) ^ 2) % 7 := Nat.pow_mod b₂ 2 7
    have hb2_red : (7 * ((b₂ % 7) ^ 2)) % 49 = 7 * (((b₂ % 7) ^ 2) % 7) := by
      simpa using Nat.mul_mod_mul_left 7 ((b₂ % 7) ^ 2) 7
    omega
  set r₂ := b₂ % 7
  have hr₂ : r₂ < 7 := Nat.mod_lt _ (by decide)
  interval_cases r₂ <;> revert h49_red <;> decide

theorem not_isTernaryDiagSurjectiveMod_one_two_fifteen_twentyFive :
    ¬ IsTernaryDiagSurjectiveMod 1 2 15 25 := by
  intro hsurj
  rcases hsurj 5 with ⟨b₁, b₂, b₃, h25⟩
  have hmod5 : ((b₁ % 5) ^ 2 + 2 * (b₂ % 5) ^ 2) % 5 = 0 := by
    have h5 : (1 * b₁ ^ 2 + 2 * b₂ ^ 2 + 15 * b₃ ^ 2) % 5 = 5 % 5 := by
      have hm : 1 * b₁ ^ 2 + 2 * b₂ ^ 2 + 15 * b₃ ^ 2 ≡ 5 [MOD 25] := h25
      exact hm.of_dvd (by decide : 5 ∣ 25)
    have hb1 : (b₁ ^ 2) % 5 = ((b₁ % 5) ^ 2) % 5 := Nat.pow_mod b₁ 2 5
    have hb2 : (b₂ ^ 2) % 5 = ((b₂ % 5) ^ 2) % 5 := Nat.pow_mod b₂ 2 5
    omega
  set r₁ := b₁ % 5
  set r₂ := b₂ % 5
  have hr₁ : r₁ < 5 := Nat.mod_lt _ (by decide)
  have hr₂ : r₂ < 5 := Nat.mod_lt _ (by decide)
  have hzero12 : r₁ = 0 ∧ r₂ = 0 := by
    interval_cases r₁ <;> interval_cases r₂ <;> first | exact ⟨rfl, rfl⟩ | exfalso; revert hmod5; decide
  rcases Nat.dvd_of_mod_eq_zero hzero12.1 with ⟨q₁, rfl⟩
  rcases Nat.dvd_of_mod_eq_zero hzero12.2 with ⟨q₂, rfl⟩
  have h25_red : (15 * ((b₃ % 5) ^ 2)) % 25 = 5 := by
    have hrew : 1 * (5 * q₁) ^ 2 + 2 * (5 * q₂) ^ 2 + 15 * b₃ ^ 2 =
        15 * b₃ ^ 2 + 25 * (q₁ ^ 2 + 2 * q₂ ^ 2) := by ring
    rw [hrew, Nat.add_mul_mod_self_left] at h25
    have hb3_5 : (15 * b₃ ^ 2) % 25 = 5 * ((3 * b₃ ^ 2) % 5) := by
      have : 15 * b₃ ^ 2 = 5 * (3 * b₃ ^ 2) := by ring
      rw [this]
      simpa using Nat.mul_mod_mul_left 5 (3 * b₃ ^ 2) 5
    have hb3_pow : (b₃ ^ 2) % 5 = ((b₃ % 5) ^ 2) % 5 := Nat.pow_mod b₃ 2 5
    have hb3_red : (15 * ((b₃ % 5) ^ 2)) % 25 = 5 * ((3 * (b₃ % 5) ^ 2) % 5) := by
      have : 15 * ((b₃ % 5) ^ 2) = 5 * (3 * (b₃ % 5) ^ 2) := by ring
      rw [this]
      simpa using Nat.mul_mod_mul_left 5 (3 * (b₃ % 5) ^ 2) 5
    omega
  set r₃ := b₃ % 5
  have hr₃ : r₃ < 5 := Nat.mod_lt _ (by decide)
  interval_cases r₃ <;> revert h25_red <;> decide

/-- **Exact All-Prime Local Universality Classification of Weight-`18` `(2, 7, 9)`**:
Across all primes `p`, `2 b₁^2 + 7 b₂^2 + 9 b₃^2` surjects onto `ℤ/p^k ℤ` for all `k : ℕ` if and
only if `p ≠ 7`. -/
theorem isTernaryDiagSurjectiveMod_two_seven_nine_prime_pow_iff {p : ℕ} (hp : p.Prime) :
    (∀ k : ℕ, IsTernaryDiagSurjectiveMod 2 7 9 (p ^ k)) ↔ p ≠ 7 := by
  constructor
  · intro hall h7
    subst h7
    exact not_isTernaryDiagSurjectiveMod_two_seven_nine_fortyNine (hall 2)
  · intro hne7
    rcases hp.eq_two_or_odd with rfl | hp_odd
    · exact isTernaryDiagSurjectiveMod_two_odd_two_pow (by decide) (by decide) (by decide)
    · by_cases hp3 : p = 3
      · subst hp3
        exact isTernaryDiagSurjectiveMod_odd_prime_pow_of_seeds Nat.prime_three (by decide)
          (by decide)
      · have hc2 : Nat.Coprime 2 p :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd => by
            rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
        have hc7 : Nat.Coprime 7 p :=
          (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr fun hd => by
            rcases hp.eq_one_or_self_of_dvd 7 hd with h | h <;> omega
        have hc3 : Nat.Coprime 3 p :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun hd => by
            rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
        have hc9 : Nat.Coprime 9 p := by simpa using hc3.mul_left hc3
        exact isTernaryDiagSurjectiveMod_odd_prime_pow_of_coprime hp hp_odd hc2 hc7 hc9

/-- **Exact All-Prime Local Universality Classification of Weight-`18` `(1, 2, 15)`**:
Across all primes `p`, `b₁^2 + 2 b₂^2 + 15 b₃^2` surjects onto `ℤ/p^k ℤ` for all `k : ℕ` if and
only if `p ≠ 5`. -/
theorem isTernaryDiagSurjectiveMod_one_two_fifteen_prime_pow_iff {p : ℕ} (hp : p.Prime) :
    (∀ k : ℕ, IsTernaryDiagSurjectiveMod 1 2 15 (p ^ k)) ↔ p ≠ 5 := by
  constructor
  · intro hall h5
    subst h5
    exact not_isTernaryDiagSurjectiveMod_one_two_fifteen_twentyFive (hall 2)
  · intro hne5
    rcases hp.eq_two_or_odd with rfl | hp_odd
    · intro k
      exact isTernaryDiagSurjectiveMod_swap_first_two
        (isTernaryDiagSurjectiveMod_two_odd_two_pow (c₂ := 1) (c₃ := 15)
          (by decide) (by decide) (by decide) k)
    · by_cases hp3 : p = 3
      · subst hp3
        exact isTernaryDiagSurjectiveMod_odd_prime_pow_of_seeds Nat.prime_three (by decide)
          (by decide)
      · have hc1 : Nat.Coprime 1 p := Nat.coprime_one_left p
        have hc2 : Nat.Coprime 2 p :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd => by
            rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
        have hc3 : Nat.Coprime 3 p :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun hd => by
            rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
        have hc5 : Nat.Coprime 5 p :=
          (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr fun hd => by
            rcases hp.eq_one_or_self_of_dvd 5 hd with h | h <;> omega
        have hc15 : Nat.Coprime 15 p := by simpa using hc3.mul_left hc5
        exact isTernaryDiagSurjectiveMod_odd_prime_pow_of_coprime hp hp_odd hc1 hc2 hc15

/-- **Complementary All-Prime Coverage by the Two Weight-`18` Seven-Octahedral Genus Forms**:
For every prime `p : ℕ` and every exponent `k : ℕ`, at least one of `(2, 7, 9)` and `(1, 2, 15)` is
surjective modulo `p ^ k` (and both are surjective modulo `2 ^ k`). -/
theorem weight_eighteen_genus_pair_covers_all_prime_powers {p : ℕ} (hp : p.Prime) :
    (∀ k : ℕ, IsTernaryDiagSurjectiveMod 2 7 9 (p ^ k)) ∨
      (∀ k : ℕ, IsTernaryDiagSurjectiveMod 1 2 15 (p ^ k)) := by
  by_cases hp7 : p = 7
  · right
    exact (isTernaryDiagSurjectiveMod_one_two_fifteen_prime_pow_iff hp).mpr (by omega)
  · left
    exact (isTernaryDiagSurjectiveMod_two_seven_nine_prime_pow_iff hp).mpr hp7

/-! ## Section 3: Single-Stage Shift Overflow, Two-Stage Micro-Scale Escape, and `T_0 = 0` Collapse -/

/-- **Single-Stage Congruence-Shift Archimedean Overflow**:
For every `a ≥ 1`, a full period `0 ≤ z < 4a` of a single shift `O_z` modulo `4a` strictly exceeds
the entire quadratic band `8 O_a + 4 a^3`: at `z = 4a - 1`,
`8 O_a + 4 a^3 + 7 ≤ O_{4a - 1}`. -/
theorem single_stage_octahedral_shift_overflow {a : ℕ} (ha : 1 ≤ a) :
    8 * octahedralNumber a + 4 * a ^ 3 + 7 ≤ octahedralNumber (4 * a - 1) := by
  rcases Nat.exists_eq_add_of_le ha with ⟨d, hda⟩
  have ha_eq : a = d + 1 := by omega
  subst ha_eq
  have hsub : 4 * (d + 1) - 1 = 4 * d + 3 := by omega
  rw [hsub]
  have ho1 := three_mul_octahedralNumber (d + 1)
  have ho2 := three_mul_octahedralNumber (4 * d + 3)
  have h3le : 3 * (8 * octahedralNumber (d + 1) + 4 * (d + 1) ^ 3 + 7) ≤
      3 * octahedralNumber (4 * d + 3) := by
    have hdiff : 3 * octahedralNumber (4 * d + 3) =
        3 * (8 * octahedralNumber (d + 1) + 4 * (d + 1) ^ 3 + 7) +
          (100 * d ^ 3 + 204 * d ^ 2 + 128 * d) := by
      calc
        3 * octahedralNumber (4 * d + 3)
            = (4 * d + 3) * (2 * (4 * d + 3) ^ 2 + 1) := ho2
        _ = 8 * ((d + 1) * (2 * (d + 1) ^ 2 + 1)) + 12 * (d + 1) ^ 3 + 21 +
              (100 * d ^ 3 + 204 * d ^ 2 + 128 * d) := by ring
        _ = 8 * (3 * octahedralNumber (d + 1)) + 12 * (d + 1) ^ 3 + 21 +
              (100 * d ^ 3 + 204 * d ^ 2 + 128 * d) := by rw [ho1]
        _ = 3 * (8 * octahedralNumber (d + 1) + 4 * (d + 1) ^ 3 + 7) +
              (100 * d ^ 3 + 204 * d ^ 2 + 128 * d) := by ring
    omega
  omega

/-- **Two-Stage Octahedral Micro-Scale Congruence Escape (`O_{N % 4} ≤ 19`)**:
For every `N : ℕ`, `O_{N % 4} ≡ N (mod 4)` with `O_{N % 4} ≤ 19`, and for every `k : ℕ`,
`4 ∣ O_{4k}`. This decouples modulo-`4` reduction (cost `≤ 19`) from modulo-`a` shift selection
`O_{4k}`. -/
theorem two_stage_octahedral_micro_escape (N k : ℕ) :
    octahedralNumber (N % 4) % 4 = N % 4 ∧
      octahedralNumber (N % 4) ≤ 19 ∧
      4 ∣ octahedralNumber (4 * k) := by
  set r := N % 4
  have hr : r < 4 := Nat.mod_lt _ (by decide)
  refine ⟨?_, ?_, ?_⟩
  · interval_cases r <;> decide
  · interval_cases r <;> decide
  · have h3 := three_mul_octahedralNumber (4 * k)
    have hcop : Nat.Coprime 4 3 := by decide
    refine hcop.dvd_of_dvd_mul_left ?_
    rw [h3]
    exact ⟨k * (2 * (4 * k) ^ 2 + 1), by ring⟩

theorem isSumOfOctahedral_add {s₁ s₂ N₁ N₂ : ℕ}
    (h₁ : IsSumOfOctahedral s₁ N₁) (h₂ : IsSumOfOctahedral s₂ N₂) :
    IsSumOfOctahedral (s₁ + s₂) (N₁ + N₂) := by
  rcases h₁ with ⟨x₁, rfl⟩
  rcases h₂ with ⟨x₂, rfl⟩
  refine ⟨Fin.append x₁ x₂, ?_⟩
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

theorem isSumOfTetrahedral_add {s₁ s₂ N₁ N₂ : ℕ}
    (h₁ : IsSumOfTetrahedral s₁ N₁) (h₂ : IsSumOfTetrahedral s₂ N₂) :
    IsSumOfTetrahedral (s₁ + s₂) (N₁ + N₂) := by
  rcases h₁ with ⟨x₁, rfl⟩
  rcases h₂ with ⟨x₂, rfl⟩
  refine ⟨Fin.append x₁ x₂, ?_⟩
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- **Unconditional Ten-Octahedral Two-Stage Shifted Cubic-Band Representation**:
For all `r, k, a, M : ℕ` with `M ≤ a^2`, `O_r + O_{4k} + 8 O_a + 4 a · M` is unconditionally a sum
of at most `10` octahedral numbers. -/
theorem isSumOfOctahedral_ten_of_two_stage_band (r k : ℕ) {a M : ℕ} (hM : M ≤ a ^ 2) :
    IsSumOfOctahedral 10
      (octahedralNumber r + octahedralNumber (4 * k) + (8 * octahedralNumber a + 4 * a * M)) := by
  have h2 : IsSumOfOctahedral 2 (octahedralNumber r + octahedralNumber (4 * k)) :=
    ⟨![r, 4 * k], by simp [Fin.sum_univ_two]⟩
  exact isSumOfOctahedral_add h2 (isSumOfOctahedral_eight_of_cubic_band hM)

/-- **Boundary-Collapse (`T_0 = 0`) Five-Tetrahedral Divisible Odd-Fiber Family**:
Specializing `b₃ = a` in the `6`-tetrahedral odd-fiber identity collapses `T(comp(a, a)) = T_0 = 0`,
yielding `5`-tetrahedral representations of `(2a + 1)(a(a + 1) + Δ_{b₁} + Δ_{b₂})` for all
`b₁, b₂ ≤ a`. -/
theorem isSumOfTetrahedral_five_of_odd_fiber_collapse {a b₁ b₂ : ℕ}
    (hb₁ : b₁ ≤ a) (hb₂ : b₂ ≤ a) :
    IsSumOfTetrahedral 5
      ((2 * a + 1) * (a * (a + 1) + triangularNumber b₁ + triangularNumber b₂)) := by
  refine ⟨![a + b₁, tetrahedralCompanionIndex a b₁,
            a + b₂, tetrahedralCompanionIndex a b₂, 2 * a], ?_⟩
  have h6 := six_tetrahedral_odd_fiber_factorization hb₁ hb₂ (le_rfl : a ≤ a)
  have hcomp0 : tetrahedralCompanionIndex a a = 0 := by simp [tetrahedralCompanionIndex]
  rw [hcomp0, tetrahedralNumber_zero, Nat.add_zero] at h6
  have h2a : a + a = 2 * a := by ring
  rw [h2a] at h6
  have htr : 2 * triangularNumber a = a * (a + 1) := two_mul_triangularNumber a
  have hsum5 : ∀ f : Fin 5 → ℕ,
      (∑ i : Fin 5, f i) = (f 0 + f 1) + (f 2 + f 3) + f 4 := by
    intro f; rw [Fin.sum_univ_five]; ring
  rw [hsum5]
  dsimp
  rw [h6]
  linarith [show (2 * a + 1) * (triangularNumber a + triangularNumber b₁ +
      triangularNumber b₂ + triangularNumber a) =
      (2 * a + 1) * (2 * triangularNumber a + triangularNumber b₁ + triangularNumber b₂) by ring,
    congrArg ((2 * a + 1) * ·)
      (show 2 * triangularNumber a + triangularNumber b₁ + triangularNumber b₂ =
        a * (a + 1) + triangularNumber b₁ + triangularNumber b₂ by linarith)]

/-- **Shifted Six-Tetrahedral Boundary-Collapse Family**:
Adding any leading `T_z` to the single-collapse odd-fiber family yields `6`-tetrahedral
representations across `T_z + (2a + 1)(a(a + 1) + Δ_{b₁} + Δ_{b₂})`. -/
theorem isSumOfTetrahedral_six_of_shifted_odd_fiber_collapse (z : ℕ) {a b₁ b₂ : ℕ}
    (hb₁ : b₁ ≤ a) (hb₂ : b₂ ≤ a) :
    IsSumOfTetrahedral 6
      (tetrahedralNumber z +
        (2 * a + 1) * (a * (a + 1) + triangularNumber b₁ + triangularNumber b₂)) := by
  have h1 : IsSumOfTetrahedral 1 (tetrahedralNumber z) := ⟨![z], by simp⟩
  have h15 : 1 + 5 = 6 := rfl
  rw [← h15]
  exact isSumOfTetrahedral_add h1 (isSumOfTetrahedral_five_of_odd_fiber_collapse hb₁ hb₂)

/-- **Double Boundary-Collapse (`2 × T_0 = 0`) Shifted Five-Tetrahedral Family**:
Specializing `b₂ = b₃ = a` drops two `T_0 = 0` terms simultaneously, yielding unconditional
`5`-tetrahedral representations of `T_z + (2a + 1)(3 Δ_a + Δ_b)` for all `z, a : ℕ` and `b ≤ a`. -/
theorem isSumOfTetrahedral_five_of_shifted_double_collapse (z : ℕ) {a b : ℕ} (hb : b ≤ a) :
    IsSumOfTetrahedral 5
      (tetrahedralNumber z + (2 * a + 1) * (3 * triangularNumber a + triangularNumber b)) := by
  refine ⟨![z, a + b, tetrahedralCompanionIndex a b, 2 * a, 2 * a], ?_⟩
  have h6 := six_tetrahedral_odd_fiber_factorization hb (le_rfl : a ≤ a) (le_rfl : a ≤ a)
  have hcomp0 : tetrahedralCompanionIndex a a = 0 := by simp [tetrahedralCompanionIndex]
  rw [hcomp0, tetrahedralNumber_zero, Nat.add_zero] at h6
  have h2a : a + a = 2 * a := by ring
  rw [h2a] at h6
  have hsum5 : ∀ f : Fin 5 → ℕ,
      (∑ i : Fin 5, f i) = f 0 + ((f 1 + f 2) + f 3 + f 4) := by
    intro f; rw [Fin.sum_univ_five]; ring
  rw [hsum5]
  dsimp
  rw [h6]
  ring

/-! ## Section 4: Pure-Kernel Exact Six-Octahedral Exceptions and `N ≤ 600` Cutoff Certification -/

/-- The `12` exact six-octahedral non-representable natural numbers (`OEIS A000798` candidates;
certified below to be the complete exception set across `0 ≤ N ≤ 600`). -/
def sixOctahedralExceptions : Finset ℕ :=
  {17, 35, 55, 61, 73, 79, 80, 200, 206, 213, 225, 309}

private def tetFiveChunkA : List ℕ := [
  0, 1, 17, 273, 2, 33, 529, 8465, 34, 545, 3, 49, 785, 12561, 50,
  801, 12817, 205073, 802, 12833, 4, 65, 1041, 16657, 66, 1057, 16913, 270609, 1058, 16929,
  67, 1073, 17169, 274705, 1074, 5, 81, 1297, 20753, 82, 68, 1089, 17425, 1314, 1090,
  83, 1329, 21265, 17442, 1330, 1091, 17457, 279313, 21282, 17458, 84, 6, 97, 1553, 1346,
  98, 1569, 25105, 21538, 1570, 1347, 99, 1585, 25361, 21554, 85, 1361, 21777, 348433, 1362,
  1348
]

private def tetFiveChunkB : List ℕ := [
  100, 1601, 25617, 21570, 1602, 25633, 410129, 345122, 7, 113, 1809, 28945, 114, 1825, 1364,
  101, 1617, 25873, 115, 1841, 1604, 25665, 1842, 29473, 25666, 1619, 25905, 414481, 116, 1857,
  29713, 475409, 1858, 29729, 21828, 1620, 102, 1633, 1859, 29745, 1634, 26145, 29746, 117, 8,
  129, 2065, 1874, 130, 2081, 1621, 25937, 2082, 1875, 131, 2097, 1636, 26177, 2098, 33569,
  26178, 418849, 33570, 1876, 132, 2113, 33809, 30018, 2114, 33825, 25940, 1637, 26193, 30019, 2115,
  33841
]

private def tetFiveChunkC : List ℕ := [
  26180, 418881, 1877, 133, 2129, 34065, 30034, 2130, 2116, 33857, 541713, 34082, 33858, 9, 145,
  2321, 119, 146, 2337, 37393, 1906, 2338, 37409, 147, 134, 2145, 1907, 2354, 2146, 34337,
  30514, 37666, 34338, 148, 2369, 37905, 1908, 2370, 2133, 34129, 30530, 37922, 34130, 2371, 2148,
  34369, 30531, 37938, 149, 2385, 38161, 1909, 135, 2161, 34577, 30546, 2162, 34593, 2387, 2149,
  34385, 30547, 2163, 34609, 34372, 549953, 34610, 553761, 10, 161, 2577, 41233, 162, 2593, 41489,
  663825
]

private def tetFiveChunkD : List ℕ := [
  2594, 41505, 163, 2609, 2150, 34401, 2610, 2389, 38225, 611601, 41762, 2165, 164, 2625, 42001,
  34642, 2626, 42017, 34389, 550225, 42018, 151, 2417, 38673, 1911, 2418, 38689, 165, 2641, 42257,
  676113, 2642, 2628, 42049, 30579, 42274, 42050, 2643, 42289, 34405, 550481, 2420, 38721, 619537, 30580,
  38722, 34645, 2644, 166, 2657, 42513, 42306, 2658, 42529, 680465, 676898, 2421, 152, 11, 177,
  2833, 2434, 178, 2849, 45585, 38946, 2850, 2435, 179, 2865, 45841, 38962, 2866, 45857, 733713,
  623394
]

private def tetFiveChunkE : List ℕ := [
  167, 2673, 180, 2881, 2674, 42785, 2882, 2661, 42577, 681233, 2675, 42801, 2883, 46129, 42802,
  38741, 2437, 181, 2897, 46353, 2676, 2898, 2884, 46145, 42818, 46370, 153, 2449, 2662, 2423,
  2450, 39201, 42594, 38770, 39202, 2677, 168, 2689, 182, 2913, 2690, 43041, 2914, 46625, 43042,
  42835, 2691, 43057, 2915, 46641, 43058, 38997, 2901, 46417, 742673, 42836, 2692, 43073, 2916, 46657,
  12, 193, 3089, 49425, 194, 3105, 183, 2929, 3106, 49697, 195, 3121, 49937, 2917, 3122,
  49953
]

private def tetFiveChunkF : List ℕ := [
  2931, 46897, 49954, 799265, 196, 169, 2705, 43281, 3138, 2706, 2932, 46913, 50210, 43298, 3139,
  2707, 2694, 43105, 2918, 197, 3153, 50449, 46690, 3154, 3140, 2708, 184, 2945, 47121, 3155,
  2946, 47137, 46677, 50482, 2455, 39281, 2947, 47153, 39282, 3156, 198, 3169, 50705, 50498, 3170,
  50721, 2948, 47169, 50722, 50499, 3171, 50737, 811793, 46693, 3157, 50513, 47171, 754737, 50514, 50500,
  170, 2721, 43537, 696593, 2722, 43553, 47172, 754753, 199, 3185, 2723, 185, 2961, 47377, 2935,
  13
]

private def tetFiveChunkG : List ℕ := [
  209, 3345, 3187, 210, 3361, 2963, 2950, 3362, 53793, 211, 3377, 54033, 3188, 3378, 54049,
  2964, 47425, 54050, 46964, 212, 3393, 54289, 51011, 3394, 54305, 47427, 47204, 3189, 200, 3201,
  2965, 47441, 3202, 51233, 213, 3409, 54545, 51027, 3410, 3396, 2726, 43617, 54562, 54338, 3411,
  54577, 873233, 51028, 3204, 2712, 186, 2977, 47633, 43394, 2978, 214, 3425, 54801, 47650, 3426,
  2979, 47665, 51029, 3205, 51281, 3427, 54833, 51282, 2727, 3413, 2980, 47681, 43634, 201, 3217,
  3428
]

private def tetFiveChunkH : List ℕ := [
  3191, 3218, 51489, 2967, 47473, 51490, 46967, 215, 3441, 2981, 47697, 3442, 55073, 47698, 3429,
  54865, 877841, 3443, 2713, 43409, 51060, 55090, 43410, 47476, 54867, 877873, 694562, 3444, 14, 225,
  3601, 57617, 226, 3617, 57873, 3430, 3618, 57889, 227, 3633, 187, 2993, 3634, 216, 3457,
  55313, 58146, 3458, 228, 3649, 2995, 47921, 202, 3233, 51729, 54884, 3234, 51745, 3651, 58417,
  2996, 47937, 3235, 229, 3665, 58641, 51762, 3666, 3652
]

private def octSevenChunkA : List ℕ := [
  0, 1, 17, 273, 4369, 69905, 2, 33, 529, 8465, 135441, 2167057, 34, 545, 8721,
  139537, 2232593, 35721489, 546, 3, 49, 785, 12561, 200977, 8738, 50, 801, 12817, 205073, 3281169,
  139810, 802, 12833, 205329, 3285265, 52564241, 2236962, 12834, 51, 817, 13073, 209169, 3346705, 205346, 4,
  65, 1041, 16657, 266513, 4264209, 66, 1057, 16913, 270609, 4329745, 69275921, 1058, 819, 13105, 209681,
  3354897, 53678353, 16930, 67, 1073, 17169, 274705, 4395281, 270882, 1074, 17185, 274961, 4399377, 70390033, 4334114,
  17186
]

private def octSevenChunkB : List ℕ := [
  13107, 209713, 3355409, 53686545, 69345826, 274978, 1075, 17201, 275217, 5, 81, 1297, 68, 1089, 17425,
  82, 1313, 21009, 1090, 17441, 279057, 1314, 21025, 336401, 17442, 17203, 275249, 21026, 83, 1329,
  21265, 1091, 17457, 279313, 1330, 21281, 340497, 17458, 279329, 4469265, 21282, 340513, 5448209, 279330, 275251,
  4404017, 340514, 1331, 21297, 340753, 17459, 279345, 4469521, 84, 1345, 21521, 1092, 17473, 279569, 1346,
  21537, 344593, 17474, 279585, 4473361, 21538, 21299, 340785, 279586, 279347, 6, 97, 1553, 24849, 397585,
  17475
]

private def octSevenChunkC : List ℕ := [
  98, 1569, 25105, 401681, 6426897, 279602, 1570, 25121, 401937, 340787, 5452593, 4473634, 25122, 99, 1585,
  25361, 405777, 6492433, 85, 1361, 21777, 1348, 21569, 345105, 1362, 21793, 348689, 21570, 345121, 5521937,
  21794, 348705, 1587, 25393, 406289, 6500625, 348706, 1363, 100, 1601, 25617, 409873, 6557969, 21810, 1602,
  25633, 410129, 6562065, 104993041, 348962, 25634, 25395, 406321, 6501137, 104018193, 5583394, 21811, 1603, 25649, 410385,
  6566161, 105058577, 1364, 21825, 349201, 21572, 345153, 5522449, 21826, 349217, 406323, 345154, 5522465, 88359441, 349218,
  348979
]

private def octSevenChunkD : List ℕ := [
  25651, 410417, 6566673, 7, 113, 1809, 1604, 25665, 410641, 114, 1825, 29201, 25666, 410657, 6570513,
  1826, 29217, 467473, 410658, 410419, 6566705, 29218, 115, 1841, 29457, 25667, 410673, 1365, 1842, 29473,
  21828, 349249, 5587985, 21842, 29474, 471585, 349250, 5588001, 6566707, 349474, 471586, 1843, 29489, 471825, 410675,
  6570801, 21843, 116, 1857, 29713, 25668, 410689, 349490, 1858, 29729, 475665, 410690, 6571041, 5591842, 29730,
  29491, 471857, 7549713, 6570803, 102, 1633, 1859, 29745, 475921, 410691, 1634, 26145, 29746, 475937, 349252,
  5588033
]

private def octSevenChunkE : List ℕ := [
  26146, 418337, 475938, 471859, 7549745, 120795921, 418338, 1635, 26161, 29747, 475953, 7615249, 117, 1873, 29969,
  1860, 29761, 476177, 1874, 29985, 479761, 29762, 476193, 7619089, 29986, 479777, 26163, 418609, 475955, 7615281,
  479778, 1875, 1636, 26177, 29763, 476209, 21845, 30002, 26178, 418849, 8, 129, 2065, 33041, 528657,
  418611, 130, 2081, 33297, 532753, 30003, 26179, 2082, 33313, 533009, 349523, 1876, 30017, 33314, 131,
  2097, 33553, 30018, 480289, 533026, 2098, 33569, 537105, 480290, 480051, 418867, 33570, 537121, 118, 1889,
  30225
]

private def octSevenChunkF : List ℕ := [
  26180, 418881, 2099, 1890, 30241, 483857, 418882, 6702113, 132, 2113, 33809, 540945, 8655121, 6701875, 2114,
  33825, 1891, 30257, 484113, 418883, 33826, 1877, 30033, 480529, 30020, 480321, 541218, 2115, 33841, 541457,
  480322, 7685153, 8659490, 33842, 541473, 30259, 484145, 7746321, 6702131, 541474, 30035, 1892, 30273, 484369, 418884,
  349525, 33843, 30274, 484385, 133, 2129, 34065, 2116, 33857, 541713, 2130, 34081, 545297, 1638, 26209,
  30275, 34082, 545313, 8725009, 26210, 30036, 480577, 545314, 2131, 34097, 545553, 33859, 541745, 8667921, 34098,
  545569
]

private def octSevenChunkG : List ℕ := [
  8729105, 26211, 419377, 484403, 545570, 8729121, 119, 1905, 30481, 30276, 484417, 34099, 1906, 30497, 487953,
  484418, 7750689, 2132, 34113, 545809, 33860, 541761, 8668177, 34114, 545825, 1907, 30513, 488209, 484419, 545826,
  30037, 30514, 488225, 9, 145, 2321, 37137, 594193, 9507089, 146, 2337, 37393, 598289, 9572625, 30515,
  2338, 37409, 598545, 9576721, 480595, 1908, 30529, 147, 2353, 37649, 602385, 30530, 488481, 2354, 37665,
  602641, 34116, 545857, 488243, 37666, 602657, 9642513, 1894, 30305, 30531, 488497, 2355, 37681, 30306, 484897,
  488498
]

private def octSevenChunkH : List ℕ := [
  7815969, 148, 2369, 37905, 606481, 9703697, 7811891, 2370, 37921, 606737, 30307, 484913, 488499, 37922, 37683,
  1909, 30545, 488721, 30532, 488513, 2371, 37937, 606993, 9711889, 488514, 7816225, 37938, 607009, 9712145, 484915,
  7758641, 7815987, 607010, 602931, 30547, 30308, 484929, 488515, 7816241, 37939, 607025, 484930, 149, 135, 2161,
  2372, 37953, 607249, 2386, 2162, 34593, 37954, 26214, 419425, 38178, 34594, 553505, 607266, 419426, 30548,
  488769, 2387, 2163, 34609, 37955, 607281, 9716497, 38194, 34610
]

private def decodeTetFive (c : ℕ) : ℕ :=
  tetrahedralNumber (c % 16) +
    tetrahedralNumber ((c / 16) % 16) +
    tetrahedralNumber ((c / 256) % 16) +
    tetrahedralNumber ((c / 4096) % 16) +
    tetrahedralNumber ((c / 65536) % 16)

private def decodeOctSix (c : ℕ) : ℕ :=
  octahedralNumber (c % 16) +
    octahedralNumber ((c / 16) % 16) +
    octahedralNumber ((c / 256) % 16) +
    octahedralNumber ((c / 4096) % 16) +
    octahedralNumber ((c / 65536) % 16) +
    octahedralNumber ((c / 1048576) % 16)

private def decodeOctSeven (c : ℕ) : ℕ :=
  decodeOctSix c + octahedralNumber ((c / 16777216) % 16)

private def isSixOctExceptionBool (n : ℕ) : Bool :=
  n == 17 || n == 35 || n == 55 || n == 61 || n == 73 || n == 79 ||
    n == 80 || n == 200 || n == 206 || n == 213 || n == 225 || n == 309

private def checkTetPackedFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | n, c :: cs => (decodeTetFive c == n) && checkTetPackedFrom (n + 1) cs

private def checkOctPackedFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | n, c :: cs =>
      (decodeOctSeven c == n) &&
        (isSixOctExceptionBool n || ((c / 16777216) % 16 == 0)) &&
        checkOctPackedFrom (n + 1) cs

private theorem lookup_tetPackedFrom :
    ∀ {start : ℕ} {cs : List ℕ},
      checkTetPackedFrom start cs = true →
      ∀ {N : ℕ}, start ≤ N → N < start + cs.length →
      ∃ c : ℕ, decodeTetFive c = N
  | _, [], _, _, _, hlt => by simp at hlt; omega
  | start, c :: cs, hchk, N, hlo, hhi => by
      simp only [checkTetPackedFrom, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases eq_or_lt_of_le hlo with rfl | hgt
      · exact ⟨c, hchk.1⟩
      · exact lookup_tetPackedFrom hchk.2 (Nat.succ_le_of_lt hgt)
          (by simp at hhi; omega)

private theorem lookup_octPackedFrom :
    ∀ {start : ℕ} {cs : List ℕ},
      checkOctPackedFrom start cs = true →
      ∀ {N : ℕ}, start ≤ N → N < start + cs.length →
      ∃ c : ℕ, decodeOctSeven c = N ∧
        (isSixOctExceptionBool N = true ∨ (c / 16777216) % 16 = 0)
  | _, [], _, _, _, hlt => by simp at hlt; omega
  | start, c :: cs, hchk, N, hlo, hhi => by
      simp only [checkOctPackedFrom, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
      rcases eq_or_lt_of_le hlo with rfl | hgt
      · exact ⟨c, hchk.1.1, hchk.1.2⟩
      · exact lookup_octPackedFrom hchk.2 (Nat.succ_le_of_lt hgt)
          (by simp at hhi; omega)

private theorem tetFiveChunkA_valid :
    checkTetPackedFrom 0 tetFiveChunkA = true ∧ tetFiveChunkA.length = 76 := by
  decide

private theorem tetFiveChunkB_valid :
    checkTetPackedFrom 76 tetFiveChunkB = true ∧ tetFiveChunkB.length = 76 := by
  decide

private theorem tetFiveChunkC_valid :
    checkTetPackedFrom 152 tetFiveChunkC = true ∧ tetFiveChunkC.length = 76 := by
  decide

private theorem tetFiveChunkD_valid :
    checkTetPackedFrom 228 tetFiveChunkD = true ∧ tetFiveChunkD.length = 76 := by
  decide

private theorem tetFiveChunkE_valid :
    checkTetPackedFrom 304 tetFiveChunkE = true ∧ tetFiveChunkE.length = 76 := by
  decide

private theorem tetFiveChunkF_valid :
    checkTetPackedFrom 380 tetFiveChunkF = true ∧ tetFiveChunkF.length = 76 := by
  decide

private theorem tetFiveChunkG_valid :
    checkTetPackedFrom 456 tetFiveChunkG = true ∧ tetFiveChunkG.length = 76 := by
  decide

private theorem tetFiveChunkH_valid :
    checkTetPackedFrom 532 tetFiveChunkH = true ∧ tetFiveChunkH.length = 69 := by
  decide

private theorem octSevenChunkA_valid :
    checkOctPackedFrom 0 octSevenChunkA = true ∧ octSevenChunkA.length = 76 := by
  decide

private theorem octSevenChunkB_valid :
    checkOctPackedFrom 76 octSevenChunkB = true ∧ octSevenChunkB.length = 76 := by
  decide

private theorem octSevenChunkC_valid :
    checkOctPackedFrom 152 octSevenChunkC = true ∧ octSevenChunkC.length = 76 := by
  decide

private theorem octSevenChunkD_valid :
    checkOctPackedFrom 228 octSevenChunkD = true ∧ octSevenChunkD.length = 76 := by
  decide

private theorem octSevenChunkE_valid :
    checkOctPackedFrom 304 octSevenChunkE = true ∧ octSevenChunkE.length = 76 := by
  decide

private theorem octSevenChunkF_valid :
    checkOctPackedFrom 380 octSevenChunkF = true ∧ octSevenChunkF.length = 76 := by
  decide

private theorem octSevenChunkG_valid :
    checkOctPackedFrom 456 octSevenChunkG = true ∧ octSevenChunkG.length = 76 := by
  decide

private theorem octSevenChunkH_valid :
    checkOctPackedFrom 532 octSevenChunkH = true ∧ octSevenChunkH.length = 69 := by
  decide

private theorem lookup_tetFive_le_sixHundred {N : ℕ} (hN : N ≤ 600) :
    ∃ c : ℕ, decodeTetFive c = N := by
  by_cases hA : N < 76
  · exact lookup_tetPackedFrom tetFiveChunkA_valid.1 (Nat.zero_le N) (by rw [tetFiveChunkA_valid.2]; omega)
  · by_cases hB : N < 152
    · exact lookup_tetPackedFrom tetFiveChunkB_valid.1 (by omega) (by rw [tetFiveChunkB_valid.2]; omega)
    · by_cases hC : N < 228
      · exact lookup_tetPackedFrom tetFiveChunkC_valid.1 (by omega) (by rw [tetFiveChunkC_valid.2]; omega)
      · by_cases hD : N < 304
        · exact lookup_tetPackedFrom tetFiveChunkD_valid.1 (by omega) (by rw [tetFiveChunkD_valid.2]; omega)
        · by_cases hE : N < 380
          · exact lookup_tetPackedFrom tetFiveChunkE_valid.1 (by omega) (by rw [tetFiveChunkE_valid.2]; omega)
          · by_cases hF : N < 456
            · exact lookup_tetPackedFrom tetFiveChunkF_valid.1 (by omega) (by rw [tetFiveChunkF_valid.2]; omega)
            · by_cases hG : N < 532
              · exact lookup_tetPackedFrom tetFiveChunkG_valid.1 (by omega) (by rw [tetFiveChunkG_valid.2]; omega)
              · exact lookup_tetPackedFrom tetFiveChunkH_valid.1 (by omega) (by rw [tetFiveChunkH_valid.2]; omega)

private theorem lookup_octSeven_le_sixHundred {N : ℕ} (hN : N ≤ 600) :
    ∃ c : ℕ, decodeOctSeven c = N ∧
      (isSixOctExceptionBool N = true ∨ (c / 16777216) % 16 = 0) := by
  by_cases hA : N < 76
  · exact lookup_octPackedFrom octSevenChunkA_valid.1 (Nat.zero_le N) (by rw [octSevenChunkA_valid.2]; omega)
  · by_cases hB : N < 152
    · exact lookup_octPackedFrom octSevenChunkB_valid.1 (by omega) (by rw [octSevenChunkB_valid.2]; omega)
    · by_cases hC : N < 228
      · exact lookup_octPackedFrom octSevenChunkC_valid.1 (by omega) (by rw [octSevenChunkC_valid.2]; omega)
      · by_cases hD : N < 304
        · exact lookup_octPackedFrom octSevenChunkD_valid.1 (by omega) (by rw [octSevenChunkD_valid.2]; omega)
        · by_cases hE : N < 380
          · exact lookup_octPackedFrom octSevenChunkE_valid.1 (by omega) (by rw [octSevenChunkE_valid.2]; omega)
          · by_cases hF : N < 456
            · exact lookup_octPackedFrom octSevenChunkF_valid.1 (by omega) (by rw [octSevenChunkF_valid.2]; omega)
            · by_cases hG : N < 532
              · exact lookup_octPackedFrom octSevenChunkG_valid.1 (by omega) (by rw [octSevenChunkG_valid.2]; omega)
              · exact lookup_octPackedFrom octSevenChunkH_valid.1 (by omega) (by rw [octSevenChunkH_valid.2]; omega)

/-- **Pure-Kernel Certification of Pollock's Five-Tetrahedral Conjecture Across `0 ≤ N ≤ 600`**:
Every natural number `N ≤ 600` is a sum of at most `5` tetrahedral numbers. -/
theorem isSumOfTetrahedral_five_of_le_sixHundred {N : ℕ} (hN : N ≤ 600) :
    IsSumOfTetrahedral 5 N := by
  rcases lookup_tetFive_le_sixHundred hN with ⟨c, hc⟩
  refine ⟨![c % 16, (c / 16) % 16, (c / 256) % 16, (c / 4096) % 16, (c / 65536) % 16], ?_⟩
  rw [Fin.sum_univ_five]
  dsimp [decodeTetFive] at hc
  dsimp
  linarith

/-- **Pure-Kernel Certification of Pollock's Seven-Octahedral Conjecture Across `0 ≤ N ≤ 600`**:
Every natural number `N ≤ 600` is a sum of at most `7` octahedral numbers. -/
theorem isSumOfOctahedral_seven_of_le_sixHundred {N : ℕ} (hN : N ≤ 600) :
    IsSumOfOctahedral 7 N := by
  rcases lookup_octSeven_le_sixHundred hN with ⟨c, hc, _⟩
  refine ⟨![c % 16, (c / 16) % 16, (c / 256) % 16, (c / 4096) % 16,
            (c / 65536) % 16, (c / 1048576) % 16, (c / 16777216) % 16], ?_⟩
  rw [Fin.sum_univ_seven]
  dsimp [decodeOctSeven, decodeOctSix] at hc
  dsimp
  linarith

private def hasOctSumBounded : ℕ → ℕ → ℕ → Bool
  | 0, _, target => target == 0
  | s + 1, maxIdx, target =>
      (List.range (maxIdx + 1)).any fun k =>
        decide (octahedralNumber k ≤ target) &&
          hasOctSumBounded s k (target - octahedralNumber k)

private theorem hasOctSumBounded_of_bounded_witness :
    ∀ (s maxIdx target : ℕ) (x : Fin s → ℕ),
      (∀ i : Fin s, x i ≤ maxIdx) →
      (∑ i : Fin s, octahedralNumber (x i)) = target →
      hasOctSumBounded s maxIdx target = true
  | 0, _, target, x, _, hsum => by
      simp at hsum
      subst hsum
      rfl
  | s + 1, maxIdx, target, x, hbound, hsum => by
      rcases Finset.exists_max_image (Finset.univ : Finset (Fin (s + 1))) x
        Finset.univ_nonempty with ⟨i₀, _, hmax⟩
      set k := x i₀
      have hk_le : k ≤ maxIdx := hbound i₀
      let x' : Fin s → ℕ := fun j => x (i₀.succAbove j)
      have hx'_le : ∀ j : Fin s, x' j ≤ k := fun j =>
        hmax (i₀.succAbove j) (Finset.mem_univ _)
      have hsplit : octahedralNumber k + ∑ j : Fin s, octahedralNumber (x' j) = target := by
        rw [← hsum]
        simpa [k, x'] using
          (Fin.sum_univ_succAbove (fun i : Fin (s + 1) => octahedralNumber (x i)) i₀).symm
      have hok_le : octahedralNumber k ≤ target := by omega
      have hrec := hasOctSumBounded_of_bounded_witness s k (target - octahedralNumber k)
        x' hx'_le (by omega)
      dsimp [hasOctSumBounded]
      rw [List.any_eq_true]
      refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
      simp [hok_le, hrec]

private theorem not_isSumOfOctahedral_six_of_le_threeHundredNine {N : ℕ}
    (hN : N ≤ 309) (hfalse : hasOctSumBounded 6 7 N = false) :
    ¬ IsSumOfOctahedral 6 N := by
  rintro ⟨x, hx⟩
  have hbound : ∀ i : Fin 6, x i ≤ 7 := by
    intro i
    by_contra hgt
    have h8 : 8 ≤ x i := by omega
    have ho8 : 344 ≤ octahedralNumber (x i) := by
      have : octahedralNumber 8 = 344 := by decide
      rw [← this]
      exact octahedralNumber_mono h8
    have hle_sum : octahedralNumber (x i) ≤ ∑ j : Fin 6, octahedralNumber (x j) :=
      Finset.single_le_sum (f := fun j : Fin 6 => octahedralNumber (x j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have htrue := hasOctSumBounded_of_bounded_witness 6 7 N x hbound hx
  rw [hfalse] at htrue
  contradiction

private theorem all_twelve_sixOctahedralExceptions_false :
    ([17, 35, 55, 61, 73, 79, 80, 200, 206, 213, 225, 309] : List ℕ).all
      (fun n => !hasOctSumBounded 6 7 n) = true := by
  decide

private theorem isSixOctExceptionBool_iff_mem (N : ℕ) :
    isSixOctExceptionBool N = true ↔ N ∈ sixOctahedralExceptions := by
  simp only [isSixOctExceptionBool, sixOctahedralExceptions, Bool.or_eq_true, beq_iff_eq,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem not_isSumOfOctahedral_six_of_mem_exceptions {N : ℕ}
    (hmem : N ∈ sixOctahedralExceptions) :
    ¬ IsSumOfOctahedral 6 N := by
  have hlist : N ∈ ([17, 35, 55, 61, 73, 79, 80, 200, 206, 213, 225, 309] : List ℕ) := by
    simp only [sixOctahedralExceptions, Finset.mem_insert, Finset.mem_singleton] at hmem
    simp [hmem]
  have hall := (List.all_eq_true.mp all_twelve_sixOctahedralExceptions_false) N hlist
  have hfalse : hasOctSumBounded 6 7 N = false := by
    simpa using hall
  have hle : N ≤ 309 := by
    simp only [sixOctahedralExceptions, Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  exact not_isSumOfOctahedral_six_of_le_threeHundredNine hle hfalse

/-- **Exact Six-Octahedral Classification Across `0 ≤ N ≤ 600`**:
For every `N ≤ 600`, `N` is a sum of at most `6` octahedral numbers if and only if
`N ∉ {17, 35, 55, 61, 73, 79, 80, 200, 206, 213, 225, 309}`. -/
theorem isSumOfOctahedral_six_iff_not_mem_exceptions_of_le_sixHundred {N : ℕ} (hN : N ≤ 600) :
    IsSumOfOctahedral 6 N ↔ N ∉ sixOctahedralExceptions := by
  constructor
  · intro h6 hmem
    exact not_isSumOfOctahedral_six_of_mem_exceptions hmem h6
  · intro hnot
    rcases lookup_octSeven_le_sixHundred hN with ⟨c, hc, hex_or_zero⟩
    rcases hex_or_zero with hex | hzero
    · exact False.elim (hnot ((isSixOctExceptionBool_iff_mem N).mp hex))
    · refine ⟨![c % 16, (c / 16) % 16, (c / 256) % 16, (c / 4096) % 16,
                (c / 65536) % 16, (c / 1048576) % 16], ?_⟩
      rw [Fin.sum_univ_six]
      dsimp [decodeOctSeven, decodeOctSix] at hc
      rw [hzero, octahedralNumber_zero, Nat.add_zero] at hc
      dsimp
      linarith

/-- **Six-Octahedral Representation Above the Conjectural Largest Exception `309` (`310 ≤ N ≤ 600`)**:
Every integer in `[310, 600]` is a sum of at most `6` octahedral numbers. -/
theorem isSumOfOctahedral_six_of_gt_threeHundredNine_le_sixHundred {N : ℕ}
    (hlo : 309 < N) (hhi : N ≤ 600) :
    IsSumOfOctahedral 6 N := by
  refine (isSumOfOctahedral_six_iff_not_mem_exceptions_of_le_sixHundred hhi).mpr ?_
  intro hmem
  simp only [sixOctahedralExceptions, Finset.mem_insert, Finset.mem_singleton] at hmem
  omega

end TruthMines.PollockPlatonicNumbers
