/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.UniversalDiophantineRationals.QuaternionTraceAndHilbertReciprocity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic-Safe Rational Parameterizations and All-Prime Target Witnesses

This module constructs the four dyadic-safe rational parameterizations `(A(t), D_L(t))` and the
dehomogenized even-dyadic-valuation quadratic family `dehomogB D_L s = s^2 + s - (D_L - 1) / 4`,
and proves both universal `2`-adic soundness invariants and constructive target witnesses across
all odd primes `w`:

1. **Universal Non-Vanishing and Dyadic Invariants (`Section 1`)**:
   Every denominator `t^2 + t + 1`, `t^2 + 3 t + 1`, `5 (t^2 + t + 1)` is strictly nonzero for all
   `t ∈ ℚ`; `AFirstParam t`, `ASecondParam t`, `AThirdParam t`, `DLFourthParam t`, `5`, and `29`
   satisfy `IsDyadicFiveModEight` for all `t ∈ ℚ`; and `dehomogB D_L s` satisfies
   `HasEvenDyadicVal` (and hence is nonzero) for all `s ∈ ℚ` whenever `IsDyadicFiveModEight D_L`.
2. **Complementary Rational Family Surjectivity (`Section 2`)**:
   Whenever `w > 5` is prime with `IsSquare (5 : ZMod w)` and `¬ IsSquare (-3 : ZMod w)`, there
   exists `aTarget : ZMod w` with `¬ IsSquare (1 + 4 * aTarget^2)`, and the union of images of the
   complementary rational maps `aFirst` and `aSecond` covers `100%` of `ZMod w` because their
   quadratic discriminants satisfy `Δ_second(m) = (5 / (-3)) * Δ_first(m)`.
3. **Two-to-One Conic Pigeonhole for the Fourth Parameterization (`Section 3`)**:
   Whenever `w > 5` is prime with `¬ IsSquare (5 : ZMod w)` and `¬ IsSquare (-3 : ZMod w)`,
   `W(s) = 25 (s^2 + s) + 29` achieves `(w + 1) / 2` values in `ZMod w` avoiding `4`, while at most
   `(w + 1) / 2` elements `W : ZMod w` (including `4`) satisfy `IsSquare (W^2 - 16)`. By finite
   pigeonhole, `DLFourthParam` achieves a nonzero quadratic residue modulo `w`.
4. **CRT-Lifted Integer Target Witnesses Across All Odd Primes (`Section 4`)**:
   Combining all four branches with `Nat.chineseRemainder` modulo `5` (or `25`), every odd prime
   `w ≥ 3` admits an explicit integer parameter `t : ℤ` simultaneously achieving the required
   local non-square / ramification pattern at `w` and clean `5`-adic local behavior.
-/

set_option autoImplicit false

namespace TruthMines.UniversalDiophantineRationals

open scoped NumberTheorySymbols

/-! ## Section 1: Dyadic-Safe Rational Parameterizations and Universal Invariants -/

/-- First auxiliary rational map `a_first(t) = 1 + 2 t / (t^2 + t + 1)`. -/
def aFirstParam (t : ℚ) : ℚ :=
  1 + (2 * t) / (t ^ 2 + t + 1)

/-- First dyadic-safe parameter `A_first(t) = 1 + 4 a_first(t)^2`. -/
def AFirstParam (t : ℚ) : ℚ :=
  1 + 4 * (aFirstParam t) ^ 2

/-- Second auxiliary rational map
`a_second(t) = 1 + 2 (-16 t^2 - 13 t - 8/3) / (t^2 + 3 t + 1)`. -/
def aSecondParam (t : ℚ) : ℚ :=
  1 + 2 * (-16 * t ^ 2 - 13 * t - 8 / 3) / (t ^ 2 + 3 * t + 1)

/-- Second dyadic-safe parameter `A_second(t) = 1 + 4 a_second(t)^2`. -/
def ASecondParam (t : ℚ) : ℚ :=
  1 + 4 * (aSecondParam t) ^ 2

/-- Third dyadic-safe parameter `A_third(t) = 5 + 8 t^2 / (t^2 + t + 1)`. -/
def AThirdParam (t : ℚ) : ℚ :=
  5 + (8 * t ^ 2) / (t ^ 2 + t + 1)

/-- Fourth dyadic-safe discriminant parameter
`DL_fourth(t) = 5 + 8 t^2 / (5 (t^2 + t + 1)) = (33 t^2 + 25 t + 25) / (5 (t^2 + t + 1))`. -/
def DLFourthParam (t : ℚ) : ℚ :=
  5 + (8 * t ^ 2) / (5 * (t ^ 2 + t + 1))

/-- Dehomogenized even-dyadic-valuation quadratic family `b(D_L, s) = s^2 + s - (D_L - 1) / 4`. -/
def dehomogB (DL s : ℚ) : ℚ :=
  s ^ 2 + s - (DL - 1) / 4

lemma sq_add_self_add_one_pos (t : ℚ) : 0 < t ^ 2 + t + 1 := by
  have hsq : 0 ≤ (t + 1 / 2) ^ 2 := sq_nonneg (t + 1 / 2)
  linarith

lemma sq_add_self_add_one_ne_zero (t : ℚ) : t ^ 2 + t + 1 ≠ 0 :=
  ne_of_gt (sq_add_self_add_one_pos t)

lemma isDyadicFiveModEight_five : IsDyadicFiveModEight 5 := by
  refine ⟨by norm_num, 0, 1, ?_, one_ne_zero, by norm_num⟩
  omega

lemma isDyadicFiveModEight_twentyNine : IsDyadicFiveModEight 29 := by
  refine ⟨by norm_num, 3, 1, ?_, one_ne_zero, by norm_num⟩
  omega

/-- `t^2 + 3 t + 1 ≠ 0` for every `t : ℚ`, because `(2 t + 3)^2 = 5` has no rational solution. -/
lemma sq_add_three_mul_add_one_ne_zero (t : ℚ) : t ^ 2 + 3 * t + 1 ≠ 0 := by
  intro hzero
  have hsq : (2 * t + 3) ^ 2 = 5 := by linarith
  exact not_isSquare_rat_of_dyadic_five isDyadicFiveModEight_five (2 * t + 3) hsq

/-- For any coprime integer pair `(U, V)` (representing `t = U / V`), `U^2 + U * V + V^2` is odd. -/
lemma not_two_dvd_homog_cyclotomic {U V : ℤ} (hnotboth : ¬ ((2 : ℤ) ∣ U ∧ (2 : ℤ) ∣ V)) :
    ¬ ((2 : ℤ) ∣ U ^ 2 + U * V + V ^ 2) := by
  intro hdvd
  have hU : U % 2 = 0 ∨ U % 2 = 1 := by omega
  have hV : V % 2 = 0 ∨ V % 2 = 1 := by omega
  have hmod : (U ^ 2 + U * V + V ^ 2) % 2 = 0 := Int.emod_eq_zero_of_dvd hdvd
  rcases hU with hUeven | hUodd <;> rcases hV with hVeven | hVodd
  · exact hnotboth ⟨Int.dvd_of_emod_eq_zero hUeven, Int.dvd_of_emod_eq_zero hVeven⟩
  · have : (U ^ 2 + U * V + V ^ 2) % 2 = 1 := by
      have hsqU : U ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, hUeven]; norm_num
      have hmul : (U * V) % 2 = 0 := by rw [Int.mul_emod, hUeven]; norm_num
      have hsqV : V ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hVodd]; norm_num
      omega
    omega
  · have : (U ^ 2 + U * V + V ^ 2) % 2 = 1 := by
      have hsqU : U ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hUodd]; norm_num
      have hmul : (U * V) % 2 = 0 := by rw [Int.mul_emod, hVeven]; norm_num
      have hsqV : V ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, hVeven]; norm_num
      omega
    omega
  · have : (U ^ 2 + U * V + V ^ 2) % 2 = 1 := by
      have hsqU : U ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hUodd]; norm_num
      have hmul : (U * V) % 2 = 1 := by rw [Int.mul_emod, hUodd, hVodd]; norm_num
      have hsqV : V ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hVodd]; norm_num
      omega
    omega

lemma not_two_dvd_num_and_den (q : ℚ) :
    ¬ ((2 : ℤ) ∣ q.num ∧ (2 : ℤ) ∣ (q.den : ℤ)) := by
  rintro ⟨hnum, hden⟩
  have hn : 2 ∣ q.num.natAbs := Int.natAbs_dvd_natAbs.mpr hnum
  have hd : 2 ∣ q.den := Int.ofNat_dvd.mp hden
  have hg : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hn hd
  rw [q.reduced] at hg
  omega

lemma not_two_dvd_homog_three {U V : ℤ} (hnotboth : ¬ ((2 : ℤ) ∣ U ∧ (2 : ℤ) ∣ V)) :
    ¬ ((2 : ℤ) ∣ U ^ 2 + 3 * U * V + V ^ 2) := by
  intro hdvd
  apply not_two_dvd_homog_cyclotomic hnotboth
  have hdiff : (U ^ 2 + 3 * U * V + V ^ 2) - (U ^ 2 + U * V + V ^ 2) = 2 * (U * V) := by ring
  have hdvd_two : (2 : ℤ) ∣ 2 * (U * V) := dvd_mul_right 2 (U * V)
  have hsub := dvd_sub hdvd hdvd_two
  rwa [show (U ^ 2 + 3 * U * V + V ^ 2) - 2 * (U * V) = U ^ 2 + U * V + V ^ 2 by ring] at hsub

/-- Universal lemma: whenever `z ∈ ℤ_{(2)}`, `1 + 4 (1 + 2 z)^2 ∈ 5 + 8 ℤ_{(2)}` and is positive. -/
lemma isDyadicFiveModEight_one_add_four_sq_of_localInt_two {z : ℚ}
    (hz : IsLocalInt 2 z) :
    IsDyadicFiveModEight (1 + 4 * (1 + 2 * z) ^ 2) := by
  rcases hz with ⟨u, v, hvodd, hvz, rfl⟩
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvz
  refine ⟨by positivity, 2 * u * v + 2 * u ^ 2, v ^ 2, ?_, pow_ne_zero 2 hvz, ?_⟩
  · intro hdvd
    rcases int_prime_dvd_mul Nat.prime_two (by simpa [sq] using hdvd) with h | h <;> exact hvodd h
  · push_cast
    field_simp [hvq]
    ring

theorem isDyadicFiveModEight_AFirstParam (t : ℚ) : IsDyadicFiveModEight (AFirstParam t) := by
  unfold AFirstParam aFirstParam
  have hrew : 1 + (2 * t) / (t ^ 2 + t + 1) = 1 + 2 * (t / (t ^ 2 + t + 1)) := by ring
  rw [hrew]
  apply isDyadicFiveModEight_one_add_four_sq_of_localInt_two
  let U : ℤ := t.num
  let V : ℤ := (t.den : ℤ)
  have hVq : (V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_nz
  have ht : t = (U : ℚ) / (V : ℚ) := (Rat.num_div_den t).symm
  have hvodd : ¬ ((2 : ℤ) ∣ U ^ 2 + U * V + V ^ 2) :=
    not_two_dvd_homog_cyclotomic (not_two_dvd_num_and_den t)
  have hvz : U ^ 2 + U * V + V ^ 2 ≠ 0 := by
    intro h0; exact hvodd (h0 ▸ dvd_zero 2)
  refine ⟨U * V, U ^ 2 + U * V + V ^ 2, hvodd, hvz, ?_⟩
  have hden_ne : t ^ 2 + t + 1 ≠ 0 := sq_add_self_add_one_ne_zero t
  have hvq_cyc : ((U ^ 2 + U * V + V ^ 2 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvz
  rw [ht]
  push_cast
  field_simp [hVq, hvq_cyc]

theorem isDyadicFiveModEight_ASecondParam (t : ℚ) : IsDyadicFiveModEight (ASecondParam t) := by
  unfold ASecondParam aSecondParam
  have hrew :
      1 + 2 * (-16 * t ^ 2 - 13 * t - 8 / 3) / (t ^ 2 + 3 * t + 1) =
        1 + 2 * ((-16 * t ^ 2 - 13 * t - 8 / 3) / (t ^ 2 + 3 * t + 1)) := by ring
  rw [hrew]
  apply isDyadicFiveModEight_one_add_four_sq_of_localInt_two
  let U : ℤ := t.num
  let V : ℤ := (t.den : ℤ)
  have hVq : (V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_nz
  have ht : t = (U : ℚ) / (V : ℚ) := (Rat.num_div_den t).symm
  have hbase_odd : ¬ ((2 : ℤ) ∣ U ^ 2 + 3 * U * V + V ^ 2) :=
    not_two_dvd_homog_three (not_two_dvd_num_and_den t)
  have hvodd : ¬ ((2 : ℤ) ∣ 3 * (U ^ 2 + 3 * U * V + V ^ 2)) := by
    intro hdvd
    rcases int_prime_dvd_mul Nat.prime_two hdvd with h3 | hb
    · omega
    · exact hbase_odd hb
  have hvz : 3 * (U ^ 2 + 3 * U * V + V ^ 2) ≠ 0 := by
    intro h0; exact hvodd (h0 ▸ dvd_zero 2)
  refine ⟨-48 * U ^ 2 - 39 * U * V - 8 * V ^ 2, 3 * (U ^ 2 + 3 * U * V + V ^ 2), hvodd, hvz, ?_⟩
  have hvq : ((3 * (U ^ 2 + 3 * U * V + V ^ 2) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvz
  have hbase_q : ((U : ℚ) ^ 2 + 3 * (U : ℚ) * (V : ℚ) + (V : ℚ) ^ 2) ≠ 0 := by
    intro h0
    have : ((3 * (U ^ 2 + 3 * U * V + V ^ 2) : ℤ) : ℚ) = 0 := by push_cast; linarith
    exact hvq this
  rw [ht]
  push_cast
  field_simp [hVq, hbase_q]
  ring

theorem AThirdParam_ge_five (t : ℚ) : 5 ≤ AThirdParam t := by
  unfold AThirdParam
  have hden : 0 < t ^ 2 + t + 1 := sq_add_self_add_one_pos t
  have hnonneg : 0 ≤ (8 * t ^ 2) / (t ^ 2 + t + 1) := by positivity
  linarith

theorem one_sub_sixteen_AThirdParam_ne_zero (t : ℚ) : 1 - 16 * AThirdParam t ≠ 0 := by
  have hge : 5 ≤ AThirdParam t := AThirdParam_ge_five t
  linarith

theorem isDyadicFiveModEight_AThirdParam (t : ℚ) : IsDyadicFiveModEight (AThirdParam t) := by
  have hge : 5 ≤ AThirdParam t := AThirdParam_ge_five t
  have hpos : 0 < AThirdParam t := by linarith
  let U : ℤ := t.num
  let V : ℤ := (t.den : ℤ)
  have hVq : (V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_nz
  have ht : t = (U : ℚ) / (V : ℚ) := (Rat.num_div_den t).symm
  have hvodd : ¬ ((2 : ℤ) ∣ U ^ 2 + U * V + V ^ 2) :=
    not_two_dvd_homog_cyclotomic (not_two_dvd_num_and_den t)
  have hvz : U ^ 2 + U * V + V ^ 2 ≠ 0 := fun h0 => hvodd (h0 ▸ dvd_zero 2)
  have hvq : ((U : ℚ) ^ 2 + (U : ℚ) * (V : ℚ) + (V : ℚ) ^ 2) ≠ 0 := by
    have : ((U ^ 2 + U * V + V ^ 2 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvz
    simpa using this
  refine ⟨hpos, U ^ 2, U ^ 2 + U * V + V ^ 2, hvodd, hvz, ?_⟩
  unfold AThirdParam
  have hden_ne : t ^ 2 + t + 1 ≠ 0 := sq_add_self_add_one_ne_zero t
  have hden_t : t ^ 2 + t + 1 = ((U : ℚ) ^ 2 + (U : ℚ) * (V : ℚ) + (V : ℚ) ^ 2) / (V : ℚ) ^ 2 := by
    rw [ht, div_pow, eq_div_iff (pow_ne_zero 2 hVq)]
    have hV1 : ((U : ℚ) / (V : ℚ)) * (V : ℚ) ^ 2 = (U : ℚ) * (V : ℚ) := by
      rw [sq, ← mul_assoc, div_mul_cancel₀ _ hVq]
    calc ((U : ℚ) ^ 2 / (V : ℚ) ^ 2 + (U : ℚ) / (V : ℚ) + 1) * (V : ℚ) ^ 2
        = ((U : ℚ) ^ 2 / (V : ℚ) ^ 2) * (V : ℚ) ^ 2 + ((U : ℚ) / (V : ℚ)) * (V : ℚ) ^ 2 +
            (V : ℚ) ^ 2 := by ring
      _ = (U : ℚ) ^ 2 + (U : ℚ) * (V : ℚ) + (V : ℚ) ^ 2 := by
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hVq), hV1]
  have hquot_t :
      (8 * t ^ 2) / (t ^ 2 + t + 1) =
        (8 * (U : ℚ) ^ 2) / ((U : ℚ) ^ 2 + (U : ℚ) * (V : ℚ) + (V : ℚ) ^ 2) := by
    rw [div_eq_iff hden_ne, hden_t, ht, div_pow,
      div_mul_div_cancel₀ hvq, mul_div_assoc]
  rw [hquot_t]
  push_cast
  rw [eq_div_iff hvq, add_mul, div_mul_cancel₀ _ hvq]

theorem isDyadicFiveModEight_DLFourthParam (t : ℚ) : IsDyadicFiveModEight (DLFourthParam t) := by
  unfold DLFourthParam
  have hden : 0 < t ^ 2 + t + 1 := sq_add_self_add_one_pos t
  have hpos : 0 < 5 + (8 * t ^ 2) / (5 * (t ^ 2 + t + 1)) := by positivity
  let U : ℤ := t.num
  let V : ℤ := (t.den : ℤ)
  have hVq : (V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_nz
  have ht : t = (U : ℚ) / (V : ℚ) := (Rat.num_div_den t).symm
  have hbase_odd : ¬ ((2 : ℤ) ∣ U ^ 2 + U * V + V ^ 2) :=
    not_two_dvd_homog_cyclotomic (not_two_dvd_num_and_den t)
  have hvodd : ¬ ((2 : ℤ) ∣ 5 * (U ^ 2 + U * V + V ^ 2)) := by
    intro hdvd
    rcases int_prime_dvd_mul Nat.prime_two hdvd with h5 | hb
    · omega
    · exact hbase_odd hb
  have hvz : 5 * (U ^ 2 + U * V + V ^ 2) ≠ 0 := fun h0 => hvodd (h0 ▸ dvd_zero 2)
  have hvq : ((5 * (U ^ 2 + U * V + V ^ 2) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvz
  have hbase_q : ((U : ℚ) ^ 2 + (U : ℚ) * (V : ℚ) + (V : ℚ) ^ 2) ≠ 0 := by
    intro h0
    have : ((5 * (U ^ 2 + U * V + V ^ 2) : ℤ) : ℚ) = 0 := by push_cast; linarith
    exact hvq this
  refine ⟨hpos, U ^ 2, 5 * (U ^ 2 + U * V + V ^ 2), hvodd, hvz, ?_⟩
  have hden5_ne : 5 * (t ^ 2 + t + 1) ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt hden)
  have h5base_ne : (5 : ℚ) * ((U : ℚ) ^ 2 + (U : ℚ) * (V : ℚ) + (V : ℚ) ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) hbase_q
  have hden_t :
      5 * (t ^ 2 + t + 1) =
        ((5 : ℚ) * ((U : ℚ) ^ 2 + (U : ℚ) * (V : ℚ) + (V : ℚ) ^ 2)) / (V : ℚ) ^ 2 := by
    rw [ht, div_pow, eq_div_iff (pow_ne_zero 2 hVq)]
    have hV1 : ((U : ℚ) / (V : ℚ)) * (V : ℚ) ^ 2 = (U : ℚ) * (V : ℚ) := by
      rw [sq, ← mul_assoc, div_mul_cancel₀ _ hVq]
    calc 5 * ((U : ℚ) ^ 2 / (V : ℚ) ^ 2 + (U : ℚ) / (V : ℚ) + 1) * (V : ℚ) ^ 2
        = 5 * (((U : ℚ) ^ 2 / (V : ℚ) ^ 2) * (V : ℚ) ^ 2 + ((U : ℚ) / (V : ℚ)) * (V : ℚ) ^ 2 +
            (V : ℚ) ^ 2) := by ring
      _ = 5 * ((U : ℚ) ^ 2 + (U : ℚ) * (V : ℚ) + (V : ℚ) ^ 2) := by
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hVq), hV1]
  have hquot_t :
      (8 * t ^ 2) / (5 * (t ^ 2 + t + 1)) =
        (8 * (U : ℚ) ^ 2) / ((5 : ℚ) * ((U : ℚ) ^ 2 + (U : ℚ) * (V : ℚ) + (V : ℚ) ^ 2)) := by
    rw [div_eq_iff hden5_ne, hden_t, ht, div_pow,
      div_mul_div_cancel₀ h5base_ne, mul_div_assoc]
  rw [hquot_t]
  push_cast
  rw [eq_div_iff h5base_ne, add_mul, div_mul_cancel₀ _ h5base_ne]

/-- Universal even `2`-adic valuation of `dehomogB DL s` whenever `IsDyadicFiveModEight DL`. -/
theorem hasEvenDyadicVal_dehomogB {DL : ℚ} (hDL : IsDyadicFiveModEight DL) (s : ℚ) :
    HasEvenDyadicVal (dehomogB DL s) := by
  rcases hDL with ⟨_, u, v, hvodd, hvz, hDLeq⟩
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvz
  let U : ℤ := s.num
  let V : ℤ := (s.den : ℤ)
  have hVz : V ≠ 0 := Int.natCast_ne_zero.mpr s.den_nz
  have hVq : (V : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hVz
  have hs : s = (U : ℚ) / (V : ℚ) := (Rat.num_div_den s).symm
  have hnotboth : ¬ ((2 : ℤ) ∣ U ∧ (2 : ℤ) ∣ V) := not_two_dvd_num_and_den s
  let numB : ℤ := v * U ^ 2 + v * U * V - (v + 2 * u) * V ^ 2
  have hnum_odd : ¬ ((2 : ℤ) ∣ numB) := by
    intro hdvd
    have hv_mod : v % 2 = 1 := by omega
    have hu_beta_mod : (v + 2 * u) % 2 = 1 := by omega
    have hU : U % 2 = 0 ∨ U % 2 = 1 := by omega
    have hV : V % 2 = 0 ∨ V % 2 = 1 := by omega
    have hmod : numB % 2 = 0 := Int.emod_eq_zero_of_dvd hdvd
    dsimp [numB] at hmod
    rcases hU with hUe | hUo <;> rcases hV with hVe | hVo
    · exact hnotboth ⟨Int.dvd_of_emod_eq_zero hUe, Int.dvd_of_emod_eq_zero hVe⟩
    · have h1 : (v * U ^ 2) % 2 = 0 := by
        rw [Int.mul_emod, sq, Int.mul_emod U, hUe]; norm_num
      have h2 : (v * U * V) % 2 = 0 := by
        have : v * U * V = U * (v * V) := by ring
        rw [this, Int.mul_emod, hUe]; norm_num
      have h3 : ((v + 2 * u) * V ^ 2) % 2 = 1 := by
        rw [Int.mul_emod, hu_beta_mod, sq, Int.mul_emod V, hVo]; norm_num
      omega
    · have h1 : (v * U ^ 2) % 2 = 1 := by
        rw [Int.mul_emod, hv_mod, sq, Int.mul_emod U, hUo]; norm_num
      have h2 : (v * U * V) % 2 = 0 := by
        rw [Int.mul_emod, hVe]; norm_num
      have h3 : ((v + 2 * u) * V ^ 2) % 2 = 0 := by
        rw [Int.mul_emod, sq, Int.mul_emod V, hVe]; norm_num
      omega
    · have h1 : (v * U ^ 2) % 2 = 1 := by
        rw [Int.mul_emod, hv_mod, sq, Int.mul_emod U, hUo]; norm_num
      have h2 : (v * U * V) % 2 = 1 := by
        have : (v * U) % 2 = 1 := by rw [Int.mul_emod, hv_mod, hUo]; norm_num
        rw [Int.mul_emod, this, hVo]; norm_num
      have h3 : ((v + 2 * u) * V ^ 2) % 2 = 1 := by
        rw [Int.mul_emod, hu_beta_mod, sq, Int.mul_emod V, hVo]; norm_num
      omega
  refine ⟨1 / (V : ℚ), one_div_ne_zero hVq, numB, v, hnum_odd, hvodd, ?_⟩
  unfold dehomogB
  rw [hs, hDLeq]
  dsimp [numB]
  push_cast
  field_simp [hVq, hvq]
  ring

theorem dehomogB_ne_zero {DL : ℚ} (hDL : IsDyadicFiveModEight DL) (s : ℚ) :
    dehomogB DL s ≠ 0 := by
  intro hzero
  obtain ⟨r, hr, u, v, huodd, hvodd, hbeq⟩ := hasEvenDyadicVal_dehomogB hDL s
  rw [hzero] at hbeq
  have huz : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun h0 => huodd (h0 ▸ dvd_zero 2))
  have hvz : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun h0 => hvodd (h0 ▸ dvd_zero 2))
  exact mul_ne_zero (pow_ne_zero 2 hr) (div_ne_zero huz hvz) hbeq.symm

/-! ## Section 2: Finite-Field Nonsquare Helpers and Complementary Family Surjectivity -/

lemma zmod_natCast_ne_zero_of_lt {w : ℕ} (k : ℕ) (hkpos : 0 < k) (hklt : k < w) :
    (k : ZMod w) ≠ 0 := by
  intro hz
  have hdvd : w ∣ k := (ZMod.natCast_eq_zero_iff k w).mp hz
  have hle : w ≤ k := Nat.le_of_dvd hkpos hdvd
  omega

lemma prime_ne_seven_of_not_isSquare_neg_three {w : ℕ}
    (hnot : ¬ IsSquare (-3 : ZMod w)) : w ≠ 7 := by
  intro hseven
  subst hseven
  exact hnot ⟨2, by decide⟩

/-- In `ZMod w` (`w` prime), the product of two nonsquares is a square. -/
lemma zmod_isSquare_mul_of_not_isSquare {w : ℕ} [Fact w.Prime] {x y : ZMod w}
    (hx : ¬ IsSquare x) (hy : ¬ IsSquare y) : IsSquare (x * y) := by
  have hxcast : (((x.val : ℤ) : ZMod w)) = x := by simp
  have hycast : (((y.val : ℤ) : ZMod w)) = y := by simp
  have hxleg : legendreSym w (x.val : ℤ) = -1 :=
    (legendreSym.eq_neg_one_iff w).mpr (by rwa [hxcast])
  have hyleg : legendreSym w (y.val : ℤ) = -1 :=
    (legendreSym.eq_neg_one_iff w).mpr (by rwa [hycast])
  have hprod_leg : legendreSym w ((x.val : ℤ) * (y.val : ℤ)) = 1 := by
    rw [legendreSym.mul, hxleg, hyleg]
    norm_num
  by_contra hnot
  have hprod_cast : ((((x.val : ℤ) * (y.val : ℤ) : ℤ) : ZMod w)) = x * y := by simp
  have hneg : legendreSym w ((x.val : ℤ) * (y.val : ℤ)) = -1 :=
    (legendreSym.eq_neg_one_iff w).mpr (by rwa [hprod_cast])
  omega

lemma zmod_not_isSquare_inv {w : ℕ} [Fact w.Prime] {x : ZMod w}
    (hx : ¬ IsSquare x) : ¬ IsSquare x⁻¹ := by
  rintro ⟨r, hr⟩
  have hne : x ≠ 0 := fun hzero => hx (hzero ▸ ⟨0, by ring⟩)
  apply hx
  refine ⟨r⁻¹, ?_⟩
  calc x = (x⁻¹)⁻¹ := (inv_inv x).symm
    _ = (r * r)⁻¹ := by rw [hr]
    _ = r⁻¹ * r⁻¹ := by rw [mul_inv_rev]

lemma zmod_isSquare_div_of_not_isSquare {w : ℕ} [Fact w.Prime] {x y : ZMod w}
    (hx : ¬ IsSquare x) (hy : ¬ IsSquare y) : IsSquare (x / y) := by
  rw [div_eq_mul_inv]
  exact zmod_isSquare_mul_of_not_isSquare hx (zmod_not_isSquare_inv hy)

lemma zmod_not_isSquare_div_of_isSquare_of_not_isSquare {w : ℕ} [Fact w.Prime]
    {x y : ZMod w} (hxne : x ≠ 0) (hx : IsSquare x) (hy : ¬ IsSquare y) :
    ¬ IsSquare (x / y) := by
  rcases hx with ⟨rx, hrx⟩
  rintro ⟨rq, hrq⟩
  have hyne : y ≠ 0 := fun hz => hy (hz ▸ ⟨0, by ring⟩)
  have hrq_ne : rq ≠ 0 := by
    intro hrz
    rw [hrz, zero_mul] at hrq
    exact div_ne_zero hxne hyne hrq
  apply hy
  refine ⟨rx / rq, ?_⟩
  have hcalc : (rx / rq) * (rx / rq) = (rx * rx) / (rq * rq) := by ring
  rw [hcalc, ← hrx, ← hrq]
  field_simp [hyne, hxne]

/-- Whenever `w` is an odd prime admitting any nonsquare in `ZMod w` (e.g. `¬ IsSquare (-3 : ZMod w)`),
there exists `aTarget : ZMod w` such that `¬ IsSquare (1 + 4 * aTarget^2)`. -/
theorem exists_nonsquare_one_add_four_sq {w : ℕ} [Fact w.Prime] (hwgt : 2 < w)
    {zNon : ZMod w} (hnon : ¬ IsSquare zNon) :
    ∃ aTarget : ZMod w, ¬ IsSquare (1 + 4 * aTarget ^ 2) := by
  have htwo : (2 : ZMod w) ≠ 0 := by simpa using zmod_natCast_ne_zero_of_lt 2 (by omega) hwgt
  by_contra hall_not
  have hall : ∀ a : ZMod w, IsSquare (1 + 4 * a ^ 2) :=
    fun a => Classical.not_not.mp (fun hna => hall_not ⟨a, hna⟩)
  have hstep : ∀ x : ZMod w, IsSquare (1 + x ^ 2) := by
    intro x
    obtain ⟨r, hr⟩ := hall (x / 2)
    refine ⟨r, ?_⟩
    have hrew : 1 + 4 * (x / 2) ^ 2 = 1 + x ^ 2 := by
      field_simp [htwo]
      ring
    rwa [← hrew]
  have hnat : ∀ n : ℕ, IsSquare (n : ZMod w) := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      rcases ih with ⟨rk, hrk⟩
      have hsucc : ((k + 1 : ℕ) : ZMod w) = 1 + rk ^ 2 := by
        push_cast
        rw [hrk]
        ring
      rw [hsucc]
      exact hstep rk
  have hz : IsSquare zNon := by
    have hval : ((zNon.val : ℕ) : ZMod w) = zNon := by simp
    rw [← hval]
    exact hnat zNon.val
  exact hnon hz

/-- **Complementary Rational Family `100%` Surjectivity over `ZMod w`**:
For every prime `w > 5` with `IsSquare (5 : ZMod w)` and `¬ IsSquare (-3 : ZMod w)`, every
`m : ZMod w` lies in the image of either `t ↦ 1 + 2 t / (t^2 + t + 1)` or
`t ↦ 1 + 2 (-16 t^2 - 13 t - 8 / 3) / (t^2 + 3 t + 1)`. -/
theorem mem_image_aFirst_or_aSecond_zmod {w : ℕ} [Fact w.Prime] (hwgt : 5 < w)
    (hfive : IsSquare (5 : ZMod w)) (hnotThree : ¬ IsSquare (-3 : ZMod w))
    (m : ZMod w) :
    (∃ t : ZMod w, t ^ 2 + t + 1 ≠ 0 ∧ 1 + (2 * t) / (t ^ 2 + t + 1) = m) ∨
    (∃ t : ZMod w, t ^ 2 + 3 * t + 1 ≠ 0 ∧
      1 + 2 * (-16 * t ^ 2 - 13 * t - 8 * (3 : ZMod w)⁻¹) / (t ^ 2 + 3 * t + 1) = m) := by
  have hwp : w.Prime := Fact.out
  have htwo : (2 : ZMod w) ≠ 0 := by simpa using zmod_natCast_ne_zero_of_lt 2 (by omega) (by omega)
  have hthree : (3 : ZMod w) ≠ 0 := by simpa using zmod_natCast_ne_zero_of_lt 3 (by omega) (by omega)
  have hfive_ne : (5 : ZMod w) ≠ 0 := by simpa using zmod_natCast_ne_zero_of_lt 5 (by omega) hwgt
  have hwne_seven : w ≠ 7 := prime_ne_seven_of_not_isSquare_neg_three hnotThree
  have hwgt_seven : 7 < w := by
    have hneSix : w ≠ 6 := fun h => by subst h; exact absurd hwp (by decide)
    omega
  have hseven : (7 : ZMod w) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt 7 (by omega) hwgt_seven
  have hcyc_ne : ∀ t : ZMod w, t ^ 2 + t + 1 ≠ 0 := by
    intro t hz
    apply hnotThree
    refine ⟨2 * t + 1, ?_⟩
    linear_combination -4 * hz
  by_cases hm_one : m = 1
  · left
    refine ⟨0, hcyc_ne 0, ?_⟩
    rw [hm_one]
    norm_num
  · let d : ZMod w := m - 1
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hm_one
    let deltaFirst : ZMod w := -3 * m ^ 2 + 2 * m + 5
    by_cases hsqFirst : IsSquare deltaFirst
    · left
      rcases hsqFirst with ⟨r, hr⟩
      let t : ZMod w := (r - (m - 3)) / (2 * d)
      refine ⟨t, hcyc_ne t, ?_⟩
      have h2d : 2 * d ≠ 0 := mul_ne_zero htwo hd_ne
      have hr_sq : r ^ 2 = -3 * m ^ 2 + 2 * m + 5 := by
        dsimp [deltaFirst] at hr
        linear_combination -hr
      have hquad : d * (t ^ 2 + t + 1) = 2 * t := by
        dsimp [t, d]
        field_simp
        linear_combination hr_sq
      have hden : t ^ 2 + t + 1 ≠ 0 := hcyc_ne t
      apply mul_right_cancel₀ hden
      have hlhs : (1 + (2 * t) / (t ^ 2 + t + 1)) * (t ^ 2 + t + 1) =
          (t ^ 2 + t + 1) + 2 * t := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hden]
      rw [hlhs, ← hquad]
      dsimp [d]
      ring
    · right
      by_cases hd_lin : d + 32 = 0
      · let t : ZMod w := -8 / 21
        have htwentyOne : (21 : ZMod w) ≠ 0 := by
          have : (21 : ZMod w) = (3 : ZMod w) * (7 : ZMod w) := by norm_num
          rw [this]
          exact mul_ne_zero hthree hseven
        have hden : t ^ 2 + 3 * t + 1 ≠ 0 := by
          dsimp [t]
          have hid : (-8 / (21 : ZMod w)) ^ 2 + 3 * (-8 / (21 : ZMod w)) + 1 =
              1 / (21 : ZMod w) ^ 2 := by
            field_simp [htwentyOne]
            ring
          rw [hid]
          exact one_div_ne_zero (pow_ne_zero 2 htwentyOne)
        refine ⟨t, hden, ?_⟩
        have hd_val : m = -31 := by
          dsimp [d] at hd_lin
          linear_combination hd_lin
        rw [hd_val, inv_eq_one_div]
        dsimp [t]
        field_simp [hden, htwentyOne, hthree]
        ring
      · let deltaSecond : ZMod w := (3 * d + 26) ^ 2 - 4 * (d + 32) * (d + 16 / 3)
        have hdelta_rel : deltaSecond = ((5 : ZMod w) / (-3 : ZMod w)) * deltaFirst := by
          dsimp [deltaSecond, deltaFirst, d]
          have hneg3 : (-3 : ZMod w) ≠ 0 := neg_ne_zero.mpr hthree
          field_simp [hthree, hneg3]
          ring
        have hratio_nsq : ¬ IsSquare ((5 : ZMod w) / (-3 : ZMod w)) :=
          zmod_not_isSquare_div_of_isSquare_of_not_isSquare hfive_ne hfive hnotThree
        have hsqSecond : IsSquare deltaSecond := by
          rw [hdelta_rel]
          exact zmod_isSquare_mul_of_not_isSquare hratio_nsq hsqFirst
        rcases hsqSecond with ⟨r, hr⟩
        let t : ZMod w := (r - (3 * d + 26)) / (2 * (d + 32))
        have h2d32 : 2 * (d + 32) ≠ 0 := mul_ne_zero htwo hd_lin
        have hr_sq : 3 * r ^ 2 = 3 * (3 * d + 26) ^ 2 - 4 * (d + 32) * (3 * d + 16) := by
          have hr_raw : r ^ 2 = (3 * d + 26) ^ 2 - 4 * (d + 32) * (d + 16 / 3) := by
            dsimp [deltaSecond] at hr
            linear_combination -hr
          have hm3 := congrArg ((3 : ZMod w) * ·) hr_raw
          have h16 : (3 : ZMod w) * (d + 16 / 3) = 3 * d + 16 := by
            rw [mul_add, mul_div_cancel₀ _ hthree]
          linear_combination hm3 - 4 * (d + 32) * h16
        have hquad :
            (d + 32) * t ^ 2 + (3 * d + 26) * t + (d + 16 / 3) = 0 := by
          dsimp [t]
          field_simp
          linear_combination hr_sq
        have hrel :
            d * (t ^ 2 + 3 * t + 1) = 2 * (-16 * t ^ 2 - 13 * t - 8 * (3 : ZMod w)⁻¹) := by
          rw [inv_eq_one_div]
          apply mul_left_cancel₀ hthree
          have hq3 : (3 : ZMod w) * ((d + 32) * t ^ 2 + (3 * d + 26) * t + (d + 16 / 3)) = 0 := by
            rw [hquad, mul_zero]
          have h16 : (3 : ZMod w) * (d + 16 / 3) = 3 * d + 16 := by
            rw [mul_add, mul_div_cancel₀ _ hthree]
          have h8 : (3 : ZMod w) * (8 * (1 / 3)) = 8 := by
            rw [← mul_assoc, mul_comm (3 : ZMod w) 8, mul_assoc, mul_one_div_cancel hthree, mul_one]
          linear_combination hq3 - h16 + 2 * h8
        have hden : t ^ 2 + 3 * t + 1 ≠ 0 := by
          intro hden_zero
          rw [hden_zero, mul_zero] at hrel
          have hnum_zero : -16 * t ^ 2 - 13 * t - 8 * (3 : ZMod w)⁻¹ = 0 :=
            (mul_eq_zero.mp hrel.symm).resolve_left htwo
          have hnum3 : (3 : ZMod w) * (-16 * t ^ 2 - 13 * t - 8 * (3 : ZMod w)⁻¹) = 0 := by
            rw [hnum_zero, mul_zero]
          have hinv3 : (3 : ZMod w) * (8 * (3 : ZMod w)⁻¹) = 8 := by
            rw [← mul_assoc, mul_comm (3 : ZMod w) 8, mul_assoc, mul_inv_cancel₀ hthree, mul_one]
          have h21_eq : (21 : ZMod w) * (5 : ZMod w) * t + 40 = 0 := by
            linear_combination 48 * hden_zero + hnum3 + hinv3
          have htwentyOne : (21 : ZMod w) ≠ 0 := by
            have : (21 : ZMod w) = (3 : ZMod w) * (7 : ZMod w) := by norm_num
            rw [this]
            exact mul_ne_zero hthree hseven
          have ht_val : t = -8 / 21 := by
            rw [eq_div_iff htwentyOne]
            apply mul_left_cancel₀ hfive_ne
            linear_combination h21_eq
          rw [ht_val] at hden_zero
          have hid : (-8 / (21 : ZMod w)) ^ 2 + 3 * (-8 / (21 : ZMod w)) + 1 =
              1 / (21 : ZMod w) ^ 2 := by
            field_simp
            ring
          rw [hid] at hden_zero
          exact one_div_ne_zero (pow_ne_zero 2 htwentyOne) hden_zero
        refine ⟨t, hden, ?_⟩
        apply mul_right_cancel₀ hden
        have hlhs :
            (1 + 2 * (-16 * t ^ 2 - 13 * t - 8 * (3 : ZMod w)⁻¹) / (t ^ 2 + 3 * t + 1)) *
              (t ^ 2 + 3 * t + 1) =
            (t ^ 2 + 3 * t + 1) + 2 * (-16 * t ^ 2 - 13 * t - 8 * (3 : ZMod w)⁻¹) := by
          rw [add_mul, one_mul, div_mul_cancel₀ _ hden]
        rw [hlhs, ← hrel]
        dsimp [d]
        ring

/-! ## Section 3: Two-to-One Conic Pigeonhole for `DLFourthParam` -/

/-- Exact cardinality `(w + 1) / 2` of the set of squares in `ZMod w` for any odd prime `w`. -/
lemma card_squares_zmod {w : ℕ} [Fact w.Prime] (hwne : w ≠ 2) :
    (Finset.univ.image (fun x : ZMod w => x ^ 2)).card = (w + 1) / 2 := by
  have hwp : w.Prime := Fact.out
  have hwodd : w % 2 = 1 := by
    rcases hwp.eq_two_or_odd with rfl | h
    · exact absurd rfl hwne
    · exact h
  let halfSet : Finset ℕ := Finset.range ((w + 1) / 2)
  let phi : ℕ → ZMod w := fun k => (k : ZMod w) ^ 2
  have himg_eq :
      Finset.univ.image (fun x : ZMod w => x ^ 2) = halfSet.image phi := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, halfSet, Finset.mem_range, phi]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hle : x.val < (w + 1) / 2
      · exact ⟨x.val, hle, by simp⟩
      · refine ⟨w - x.val, ?_, ?_⟩
        · have hlt : x.val < w := x.val_lt
          omega
        · have hcast : ((w - x.val : ℕ) : ZMod w) = -x := by
            have hle_w : x.val ≤ w := le_of_lt x.val_lt
            rw [Nat.cast_sub hle_w, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
          rw [hcast, neg_sq]
    · rintro ⟨k, _, rfl⟩
      exact ⟨(k : ZMod w), rfl⟩
  rw [himg_eq, Finset.card_image_of_injOn]
  · simp [halfSet]
  · intro a ha b hb heq
    dsimp [halfSet] at ha hb
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    dsimp [phi] at heq
    have hdiff : ((a : ZMod w) - (b : ZMod w)) * ((a : ZMod w) + (b : ZMod w)) = 0 := by
      linear_combination heq
    rcases mul_eq_zero.mp hdiff with hsub | hadd
    · have ha_lt : a < w := by omega
      have hb_lt : b < w := by omega
      have hcast_eq : (a : ZMod w) = (b : ZMod w) := sub_eq_zero.mp hsub
      have hval_a : (a : ZMod w).val = a := ZMod.val_natCast_of_lt ha_lt
      have hval_b : (b : ZMod w).val = b := ZMod.val_natCast_of_lt hb_lt
      rw [← hval_a, ← hval_b, hcast_eq]
    · have hsum_lt : a + b < w := by omega
      have hcast_sum : ((a + b : ℕ) : ZMod w) = 0 := by simpa [Nat.cast_add] using hadd
      have hval_sum : ((a + b : ℕ) : ZMod w).val = a + b := ZMod.val_natCast_of_lt hsum_lt
      have hzero_val : ((0 : ZMod w).val) = 0 := ZMod.val_zero
      rw [hcast_sum, hzero_val] at hval_sum
      omega

open Classical in
/-- At most `(w + 1) / 2` elements `W : ZMod w` satisfy `IsSquare (W^2 - 16)` (`w > 5` prime). -/
lemma card_filter_sq_sub_sixteen_le {w : ℕ} [Fact w.Prime] (hwgt : 5 < w) :
    (Finset.univ.filter (fun W : ZMod w => IsSquare (W ^ 2 - 16))).card ≤ (w + 1) / 2 := by
  have htwo : (2 : ZMod w) ≠ 0 := by simpa using zmod_natCast_ne_zero_of_lt 2 (by omega) (by omega)
  have hfour : (4 : ZMod w) ≠ 0 := by simpa using zmod_natCast_ne_zero_of_lt 4 (by omega) (by omega)
  have hacht : (8 : ZMod w) ≠ 0 := by
    have : (8 : ZMod w) = (2 : ZMod w) * (4 : ZMod w) := by norm_num
    rw [this]; exact mul_ne_zero htwo hfour
  have hsixteen : (16 : ZMod w) ≠ 0 := by
    have : (16 : ZMod w) = (4 : ZMod w) * (4 : ZMod w) := by norm_num
    rw [this]; exact mul_ne_zero hfour hfour
  have hfour_ne_neg : (4 : ZMod w) ≠ -4 := by
    intro heq
    have : (8 : ZMod w) = 0 := by linear_combination heq
    exact hacht this
  let Ssq : Finset (ZMod w) := Finset.univ.filter (fun W : ZMod w => IsSquare (W ^ 2 - 16))
  have hmem_four : (4 : ZMod w) ∈ Ssq := by
    simp only [Ssq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨0, by norm_num⟩
  have hmem_neg_four : (-4 : ZMod w) ∈ Ssq := by
    simp only [Ssq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨0, by norm_num⟩
  let Srest : Finset (ZMod w) := (Ssq.erase 4).erase (-4)
  have hmem_neg_erase : (-4 : ZMod w) ∈ Ssq.erase 4 :=
    Finset.mem_erase.mpr ⟨hfour_ne_neg.symm, hmem_neg_four⟩
  have hcard_Srest : Srest.card + 2 = Ssq.card := by
    dsimp [Srest]
    have hc_first : (Ssq.erase 4).card + 1 = Ssq.card := Finset.card_erase_add_one hmem_four
    have hc_second : ((Ssq.erase 4).erase (-4)).card + 1 = (Ssq.erase 4).card :=
      Finset.card_erase_add_one hmem_neg_erase
    omega
  let Urest : Finset (ZMod w) := ((Finset.univ.erase (0 : ZMod w)).erase 4).erase (-4)
  have hcard_Urest : Urest.card = w - 3 := by
    dsimp [Urest]
    have hzero_univ : (0 : ZMod w) ∈ (Finset.univ : Finset (ZMod w)) := Finset.mem_univ 0
    have hfour_e : (4 : ZMod w) ∈ (Finset.univ : Finset (ZMod w)).erase 0 :=
      Finset.mem_erase.mpr ⟨hfour, Finset.mem_univ 4⟩
    have hneg_e : (-4 : ZMod w) ∈ ((Finset.univ : Finset (ZMod w)).erase 0).erase 4 :=
      Finset.mem_erase.mpr ⟨hfour_ne_neg.symm,
        Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hfour, Finset.mem_univ (-4)⟩⟩
    have hcA := Finset.card_erase_add_one hzero_univ
    have hcB := Finset.card_erase_add_one hfour_e
    have hcC := Finset.card_erase_add_one hneg_e
    rw [Finset.card_univ, ZMod.card w] at hcA
    omega
  let f : ZMod w → ZMod w := fun u => (u + 16 / u) / 2
  let fiber : ZMod w → Finset (ZMod w) := fun W => Urest.filter (fun u => f u = W)
  have hdisj : (Srest : Set (ZMod w)).PairwiseDisjoint fiber := by
    intro Wa _ Wb _ hne
    change Disjoint (fiber Wa) (fiber Wb)
    rw [Finset.disjoint_left]
    intro u hua hub
    simp only [fiber, Finset.mem_filter] at hua hub
    exact hne (hua.2.symm.trans hub.2)
  have hsub : Srest.biUnion fiber ⊆ Urest := by
    intro u hu
    rw [Finset.mem_biUnion] at hu
    rcases hu with ⟨_, _, hfu⟩
    exact (Finset.mem_filter.mp hfu).1
  have htwo_le : ∀ W ∈ Srest, 2 ≤ (fiber W).card := by
    intro W hW
    have hW_ne_neg : W ≠ -4 := (Finset.mem_erase.mp hW).1
    have hW_e : W ∈ Ssq.erase 4 := (Finset.mem_erase.mp hW).2
    have hW_ne_pos : W ≠ 4 := (Finset.mem_erase.mp hW_e).1
    have hW_sq : IsSquare (W ^ 2 - 16) := (Finset.mem_filter.mp (Finset.erase_subset _ _ hW_e)).2
    rcases hW_sq with ⟨V, hV⟩
    let u : ZMod w := W - V
    have hu_prod : u * (W + V) = 16 := by
      calc u * (W + V) = W ^ 2 - V * V := by dsimp [u]; ring
        _ = W ^ 2 - (W ^ 2 - 16) := by rw [← hV]
        _ = 16 := by ring
    have hu_ne_zero : u ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hu_prod
      exact hsixteen hu_prod.symm
    have hWV : W + V = 16 / u := by
      apply mul_left_cancel₀ hu_ne_zero
      rw [hu_prod]
      field_simp [hu_ne_zero]
    have hfu : f u = W := by
      dsimp [f]
      have hsum : u + (W + V) = 2 * W := by dsimp [u]; ring
      rw [← hWV, hsum]
      field_simp [htwo]
    have hu_ne_four : u ≠ 4 := by
      intro hu4
      apply hW_ne_pos
      rw [← hfu, hu4]
      dsimp [f]
      field_simp [hfour, htwo]
      ring
    have hu_ne_neg_four : u ≠ -4 := by
      intro hum4
      apply hW_ne_neg
      rw [← hfu, hum4]
      dsimp [f]
      have hnf : (-4 : ZMod w) ≠ 0 := neg_ne_zero.mpr hfour
      field_simp [hnf, htwo]
      ring
    let uDual : ZMod w := 16 / u
    have huDual_ne_zero : uDual ≠ 0 := div_ne_zero hsixteen hu_ne_zero
    have hfuDual : f uDual = W := by
      rw [← hfu]
      dsimp [f, uDual]
      field_simp [hu_ne_zero, hsixteen, htwo]
      ring
    have huDual_ne_four : uDual ≠ 4 := by
      intro hd4
      apply hW_ne_pos
      rw [← hfuDual, hd4]
      dsimp [f]
      field_simp [hfour, htwo]
      ring
    have huDual_ne_neg_four : uDual ≠ -4 := by
      intro hdm4
      apply hW_ne_neg
      rw [← hfuDual, hdm4]
      dsimp [f]
      have hnf : (-4 : ZMod w) ≠ 0 := neg_ne_zero.mpr hfour
      field_simp [hnf, htwo]
      ring
    have hu_ne_dual : u ≠ uDual := by
      intro heq
      dsimp [uDual] at heq
      have hsq16 : u ^ 2 = 16 := by
        rw [sq, ← eq_div_iff hu_ne_zero]
        exact heq
      have hfact : (u - 4) * (u + 4) = 0 := by linear_combination hsq16
      rcases mul_eq_zero.mp hfact with hp | hm
      · exact hu_ne_four (sub_eq_zero.mp hp)
      · exact hu_ne_neg_four (eq_neg_of_add_eq_zero_left hm)
    have hu_mem : u ∈ fiber W := by
      simp only [fiber, Urest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨⟨hu_ne_neg_four, hu_ne_four, hu_ne_zero⟩, hfu⟩
    have huDual_mem : uDual ∈ fiber W := by
      simp only [fiber, Urest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨⟨huDual_ne_neg_four, huDual_ne_four, huDual_ne_zero⟩, hfuDual⟩
    have hpair_sub : ({u, uDual} : Finset (ZMod w)) ⊆ fiber W := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hu_mem
      · exact huDual_mem
    have hpair_card : ({u, uDual} : Finset (ZMod w)).card = 2 :=
      Finset.card_pair hu_ne_dual
    rw [← hpair_card]
    exact Finset.card_le_card hpair_sub
  have hsum_le : 2 * Srest.card ≤ Urest.card := by
    calc 2 * Srest.card
        = ∑ _ ∈ Srest, 2 := by simp [mul_comm]
      _ ≤ ∑ W ∈ Srest, (fiber W).card := Finset.sum_le_sum htwo_le
      _ = (Srest.biUnion fiber).card := (Finset.card_biUnion hdisj).symm
      _ ≤ Urest.card := Finset.card_le_card hsub
  rw [hcard_Urest] at hsum_le
  have hfinal : Ssq.card ≤ (w + 1) / 2 := by omega
  exact hfinal

open Classical in
/-- **Finite-Field Target Witness for `DLFourthParam`**:
For every prime `w > 5` with `¬ IsSquare (5 : ZMod w)` and `¬ IsSquare (-3 : ZMod w)`, there
exists `t : ZMod w` such that `t^2 + t + 1 ≠ 0`, `33 * t^2 + 25 * t + 25 ≠ 0`, and
`IsSquare ((33 * t^2 + 25 * t + 25) / (5 * (t^2 + t + 1)) : ZMod w)`. -/
theorem exists_zmod_witness_DLFourthParam {w : ℕ} [Fact w.Prime] (hwgt : 5 < w)
    (hnotFive : ¬ IsSquare (5 : ZMod w)) (hnotThree : ¬ IsSquare (-3 : ZMod w)) :
    ∃ t : ZMod w, t ^ 2 + t + 1 ≠ 0 ∧ 33 * t ^ 2 + 25 * t + 25 ≠ 0 ∧
      IsSquare ((33 * t ^ 2 + 25 * t + 25) / (5 * (t ^ 2 + t + 1))) := by
  have hwne2 : w ≠ 2 := by omega
  have htwo : (2 : ZMod w) ≠ 0 := by simpa using zmod_natCast_ne_zero_of_lt 2 (by omega) (by omega)
  have hfour : (4 : ZMod w) ≠ 0 := by simpa using zmod_natCast_ne_zero_of_lt 4 (by omega) (by omega)
  have hfive : (5 : ZMod w) ≠ 0 := by simpa using zmod_natCast_ne_zero_of_lt 5 (by omega) hwgt
  have htwentyFive : (25 : ZMod w) ≠ 0 := by
    have : (25 : ZMod w) = (5 : ZMod w) * (5 : ZMod w) := by norm_num
    rw [this]; exact mul_ne_zero hfive hfive
  have hcyc_ne : ∀ x : ZMod w, x ^ 2 + x + 1 ≠ 0 := by
    intro x hz
    apply hnotThree
    refine ⟨2 * x + 1, ?_⟩
    linear_combination -4 * hz
  let Wmap : ZMod w → ZMod w := fun s => 25 * (s ^ 2 + s) + 29
  let imW : Finset (ZMod w) := Finset.univ.image Wmap
  let sqSet : Finset (ZMod w) := Finset.univ.image (fun x : ZMod w => x ^ 2)
  let aff : ZMod w → ZMod w := fun u => 25 * (u - 1) / 4 + 29
  have himW_eq : imW = sqSet.image aff := by
    ext y
    simp only [imW, sqSet, Finset.mem_image, Finset.mem_univ, true_and, Wmap, aff]
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨(2 * s + 1) ^ 2, ⟨2 * s + 1, rfl⟩, ?_⟩
      field_simp [hfour]
      ring
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨(x - 1) / 2, ?_⟩
      field_simp [htwo, hfour]
      ring
  have haff_inj : Set.InjOn aff (sqSet : Set (ZMod w)) := by
    intro u _ v _ huv
    dsimp [aff] at huv
    apply mul_left_cancel₀ htwentyFive
    have hmul : (4 : ZMod w) * (25 * (u - 1) / 4 + 29) = (4 : ZMod w) * (25 * (v - 1) / 4 + 29) :=
      congrArg ((4 : ZMod w) * ·) huv
    field_simp [hfour] at hmul
    linear_combination hmul
  have hcard_imW : imW.card = (w + 1) / 2 := by
    rw [himW_eq, Finset.card_image_of_injOn haff_inj, card_squares_zmod hwne2]
  have hfour_not_mem : (4 : ZMod w) ∉ imW := by
    simp only [imW, Finset.mem_image, Finset.mem_univ, true_and, Wmap]
    rintro ⟨s, hs⟩
    have hmul : (25 : ZMod w) * (s ^ 2 + s + 1) = 0 := by linear_combination hs
    exact hcyc_ne s ((mul_eq_zero.mp hmul).resolve_left htwentyFive)
  let Ssq : Finset (ZMod w) := Finset.univ.filter (fun W : ZMod w => IsSquare (W ^ 2 - 16))
  have hcard_Ssq : Ssq.card ≤ (w + 1) / 2 := card_filter_sq_sub_sixteen_le hwgt
  have hfour_in_Ssq : (4 : ZMod w) ∈ Ssq := by
    simp only [Ssq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨0, by norm_num⟩
  have hnot_sub : ¬ (imW ⊆ Ssq) := by
    intro hsub
    have hins_sub : insert (4 : ZMod w) imW ⊆ Ssq :=
      Finset.insert_subset_iff.mpr ⟨hfour_in_Ssq, hsub⟩
    have herase_ins : (insert (4 : ZMod w) imW).erase 4 = imW :=
      Finset.erase_insert hfour_not_mem
    have hcard_ins : imW.card + 1 = (insert (4 : ZMod w) imW).card := by
      have h1 := Finset.card_erase_add_one (Finset.mem_insert_self (4 : ZMod w) imW)
      rwa [herase_ins] at h1
    have hle := Finset.card_le_card hins_sub
    rw [← hcard_ins, hcard_imW] at hle
    omega
  obtain ⟨wVal, hwVal_mem, hwVal_not_sq⟩ := Finset.not_subset.mp hnot_sub
  have hwVal_nsq : ¬ IsSquare (wVal ^ 2 - 16) := by
    intro hsq
    exact hwVal_not_sq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq⟩)
  simp only [imW, Finset.mem_image, Finset.mem_univ, true_and] at hwVal_mem
  rcases hwVal_mem with ⟨sRaw, rfl⟩
  obtain ⟨s, hs_ne, hs_eq⟩ : ∃ s : ZMod w, s ≠ 0 ∧ Wmap s = Wmap sRaw := by
    by_cases hsz : sRaw = 0
    · refine ⟨-1, neg_ne_zero.mpr one_ne_zero, ?_⟩
      rw [hsz]
      dsimp [Wmap]
      ring
    · exact ⟨sRaw, hsz, rfl⟩
  rw [← hs_eq] at hwVal_nsq
  let t : ZMod w := s⁻¹
  have ht_ne : t ≠ 0 := inv_ne_zero hs_ne
  have hs_inv : s = 1 / t := by
    dsimp [t]
    rw [one_div, inv_inv]
  let fac : ZMod w := (5 * (t ^ 2 + t + 1)) / (t ^ 2)
  have hfac_ne : fac ≠ 0 :=
    div_ne_zero (mul_ne_zero hfive (hcyc_ne t)) (pow_ne_zero 2 ht_ne)
  have hid :
      Wmap s ^ 2 - 16 =
        (fac ^ 2 * (5 : ZMod w)) *
          ((33 * t ^ 2 + 25 * t + 25) / (5 * (t ^ 2 + t + 1))) := by
    have hcyc_t : t ^ 2 + t + 1 ≠ 0 := hcyc_ne t
    have hden5 : 5 * (t ^ 2 + t + 1) ≠ 0 := mul_ne_zero hfive hcyc_t
    dsimp [Wmap, fac]
    rw [hs_inv]
    field_simp
    ring
  have hnum_ne : 33 * t ^ 2 + 25 * t + 25 ≠ 0 := by
    intro hz
    rw [hz, zero_div, mul_zero] at hid
    exact hwVal_nsq (hid ▸ ⟨0, by ring⟩)
  have hfirst_nsq : ¬ IsSquare (fac ^ 2 * (5 : ZMod w)) := by
    rintro ⟨r, hr⟩
    apply hnotFive
    refine ⟨r / fac, ?_⟩
    rw [div_mul_div_comm, ← sq fac, ← hr, mul_div_cancel_left₀ _ (pow_ne_zero 2 hfac_ne)]
  have hquot_sq :
      IsSquare ((Wmap s ^ 2 - 16) / (fac ^ 2 * (5 : ZMod w))) :=
    zmod_isSquare_div_of_not_isSquare hwVal_nsq hfirst_nsq
  have hquot_eq :
      (Wmap s ^ 2 - 16) / (fac ^ 2 * (5 : ZMod w)) =
        (33 * t ^ 2 + 25 * t + 25) / (5 * (t ^ 2 + t + 1)) := by
    rw [hid, mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero 2 hfac_ne) hfive)]
  rw [hquot_eq] at hquot_sq
  exact ⟨t, hcyc_ne t, hnum_ne, hquot_sq⟩

/-! ## Section 4: CRT-Lifted Integer Target Witnesses Across All Odd Primes -/

/-- If `A = r^2 * U` with `r ≠ 0`, `Squarefree U`, and `A = num / den` where `p` divides neither
`num` nor `den`, then `¬ (p ∣ U)`. -/
lemma not_prime_dvd_squarefree_of_unit_frac {p U : ℕ} (hp : p.Prime) (hsq : Squarefree U)
    {r A : ℚ} {num den : ℤ} (hr : r ≠ 0) (hA : A = r ^ 2 * (U : ℚ))
    (hfrac : A = (num : ℚ) / (den : ℚ))
    (hnum : ¬ ((p : ℤ) ∣ num)) (hden : ¬ ((p : ℤ) ∣ den)) :
    ¬ (p ∣ U) := by
  intro hdvdU
  rcases hdvdU with ⟨qU, hqU⟩
  have hnot_qU : ¬ (p ∣ qU) := by
    intro hdvd_q
    rcases hdvd_q with ⟨k, rfl⟩
    have hpp : p * p ∣ U := ⟨k, by rw [hqU]; ring⟩
    exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))
  have hnot_qUZ : ¬ ((p : ℤ) ∣ (qU : ℤ)) := fun h => hnot_qU (Int.ofNat_dvd.mp h)
  have hdenz : den ≠ 0 := fun hz => hden (hz ▸ dvd_zero _)
  have hnumz : num ≠ 0 := fun hz => hnum (hz ▸ dvd_zero _)
  have hdenq : (den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdenz
  have hrdenq : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hcross_q :
      (num : ℚ) * ((r.den : ℤ) : ℚ) ^ 2 =
        (den : ℚ) * (r.num : ℚ) ^ 2 * ((U : ℤ) : ℚ) := by
    have hfirst : (num : ℚ) / (den : ℚ) = ((r.num : ℚ) ^ 2 / (r.den : ℚ) ^ 2) * (U : ℚ) := by
      rw [← div_pow, Rat.num_div_den, ← hA, hfrac]
    have hsecond : (num : ℚ) / (den : ℚ) = ((r.num : ℚ) ^ 2 * (U : ℚ)) / (r.den : ℚ) ^ 2 := by
      rw [hfirst, div_mul_eq_mul_div]
    have hthird := (div_eq_div_iff hdenq (pow_ne_zero 2 hrdenq)).mp hsecond
    push_cast
    linarith
  have hcross : num * (r.den : ℤ) ^ 2 = den * r.num ^ 2 * ((p : ℤ) * (qU : ℤ)) := by
    have hraw : num * (r.den : ℤ) ^ 2 = den * r.num ^ 2 * (U : ℤ) := by exact_mod_cast hcross_q
    rw [hqU] at hraw
    simpa [Nat.cast_mul] using hraw
  have hrnum_ne : r.num ≠ 0 := Rat.num_ne_zero.mpr hr
  have hrden_ne : (r.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr r.den_nz
  have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hqU_ne : (qU : ℤ) ≠ 0 := fun hz => hnot_qUZ (hz ▸ dvd_zero _)
  have : Fact p.Prime := ⟨hp⟩
  have hval := congrArg (padicValInt p) hcross
  have hlhs_even : Even (padicValInt p (num * (r.den : ℤ) ^ 2)) := by
    rw [padicValInt.mul hnumz (pow_ne_zero 2 hrden_ne),
      padicValInt.eq_zero_of_not_dvd hnum, zero_add, sq,
      padicValInt.mul hrden_ne hrden_ne]
    exact ⟨padicValInt p (r.den : ℤ), rfl⟩
  have hrhs_odd : Odd (padicValInt p (den * r.num ^ 2 * ((p : ℤ) * (qU : ℤ)))) := by
    rw [padicValInt.mul (mul_ne_zero hdenz (pow_ne_zero 2 hrnum_ne)) (mul_ne_zero hp_ne hqU_ne),
      padicValInt.mul hdenz (pow_ne_zero 2 hrnum_ne),
      padicValInt.mul hp_ne hqU_ne,
      padicValInt.eq_zero_of_not_dvd hden,
      padicValInt.self hp.one_lt,
      padicValInt.eq_zero_of_not_dvd hnot_qUZ,
      sq, padicValInt.mul hrnum_ne hrnum_ne]
    exact ⟨padicValInt p r.num, by ring⟩
  rw [hval] at hlhs_even
  exact (Nat.not_odd_iff_even.mpr hlhs_even) hrhs_odd

/-- If `A = r^2 * U = num / den^2` with `Squarefree U`, `p ∤ num`, and `p ∤ den`, then `¬ (p ∣ U)`
and `legendreSym p U = legendreSym p num`. -/
lemma legendre_squarefree_of_sq_den_frac {p U : ℕ} (hp : p.Prime) (hsq : Squarefree U)
    {r A : ℚ} {num den : ℤ} (hr : r ≠ 0) (hA : A = r ^ 2 * (U : ℚ))
    (hfrac : A = (num : ℚ) / (den : ℚ) ^ 2)
    (hnum : ¬ ((p : ℤ) ∣ num)) (hden : ¬ ((p : ℤ) ∣ den)) :
    ¬ (p ∣ U) ∧ @legendreSym p ⟨hp⟩ (U : ℤ) = @legendreSym p ⟨hp⟩ num := by
  have : Fact p.Prime := ⟨hp⟩
  have hdensa : ¬ ((p : ℤ) ∣ den ^ 2) := by
    intro hdvd
    rcases int_prime_dvd_mul hp (by simpa [sq] using hdvd) with h | h <;> exact hden h
  have hnotU : ¬ (p ∣ U) :=
    not_prime_dvd_squarefree_of_unit_frac hp hsq hr hA
      (by simpa [Int.cast_pow] using hfrac) hnum hdensa
  refine ⟨hnotU, ?_⟩
  have hnotUZ : ¬ ((p : ℤ) ∣ (U : ℤ)) := fun h => hnotU (Int.ofNat_dvd.mp h)
  have hdenz : den ≠ 0 := fun hz => hden (hz ▸ dvd_zero _)
  have hdenq : (den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdenz
  have hrdenq : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hcross_q :
      (num : ℚ) * ((r.den : ℤ) : ℚ) ^ 2 =
        ((den : ℚ) * (r.num : ℚ)) ^ 2 * ((U : ℤ) : ℚ) := by
    have hfirst : (num : ℚ) / (den : ℚ) ^ 2 = ((r.num : ℚ) ^ 2 / (r.den : ℚ) ^ 2) * (U : ℚ) := by
      rw [← div_pow, Rat.num_div_den, ← hA, hfrac]
    have hsecond : (num : ℚ) / (den : ℚ) ^ 2 = ((r.num : ℚ) ^ 2 * (U : ℚ)) / (r.den : ℚ) ^ 2 := by
      rw [hfirst, div_mul_eq_mul_div]
    have hthird := (div_eq_div_iff (pow_ne_zero 2 hdenq) (pow_ne_zero 2 hrdenq)).mp hsecond
    push_cast
    linarith
  have hcross : num * (r.den : ℤ) ^ 2 = (den * r.num) ^ 2 * (U : ℤ) := by
    exact_mod_cast hcross_q
  have hnot_rden : ¬ ((p : ℤ) ∣ (r.den : ℤ)) := by
    intro hdvd_rd
    have hdvd_rhs : (p : ℤ) ∣ (den * r.num) ^ 2 * (U : ℤ) := by
      rw [← hcross]
      exact dvd_mul_of_dvd_right (dvd_pow hdvd_rd two_ne_zero) num
    have hdvd_sq : (p : ℤ) ∣ (den * r.num) ^ 2 :=
      (int_prime_dvd_mul hp hdvd_rhs).resolve_right hnotUZ
    have hdvd_prod : (p : ℤ) ∣ den * r.num :=
      (int_prime_dvd_mul hp (by simpa [sq] using hdvd_sq)).elim id id
    have hdvd_rnum : (p : ℤ) ∣ r.num := (int_prime_dvd_mul hp hdvd_prod).resolve_left hden
    have hpg : p ∣ Nat.gcd r.num.natAbs r.den :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hdvd_rnum) (Int.ofNat_dvd.mp hdvd_rd)
    rw [r.reduced] at hpg
    exact hp.not_dvd_one hpg
  have hnot_drn : ¬ ((p : ℤ) ∣ den * r.num) := by
    intro hdvd_drn
    have hdvd_lhs : (p : ℤ) ∣ num * (r.den : ℤ) ^ 2 := by
      rw [hcross]
      exact dvd_mul_of_dvd_left (dvd_pow hdvd_drn two_ne_zero) (U : ℤ)
    rcases int_prime_dvd_mul hp hdvd_lhs with hn | hrd2
    · exact hnum hn
    · exact hnot_rden ((int_prime_dvd_mul hp (by simpa [sq] using hrd2)).elim id id)
  have hrden_zmod : (((r.den : ℤ) : ZMod p)) ≠ 0 :=
    fun hz => hnot_rden ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
  have hdrn_zmod : ((den * r.num : ℤ) : ZMod p) ≠ 0 :=
    fun hz => hnot_drn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
  have hleg_eq := congrArg (legendreSym p) hcross
  rw [legendreSym.mul, sq (r.den : ℤ), legendreSym.mul, ← sq, legendreSym.sq_one p hrden_zmod,
    legendreSym.mul, sq (den * r.num), legendreSym.mul, ← sq, legendreSym.sq_one p hdrn_zmod,
    mul_one, one_mul] at hleg_eq
  exact hleg_eq.symm

/-- If `A = r^2 * U = num / (p * qDen)` where `p ∤ num` and `p ∤ qDen`, then `p ∣ U`. -/
lemma prime_dvd_squarefree_of_simple_pole_frac {p U : ℕ} (hp : p.Prime)
    {r A : ℚ} {num qDen : ℤ} (hr : r ≠ 0) (hUpos : 0 < U) (hA : A = r ^ 2 * (U : ℚ))
    (hfrac : A = (num : ℚ) / ((p : ℚ) * (qDen : ℚ)))
    (hnum : ¬ ((p : ℤ) ∣ num)) (hqDen : ¬ ((p : ℤ) ∣ qDen)) :
    p ∣ U := by
  by_contra hnotU
  have hnotUZ : ¬ ((p : ℤ) ∣ (U : ℤ)) := fun h => hnotU (Int.ofNat_dvd.mp h)
  have hnumz : num ≠ 0 := fun hz => hnum (hz ▸ dvd_zero _)
  have hqDenz : qDen ≠ 0 := fun hz => hqDen (hz ▸ dvd_zero _)
  have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hdenq : (p : ℚ) * (qDen : ℚ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero) (Int.cast_ne_zero.mpr hqDenz)
  have hrdenq : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hcross_q :
      (num : ℚ) * ((r.den : ℤ) : ℚ) ^ 2 =
        ((p : ℤ) : ℚ) * (qDen : ℚ) * (r.num : ℚ) ^ 2 * ((U : ℤ) : ℚ) := by
    have hfirst : (num : ℚ) / ((p : ℚ) * (qDen : ℚ)) =
        ((r.num : ℚ) ^ 2 / (r.den : ℚ) ^ 2) * (U : ℚ) := by
      rw [← div_pow, Rat.num_div_den, ← hA, hfrac]
    have hsecond : (num : ℚ) / ((p : ℚ) * (qDen : ℚ)) =
        ((r.num : ℚ) ^ 2 * (U : ℚ)) / (r.den : ℚ) ^ 2 := by
      rw [hfirst, div_mul_eq_mul_div]
    have hthird := (div_eq_div_iff hdenq (pow_ne_zero 2 hrdenq)).mp hsecond
    push_cast
    linarith
  have hcross : num * (r.den : ℤ) ^ 2 = (p : ℤ) * qDen * r.num ^ 2 * (U : ℤ) := by
    exact_mod_cast hcross_q
  have hrnum_ne : r.num ≠ 0 := Rat.num_ne_zero.mpr hr
  have hrden_ne : (r.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr r.den_nz
  have hU_ne : (U : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hUpos)
  have : Fact p.Prime := ⟨hp⟩
  have hval := congrArg (padicValInt p) hcross
  have hlhs_even : Even (padicValInt p (num * (r.den : ℤ) ^ 2)) := by
    rw [padicValInt.mul hnumz (pow_ne_zero 2 hrden_ne),
      padicValInt.eq_zero_of_not_dvd hnum, zero_add, sq,
      padicValInt.mul hrden_ne hrden_ne]
    exact ⟨padicValInt p (r.den : ℤ), rfl⟩
  have hrhs_odd : Odd (padicValInt p ((p : ℤ) * qDen * r.num ^ 2 * (U : ℤ))) := by
    rw [padicValInt.mul (mul_ne_zero (mul_ne_zero hp_ne hqDenz) (pow_ne_zero 2 hrnum_ne)) hU_ne,
      padicValInt.mul (mul_ne_zero hp_ne hqDenz) (pow_ne_zero 2 hrnum_ne),
      padicValInt.mul hp_ne hqDenz,
      padicValInt.self hp.one_lt,
      padicValInt.eq_zero_of_not_dvd hqDen,
      padicValInt.eq_zero_of_not_dvd hnotUZ,
      sq, padicValInt.mul hrnum_ne hrnum_ne]
    exact ⟨padicValInt p r.num, by ring⟩
  rw [hval] at hlhs_even
  exact (Nat.not_odd_iff_even.mpr hlhs_even) hrhs_odd

/-- Witness at `w = 5`: `t = 2` in `AFirstParam` with `DL = 29`. -/
theorem exists_witness_at_five :
    ∃ t : ℚ,
      (∀ (r : ℚ) (U : ℕ), r ≠ 0 → Squarefree U → AFirstParam t = r ^ 2 * (U : ℚ) →
        ¬ (5 ∣ U) ∧ ¬ (29 ∣ U) ∧ @legendreSym 5 ⟨by decide⟩ (U : ℤ) = -1) ∧
      @legendreSym 5 ⟨by decide⟩ 29 = 1 := by
  refine ⟨2, ?_, by decide⟩
  intro r U hr hsq hA
  have hfrac : AFirstParam 2 = (533 : ℤ) / (7 : ℤ) ^ 2 := by
    unfold AFirstParam aFirstParam
    norm_num
  have hfive := legendre_squarefree_of_sq_den_frac (p := 5) (by decide) hsq hr hA hfrac
    (by omega) (by omega)
  have htwentyNine : ¬ (29 ∣ U) :=
    not_prime_dvd_squarefree_of_unit_frac (p := 29) (by decide) hsq hr hA
      (show AFirstParam 2 = (533 : ℤ) / (49 : ℤ) by unfold AFirstParam aFirstParam; norm_num)
      (by omega) (by omega)
  have hleg533 : @legendreSym 5 ⟨by decide⟩ 533 = -1 := by decide
  exact ⟨hfive.1, htwentyNine, hfive.2.trans hleg533⟩

/-- Witness for `w = 3` or any odd prime `w > 3` with `IsSquare (-3 : ZMod w)` (Branch `AThirdParam`,
`DL = 5`): produces `t : ℚ` such that `AThirdParam t = numA / (w * qDen)` (`w ∤ numA`, `w ∤ qDen`),
`w ∣ UA`, `¬ (5 ∣ UA)`, and `¬ (w ∣ 5)`. -/
theorem exists_witness_third_pole {w : ℕ} (hwp : w.Prime)
    (hcond : w = 3 ∨ (3 < w ∧ IsSquare (-3 : ZMod w))) :
    ∃ (t : ℚ) (numA qDen : ℤ),
      ¬ ((w : ℤ) ∣ numA) ∧ ¬ ((w : ℤ) ∣ qDen) ∧ qDen ≠ 0 ∧
      AThirdParam t = (numA : ℚ) / ((w : ℚ) * (qDen : ℚ)) ∧
      ¬ (w ∣ 5) ∧
      (∀ (r : ℚ) (U : ℕ), r ≠ 0 → 0 < U → Squarefree U → AThirdParam t = r ^ 2 * (U : ℚ) →
        w ∣ U ∧ ¬ (5 ∣ U)) := by
  have hwne_five : w ≠ 5 := by
    rcases hcond with rfl | ⟨_, hsq⟩
    · omega
    · intro hfive
      subst hfive
      rcases hsq with ⟨r, hr⟩
      revert r hr
      decide
  have hwnot_five : ¬ (w ∣ 5) := by
    intro hdvd
    rcases (Nat.dvd_prime (by decide)).mp hdvd with hw1 | hw5
    · exact hwp.ne_one hw1
    · exact hwne_five hw5
  -- Construct an integer `tNat : ℕ` with `tNat % 5 = 1`, `w ∣ (tNat^2 + tNat + 1)`,
  -- and `¬ (w^2 ∣ (tNat^2 + tNat + 1))`!
  obtain ⟨tNat, htmod5, hwdvd, hwnot_sq⟩ :
      ∃ tNat : ℕ, tNat % 5 = 1 ∧ (w : ℤ) ∣ ((tNat : ℤ) ^ 2 + (tNat : ℤ) + 1) ∧
        ¬ ((w : ℤ) ^ 2 ∣ ((tNat : ℤ) ^ 2 + (tNat : ℤ) + 1)) := by
    rcases hcond with rfl | ⟨hwgt3, hsq⟩
    · refine ⟨1, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
    · have : Fact w.Prime := ⟨hwp⟩
      have htwo : (2 : ZMod w) ≠ 0 := by
        simpa using zmod_natCast_ne_zero_of_lt 2 (by omega) (by omega)
      have hthree : (3 : ZMod w) ≠ 0 := by
        simpa using zmod_natCast_ne_zero_of_lt 3 (by omega) hwgt3
      rcases hsq with ⟨d, hd⟩
      have hd_ne : d ≠ 0 := by
        intro hdz
        rw [hdz, mul_zero] at hd
        exact neg_ne_zero.mpr hthree hd
      let tMod : ZMod w := (d - 1) / 2
      have htMod_deriv : 2 * tMod + 1 = d := by
        dsimp [tMod]
        field_simp [htwo]
        ring
      let tBase : ℕ := tMod.val
      have hbase_dvd : (w : ℤ) ∣ ((tBase : ℤ) ^ 2 + (tBase : ℤ) + 1) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mp
        push_cast
        have hcast : (tBase : ZMod w) = tMod := ZMod.natCast_zmod_val tMod
        rw [hcast]
        have hfour : (4 : ZMod w) ≠ 0 := by
          have : (4 : ZMod w) = (2 : ZMod w) * (2 : ZMod w) := by norm_num
          rw [this]; exact mul_ne_zero htwo htwo
        apply mul_left_cancel₀ hfour
        have hcalc : (4 : ZMod w) * (tMod ^ 2 + tMod + 1) = (2 * tMod + 1) ^ 2 + 3 := by ring
        rw [hcalc, htMod_deriv, sq, ← hd]
        ring
      have hbase_deriv_ndvd : ¬ ((w : ℤ) ∣ (2 * (tBase : ℤ) + 1)) := by
        intro hdvd
        have hz : (((2 * (tBase : ℤ) + 1 : ℤ)) : ZMod w) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mpr hdvd
        push_cast at hz
        rw [show (tBase : ZMod w) = tMod from ZMod.natCast_zmod_val tMod, htMod_deriv] at hz
        exact hd_ne hz
      -- Lift to `tStep : ℕ` avoiding `w^2`!
      obtain ⟨tStep, hstep_dvd, hstep_nsq⟩ :
          ∃ tStep : ℕ, (w : ℤ) ∣ ((tStep : ℤ) ^ 2 + (tStep : ℤ) + 1) ∧
            ¬ ((w : ℤ) ^ 2 ∣ ((tStep : ℤ) ^ 2 + (tStep : ℤ) + 1)) := by
        by_cases hsq_dvd : (w : ℤ) ^ 2 ∣ ((tBase : ℤ) ^ 2 + (tBase : ℤ) + 1)
        · refine ⟨tBase + w, ?_, ?_⟩
          · push_cast
            have hrew :
                ((tBase : ℤ) + (w : ℤ)) ^ 2 + ((tBase : ℤ) + (w : ℤ)) + 1 =
                  ((tBase : ℤ) ^ 2 + (tBase : ℤ) + 1) +
                    (w : ℤ) * (2 * (tBase : ℤ) + 1 + (w : ℤ)) := by ring
            rw [hrew]
            exact dvd_add hbase_dvd (dvd_mul_right (w : ℤ) _)
          · intro hsq_next
            push_cast at hsq_next
            have hrew :
                ((tBase : ℤ) + (w : ℤ)) ^ 2 + ((tBase : ℤ) + (w : ℤ)) + 1 =
                  (((tBase : ℤ) ^ 2 + (tBase : ℤ) + 1) + (w : ℤ) ^ 2) +
                    (w : ℤ) * (2 * (tBase : ℤ) + 1) := by ring
            rw [hrew] at hsq_next
            have hadd_sq : (w : ℤ) ^ 2 ∣ (((tBase : ℤ) ^ 2 + (tBase : ℤ) + 1) + (w : ℤ) ^ 2) :=
              dvd_add hsq_dvd (dvd_refl _)
            have hmid : (w : ℤ) ^ 2 ∣ (w : ℤ) * (2 * (tBase : ℤ) + 1) := by
              have hsub := dvd_sub hsq_next hadd_sq
              rwa [add_sub_cancel_left] at hsub
            rcases hmid with ⟨k, hk⟩
            have hw_ne : (w : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hwp.ne_zero
            have hdiv : 2 * (tBase : ℤ) + 1 = (w : ℤ) * k := by
              apply mul_left_cancel₀ hw_ne
              linarith
            exact hbase_deriv_ndvd ⟨k, hdiv⟩
        · exact ⟨tBase, hbase_dvd, hsq_dvd⟩
      -- CRT between `w^2` and `5`!
      have hcop_w5 : Nat.Coprime w 5 :=
        (hwp.coprime_iff_not_dvd).mpr hwnot_five
      have hcop_sq5 : Nat.Coprime (w ^ 2) 5 := hcop_w5.pow_left 2
      let crt := Nat.chineseRemainder hcop_sq5 tStep 1
      refine ⟨crt.val, ?_, ?_, ?_⟩
      · have hm5 : crt.val % 5 = 1 % 5 := crt.property.2
        omega
      · have hmod_sq : (crt.val : ℤ) ≡ (tStep : ℤ) [ZMOD ((w : ℤ) ^ 2)] := by
          have hnat : crt.val ≡ tStep [MOD (w ^ 2)] := crt.property.1
          exact_mod_cast hnat
        have hpoly_mod :
            ((crt.val : ℤ) ^ 2 + (crt.val : ℤ) + 1) ≡
              ((tStep : ℤ) ^ 2 + (tStep : ℤ) + 1) [ZMOD ((w : ℤ) ^ 2)] :=
          ((hmod_sq.pow 2).add hmod_sq).add Int.ModEq.rfl
        have hdvd_diff :
            (w : ℤ) ^ 2 ∣
              (((crt.val : ℤ) ^ 2 + (crt.val : ℤ) + 1) -
                ((tStep : ℤ) ^ 2 + (tStep : ℤ) + 1)) :=
          Int.ModEq.dvd hpoly_mod.symm
        have hw_diff :
            (w : ℤ) ∣
              (((crt.val : ℤ) ^ 2 + (crt.val : ℤ) + 1) -
                ((tStep : ℤ) ^ 2 + (tStep : ℤ) + 1)) :=
          dvd_trans ⟨(w : ℤ), by ring⟩ hdvd_diff
        have hsum := dvd_add hstep_dvd hw_diff
        rwa [add_sub_cancel] at hsum
      · intro hsq_crt
        have hmod_sq : (crt.val : ℤ) ≡ (tStep : ℤ) [ZMOD ((w : ℤ) ^ 2)] := by
          have hnat : crt.val ≡ tStep [MOD (w ^ 2)] := crt.property.1
          exact_mod_cast hnat
        have hpoly_mod :
            ((crt.val : ℤ) ^ 2 + (crt.val : ℤ) + 1) ≡
              ((tStep : ℤ) ^ 2 + (tStep : ℤ) + 1) [ZMOD ((w : ℤ) ^ 2)] :=
          ((hmod_sq.pow 2).add hmod_sq).add Int.ModEq.rfl
        have hdvd_diff :
            (w : ℤ) ^ 2 ∣
              (((crt.val : ℤ) ^ 2 + (crt.val : ℤ) + 1) -
                ((tStep : ℤ) ^ 2 + (tStep : ℤ) + 1)) :=
          Int.ModEq.dvd hpoly_mod.symm
        have hsub := dvd_sub hsq_crt hdvd_diff
        rw [sub_sub_cancel] at hsub
        exact hstep_nsq hsub
  rcases hwdvd with ⟨qDen, hqDen_eq⟩
  have hnw_qDen : ¬ ((w : ℤ) ∣ qDen) := by
    rintro ⟨k, rfl⟩
    apply hwnot_sq
    refine ⟨k, ?_⟩
    rw [hqDen_eq]
    ring
  have hqDen_ne : qDen ≠ 0 := fun hz => hnw_qDen (hz ▸ dvd_zero _)
  let tInt : ℤ := (tNat : ℤ)
  let numA : ℤ := 13 * tInt ^ 2 + 5 * tInt + 5
  have hnw_tInt : ¬ ((w : ℤ) ∣ tInt) := by
    intro hdvd_t
    have hdvd_one : (w : ℤ) ∣ 1 := by
      have hrew : (1 : ℤ) = (tInt ^ 2 + tInt + 1) - tInt * (tInt + 1) := by ring
      rw [hrew]
      exact dvd_sub ⟨qDen, hqDen_eq⟩ (dvd_mul_of_dvd_left hdvd_t _)
    exact hwp.not_dvd_one (Int.ofNat_dvd.mp hdvd_one)
  have hnw_numA : ¬ ((w : ℤ) ∣ numA) := by
    intro hdvd_n
    have hrew : 8 * tInt ^ 2 = numA - 5 * (tInt ^ 2 + tInt + 1) := by
      dsimp [numA]; ring
    have hdvd_8t : (w : ℤ) ∣ 8 * tInt ^ 2 := by
      rw [hrew]
      exact dvd_sub hdvd_n (dvd_mul_of_dvd_right ⟨qDen, hqDen_eq⟩ 5)
    rcases int_prime_dvd_mul hwp hdvd_8t with h8 | ht2
    · have hwne2 : w ≠ 2 := by
        rcases hcond with rfl | ⟨hw3, _⟩ <;> omega
      have h8n : w ∣ 8 := Int.ofNat_dvd.mp h8
      have h2n : w ∣ 2 := hwp.dvd_of_dvd_pow (show w ∣ 2 ^ 3 from h8n)
      rcases (Nat.dvd_prime Nat.prime_two).mp h2n with hw1 | hw2
      · exact hwp.ne_one hw1
      · exact hwne2 hw2
    · exact hnw_tInt ((int_prime_dvd_mul hwp (by simpa [sq] using ht2)).elim id id)
  have hfrac : AThirdParam (tInt : ℚ) = (numA : ℚ) / ((w : ℚ) * (qDen : ℚ)) := by
    unfold AThirdParam
    have hden_eq : ((tInt : ℚ) ^ 2 + (tInt : ℚ) + 1) = (w : ℚ) * (qDen : ℚ) := by
      exact_mod_cast hqDen_eq
    have hden_ne : (tInt : ℚ) ^ 2 + (tInt : ℚ) + 1 ≠ 0 := sq_add_self_add_one_ne_zero _
    rw [← hden_eq, eq_div_iff hden_ne]
    dsimp [numA]
    push_cast
    rw [add_mul, div_mul_cancel₀ _ hden_ne]
    ring
  refine ⟨(tInt : ℚ), numA, qDen, hnw_numA, hnw_qDen, hqDen_ne, hfrac, hwnot_five, ?_⟩
  intro r U hr hUpos hUsq hAeq
  have hwU : w ∣ U :=
    prime_dvd_squarefree_of_simple_pole_frac hwp hr hUpos hAeq hfrac hnw_numA hnw_qDen
  have hnot5_num : ¬ ((5 : ℤ) ∣ numA) := by
    have ht5 : tInt % 5 = 1 := by dsimp [tInt]; omega
    intro hdvd5
    have hm : numA % 5 = 0 := Int.emod_eq_zero_of_dvd hdvd5
    dsimp [numA] at hm
    have htsq : tInt ^ 2 % 5 = 1 := by rw [sq, Int.mul_emod, ht5]; norm_num
    omega
  have hnot5_den : ¬ ((5 : ℤ) ∣ (tInt ^ 2 + tInt + 1)) := by
    have ht5 : tInt % 5 = 1 := by dsimp [tInt]; omega
    intro hdvd5
    have hm : (tInt ^ 2 + tInt + 1) % 5 = 0 := Int.emod_eq_zero_of_dvd hdvd5
    have htsq : tInt ^ 2 % 5 = 1 := by rw [sq, Int.mul_emod, ht5]; norm_num
    omega
  have hfrac_raw : AThirdParam (tInt : ℚ) = (numA : ℚ) / ((tInt ^ 2 + tInt + 1 : ℤ) : ℚ) := by
    rw [hfrac, hqDen_eq]
    push_cast
    rfl
  have hnot5U : ¬ (5 ∣ U) :=
    not_prime_dvd_squarefree_of_unit_frac (by decide) hUsq hr hAeq hfrac_raw hnot5_num hnot5_den
  exact ⟨hwU, hnot5U⟩

/-- Witness for `5 < w` prime with `IsSquare (5 : ZMod w)` and `¬ IsSquare (-3 : ZMod w)`:
either `AFirstParam t` or `ASecondParam t` produces `¬ (w ∣ UA)`, `¬ (5 ∣ UA)`, and
`legendreSym w UA = -1` (with `DL = 5`, `legendreSym w 5 = 1`). -/
theorem exists_witness_first_or_second {w : ℕ} (hwp : w.Prime) (hwgt : 5 < w)
    (hfive : IsSquare (5 : ZMod w)) (hnotThree : ¬ IsSquare (-3 : ZMod w)) :
    @legendreSym w ⟨hwp⟩ 5 = 1 ∧ ¬ (w ∣ 5) ∧
    ((∃ t : ℚ, ∀ (r : ℚ) (U : ℕ), r ≠ 0 → Squarefree U → AFirstParam t = r ^ 2 * (U : ℚ) →
        ¬ (w ∣ U) ∧ ¬ (5 ∣ U) ∧ @legendreSym w ⟨hwp⟩ (U : ℤ) = -1) ∨
     (∃ t : ℚ, ∀ (r : ℚ) (U : ℕ), r ≠ 0 → Squarefree U → ASecondParam t = r ^ 2 * (U : ℚ) →
        ¬ (w ∣ U) ∧ ¬ (5 ∣ U) ∧ @legendreSym w ⟨hwp⟩ (U : ℤ) = -1)) := by
  have : Fact w.Prime := ⟨hwp⟩
  have hwnot5 : ¬ (w ∣ 5) := by
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hfive_ne : ((5 : ℤ) : ZMod w) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt 5 (by omega) hwgt
  have hleg5 : legendreSym w 5 = 1 :=
    (legendreSym.eq_one_iff w hfive_ne).mpr (by simpa using hfive)
  refine ⟨hleg5, hwnot5, ?_⟩
  obtain ⟨aTarget, haTarget⟩ := exists_nonsquare_one_add_four_sq (by omega) hnotThree
  rcases mem_image_aFirst_or_aSecond_zmod hwgt hfive hnotThree aTarget with
    ⟨tMod, hdenMod, haEq⟩ | ⟨tMod, hdenMod, haEq⟩
  · -- Branch 1: `AFirstParam` with CRT `t ≡ tMod (mod w)` and `t ≡ 2 (mod 5)`!
    left
    have hcop : Nat.Coprime w 5 := (hwp.coprime_iff_not_dvd).mpr hwnot5
    let crt := Nat.chineseRemainder hcop tMod.val 2
    let tInt : ℤ := (crt.val : ℤ)
    have ht_zmod : (tInt : ZMod w) = tMod := by
      have hnat : crt.val ≡ tMod.val [MOD w] := crt.property.1
      have hcast : (crt.val : ZMod w) = (tMod.val : ZMod w) :=
        (ZMod.natCast_eq_natCast_iff _ _ w).mpr hnat
      simpa [tInt, ZMod.natCast_zmod_val] using hcast
    have ht_mod5 : tInt % 5 = 2 := by
      have hm : crt.val % 5 = 2 % 5 := crt.property.2
      dsimp [tInt]; omega
    refine ⟨(tInt : ℚ), ?_⟩
    intro r U hr hUsq hAeq
    let denA : ℤ := tInt ^ 2 + tInt + 1
    let numA : ℤ := denA ^ 2 + 4 * (denA + 2 * tInt) ^ 2
    have hfrac : AFirstParam (tInt : ℚ) = (numA : ℚ) / (denA : ℚ) ^ 2 := by
      unfold AFirstParam aFirstParam
      have hden_ne : (tInt : ℚ) ^ 2 + (tInt : ℚ) + 1 ≠ 0 := sq_add_self_add_one_ne_zero _
      have hdenA_eq : (denA : ℚ) = (tInt : ℚ) ^ 2 + (tInt : ℚ) + 1 := by
        dsimp [denA]; push_cast; rfl
      rw [hdenA_eq, eq_div_iff (pow_ne_zero 2 hden_ne)]
      have hstep :
          (1 + (2 * (tInt : ℚ)) / ((tInt : ℚ) ^ 2 + (tInt : ℚ) + 1)) *
            ((tInt : ℚ) ^ 2 + (tInt : ℚ) + 1) =
          ((tInt : ℚ) ^ 2 + (tInt : ℚ) + 1) + 2 * (tInt : ℚ) := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hden_ne]
      have hsq_step :
          (1 + (2 * (tInt : ℚ)) / ((tInt : ℚ) ^ 2 + (tInt : ℚ) + 1)) ^ 2 *
            ((tInt : ℚ) ^ 2 + (tInt : ℚ) + 1) ^ 2 =
          (((tInt : ℚ) ^ 2 + (tInt : ℚ) + 1) + 2 * (tInt : ℚ)) ^ 2 := by
        rw [← mul_pow, hstep]
      dsimp [numA, denA]
      push_cast
      linear_combination 4 * hsq_step
    have hden_zmod : (denA : ZMod w) = tMod ^ 2 + tMod + 1 := by
      dsimp [denA]; push_cast; rw [ht_zmod]
    have hnw_den : ¬ ((w : ℤ) ∣ denA) := by
      intro hdvd
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mpr hdvd
      rw [hden_zmod] at hz
      exact hdenMod hz
    have hnum_zmod : (numA : ZMod w) = (tMod ^ 2 + tMod + 1) ^ 2 * (1 + 4 * aTarget ^ 2) := by
      have ha_mul :
          aTarget * (tMod ^ 2 + tMod + 1) = (tMod ^ 2 + tMod + 1) + 2 * tMod := by
        rw [← haEq, add_mul, one_mul, div_mul_cancel₀ _ hdenMod]
      have ha_sq :
          aTarget ^ 2 * (tMod ^ 2 + tMod + 1) ^ 2 = ((tMod ^ 2 + tMod + 1) + 2 * tMod) ^ 2 := by
        rw [← mul_pow, ha_mul]
      dsimp [numA, denA]
      push_cast
      rw [ht_zmod]
      linear_combination -4 * ha_sq
    have hnum_nsq : ¬ IsSquare (numA : ZMod w) := by
      rw [hnum_zmod]
      rintro ⟨rq, hrq⟩
      apply haTarget
      refine ⟨rq / (tMod ^ 2 + tMod + 1), ?_⟩
      rw [div_mul_div_comm, ← sq (tMod ^ 2 + tMod + 1), ← hrq,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hdenMod)]
    have hnw_num : ¬ ((w : ℤ) ∣ numA) := by
      intro hdvd
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mpr hdvd
      exact hnum_nsq (hz ▸ ⟨0, by ring⟩)
    have hw_res := legendre_squarefree_of_sq_den_frac hwp hUsq hr hAeq hfrac hnw_num hnw_den
    have hleg_num : legendreSym w numA = -1 := (legendreSym.eq_neg_one_iff w).mpr hnum_nsq
    have hnot5_den : ¬ ((5 : ℤ) ∣ denA ^ 2) := by
      intro hdvd5
      have hd5 : (5 : ℤ) ∣ denA :=
        (int_prime_dvd_mul (by decide) (by simpa [sq] using hdvd5)).elim id id
      have hm : denA % 5 = 0 := Int.emod_eq_zero_of_dvd hd5
      dsimp [denA] at hm
      have htsq : tInt ^ 2 % 5 = 4 := by rw [sq, Int.mul_emod, ht_mod5]; norm_num
      omega
    have hnot5_num : ¬ ((5 : ℤ) ∣ numA) := by
      intro hdvd5
      have hm : numA % 5 = 0 := Int.emod_eq_zero_of_dvd hdvd5
      dsimp [numA, denA] at hm
      have htsq : tInt ^ 2 % 5 = 4 := by rw [sq, Int.mul_emod, ht_mod5]; norm_num
      have hden5 : (tInt ^ 2 + tInt + 1) % 5 = 2 := by omega
      have hlin5 : (tInt ^ 2 + tInt + 1 + 2 * tInt) % 5 = 1 := by omega
      have h1 : (tInt ^ 2 + tInt + 1) ^ 2 % 5 = 4 := by
        rw [sq, Int.mul_emod, hden5]; norm_num
      have h2 : (tInt ^ 2 + tInt + 1 + 2 * tInt) ^ 2 % 5 = 1 := by
        rw [sq, Int.mul_emod, hlin5]; norm_num
      omega
    have hnot5U : ¬ (5 ∣ U) :=
      not_prime_dvd_squarefree_of_unit_frac (by decide) hUsq hr hAeq
        (by simpa [Int.cast_pow] using hfrac) hnot5_num hnot5_den
    exact ⟨hw_res.1, hnot5U, hw_res.2.trans hleg_num⟩
  · -- Branch 2: `ASecondParam` with CRT `t ≡ tMod (mod w)` and `t ≡ 1 (mod 25)`!
    right
    have hcop5 : Nat.Coprime w 5 := (hwp.coprime_iff_not_dvd).mpr hwnot5
    have hcop25 : Nat.Coprime w 25 := by
      simpa using hcop5.pow_right 2
    let crt := Nat.chineseRemainder hcop25 tMod.val 1
    let kNat : ℕ := crt.val / 25
    have hcrt_eq : crt.val = 25 * kNat + 1 := by
      have hm25 : crt.val % 25 = 1 := by
        have h1 : crt.val % 25 = 1 % 25 := crt.property.2
        omega
      have hdiv := Nat.div_add_mod crt.val 25
      dsimp [kNat]
      omega
    let tInt : ℤ := (crt.val : ℤ)
    let kInt : ℤ := (kNat : ℤ)
    have ht_k : tInt = 25 * kInt + 1 := by
      dsimp [tInt, kInt]
      exact_mod_cast hcrt_eq
    have ht_zmod : (tInt : ZMod w) = tMod := by
      have hnat : crt.val ≡ tMod.val [MOD w] := crt.property.1
      have hcast : (crt.val : ZMod w) = (tMod.val : ZMod w) :=
        (ZMod.natCast_eq_natCast_iff _ _ w).mpr hnat
      simpa [tInt, ZMod.natCast_zmod_val] using hcast
    refine ⟨(tInt : ℚ), ?_⟩
    intro r U hr hUsq hAeq
    -- Reduced (`5`-cancelled!) integer denominator and numerator at `tInt = 25 * kInt + 1`:
    let denRed : ℤ := 3 * (125 * kInt ^ 2 + 25 * kInt + 1)
    let linRed : ℤ := -11625 * kInt ^ 2 - 1275 * kInt - 35
    let numRed : ℤ := denRed ^ 2 + 4 * linRed ^ 2
    have hden5_eq : 3 * (tInt ^ 2 + 3 * tInt + 1) = 5 * denRed := by
      dsimp [denRed]; rw [ht_k]; ring
    have hlin5_eq :
        3 * (tInt ^ 2 + 3 * tInt + 1) + 2 * (-48 * tInt ^ 2 - 39 * tInt - 8) = 5 * linRed := by
      dsimp [linRed]; rw [ht_k]; ring
    have hfrac : ASecondParam (tInt : ℚ) = (numRed : ℚ) / (denRed : ℚ) ^ 2 := by
      unfold ASecondParam aSecondParam
      have hden_ne : (tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1 ≠ 0 :=
        sq_add_three_mul_add_one_ne_zero _
      have hdenRed_ne : (denRed : ℚ) ≠ 0 := by
        intro hz
        have : ((3 * (tInt ^ 2 + 3 * tInt + 1) : ℤ) : ℚ) = 0 := by
          rw [hden5_eq]; push_cast; rw [hz]; ring
        push_cast at this
        exact mul_ne_zero (by norm_num) hden_ne this
      have hEq1 : (3 : ℚ) * ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1) = 5 * (denRed : ℚ) := by
        exact_mod_cast hden5_eq
      have hEq2 :
          (3 : ℚ) * ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1) +
            2 * (-48 * (tInt : ℚ) ^ 2 - 39 * (tInt : ℚ) - 8) = 5 * (linRed : ℚ) := by
        exact_mod_cast hlin5_eq
      have ha_step :
          (1 + 2 * (-16 * (tInt : ℚ) ^ 2 - 13 * (tInt : ℚ) - 8 / 3) /
              ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1)) * (5 * (denRed : ℚ)) =
          5 * (linRed : ℚ) := by
        rw [← hEq1, ← hEq2]
        have hmul_den :
            (2 * (-16 * (tInt : ℚ) ^ 2 - 13 * (tInt : ℚ) - 8 / 3) /
              ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1)) *
              ((3 : ℚ) * ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1)) =
            (3 : ℚ) * (2 * (-16 * (tInt : ℚ) ^ 2 - 13 * (tInt : ℚ) - 8 / 3)) := by
          rw [mul_comm (3 : ℚ) ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1), ← mul_assoc,
            div_mul_cancel₀ _ hden_ne, mul_comm]
        calc (1 + 2 * (-16 * (tInt : ℚ) ^ 2 - 13 * (tInt : ℚ) - 8 / 3) /
              ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1)) *
              ((3 : ℚ) * ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1))
            = (3 : ℚ) * ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1) +
                (2 * (-16 * (tInt : ℚ) ^ 2 - 13 * (tInt : ℚ) - 8 / 3) /
                  ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1)) *
                  ((3 : ℚ) * ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1)) := by
              rw [add_mul, one_mul]
          _ = (3 : ℚ) * ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1) +
                2 * (-48 * (tInt : ℚ) ^ 2 - 39 * (tInt : ℚ) - 8) := by
              rw [hmul_den]; ring
      have ha_sq :
          (1 + 2 * (-16 * (tInt : ℚ) ^ 2 - 13 * (tInt : ℚ) - 8 / 3) /
              ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1)) ^ 2 * (denRed : ℚ) ^ 2 =
          (linRed : ℚ) ^ 2 := by
        apply mul_left_cancel₀ (by norm_num : (25 : ℚ) ≠ 0)
        have hsq25 :
            (25 : ℚ) * ((1 + 2 * (-16 * (tInt : ℚ) ^ 2 - 13 * (tInt : ℚ) - 8 / 3) /
              ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1)) ^ 2 * (denRed : ℚ) ^ 2) =
            ((1 + 2 * (-16 * (tInt : ℚ) ^ 2 - 13 * (tInt : ℚ) - 8 / 3) /
              ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1)) * (5 * (denRed : ℚ))) ^ 2 := by ring
        rw [hsq25, ha_step]
        ring
      rw [eq_div_iff (pow_ne_zero 2 hdenRed_ne)]
      dsimp [numRed]
      push_cast
      linear_combination 4 * ha_sq
    have hthree_zmod : (3 : ZMod w) ≠ 0 := by
      simpa using zmod_natCast_ne_zero_of_lt 3 (by omega) (by omega)
    have hdenRed_zmod :
        (5 : ZMod w) * (denRed : ZMod w) = 3 * (tMod ^ 2 + 3 * tMod + 1) := by
      have hcast := congrArg (fun n : ℤ => (n : ZMod w)) hden5_eq
      push_cast at hcast
      rw [ht_zmod] at hcast
      exact hcast.symm
    have hnw_denRed : ¬ ((w : ℤ) ∣ denRed) := by
      intro hdvd
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mpr hdvd
      rw [hz, mul_zero] at hdenRed_zmod
      exact mul_ne_zero hthree_zmod hdenMod hdenRed_zmod.symm
    have hlinRed_zmod :
        (5 : ZMod w) * (linRed : ZMod w) =
          3 * (tMod ^ 2 + 3 * tMod + 1) * aTarget := by
      have hcast := congrArg (fun n : ℤ => (n : ZMod w)) hlin5_eq
      push_cast at hcast
      rw [ht_zmod] at hcast
      have hcast' :
          3 * (tMod ^ 2 + 3 * tMod + 1) + 2 * (-48 * tMod ^ 2 - 39 * tMod - 8) =
            (5 : ZMod w) * (linRed : ZMod w) := by
        linear_combination hcast
      have hmul_den :
          (3 * (tMod ^ 2 + 3 * tMod + 1)) *
            (2 * (-16 * tMod ^ 2 - 13 * tMod - 8 * (3 : ZMod w)⁻¹) / (tMod ^ 2 + 3 * tMod + 1)) =
          3 * (2 * (-16 * tMod ^ 2 - 13 * tMod - 8 * (3 : ZMod w)⁻¹)) := by
        rw [mul_assoc, mul_div_cancel₀ _ hdenMod]
      have hinv8 : (3 : ZMod w) * (8 * (3 : ZMod w)⁻¹) = 8 := by
        rw [← mul_assoc, mul_comm (3 : ZMod w) 8, mul_assoc, mul_inv_cancel₀ hthree_zmod, mul_one]
      calc (5 : ZMod w) * (linRed : ZMod w)
          = 3 * (tMod ^ 2 + 3 * tMod + 1) + 2 * (-48 * tMod ^ 2 - 39 * tMod - 8) := hcast'.symm
        _ = 3 * (tMod ^ 2 + 3 * tMod + 1) +
              3 * (2 * (-16 * tMod ^ 2 - 13 * tMod - 8 * (3 : ZMod w)⁻¹)) := by
            linear_combination 2 * hinv8
        _ = (3 * (tMod ^ 2 + 3 * tMod + 1)) *
              (1 + 2 * (-16 * tMod ^ 2 - 13 * tMod - 8 * (3 : ZMod w)⁻¹) /
                (tMod ^ 2 + 3 * tMod + 1)) := by
            linear_combination -hmul_den
        _ = 3 * (tMod ^ 2 + 3 * tMod + 1) * aTarget := by rw [haEq]
    have hnumRed_zmod :
        (25 : ZMod w) * (numRed : ZMod w) =
          (3 * (tMod ^ 2 + 3 * tMod + 1)) ^ 2 * (1 + 4 * aTarget ^ 2) := by
      dsimp [numRed]
      push_cast
      have hcalc :
          (25 : ZMod w) * ((denRed : ZMod w) ^ 2 + 4 * (linRed : ZMod w) ^ 2) =
            ((5 : ZMod w) * (denRed : ZMod w)) ^ 2 +
              4 * ((5 : ZMod w) * (linRed : ZMod w)) ^ 2 := by ring
      rw [hcalc, hdenRed_zmod, hlinRed_zmod]
      ring
    have hnumRed_nsq : ¬ IsSquare (numRed : ZMod w) := by
      rintro ⟨rq, hrq⟩
      have h25_sq : IsSquare ((25 : ZMod w) * (numRed : ZMod w)) :=
        ⟨5 * rq, by rw [hrq]; ring⟩
      rw [hnumRed_zmod] at h25_sq
      rcases h25_sq with ⟨s, hs⟩
      apply haTarget
      have hfac_ne : (3 : ZMod w) * (tMod ^ 2 + 3 * tMod + 1) ≠ 0 :=
        mul_ne_zero hthree_zmod hdenMod
      refine ⟨s / (3 * (tMod ^ 2 + 3 * tMod + 1)), ?_⟩
      rw [div_mul_div_comm, ← sq (3 * (tMod ^ 2 + 3 * tMod + 1)), ← hs,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hfac_ne)]
    have hnw_numRed : ¬ ((w : ℤ) ∣ numRed) := by
      intro hdvd
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mpr hdvd
      exact hnumRed_nsq (hz ▸ ⟨0, by ring⟩)
    have hw_res := legendre_squarefree_of_sq_den_frac hwp hUsq hr hAeq hfrac hnw_numRed hnw_denRed
    have hleg_num : legendreSym w numRed = -1 := (legendreSym.eq_neg_one_iff w).mpr hnumRed_nsq
    have hnot5_den : ¬ ((5 : ℤ) ∣ denRed ^ 2) := by
      intro hdvd5
      have hd5 : (5 : ℤ) ∣ denRed :=
        (int_prime_dvd_mul (by decide) (by simpa [sq] using hdvd5)).elim id id
      have hm : denRed % 5 = 0 := Int.emod_eq_zero_of_dvd hd5
      dsimp [denRed] at hm
      omega
    have hnot5_num : ¬ ((5 : ℤ) ∣ numRed) := by
      intro hdvd5
      have hm : numRed % 5 = 0 := Int.emod_eq_zero_of_dvd hdvd5
      dsimp [numRed, denRed, linRed] at hm
      have hd_mod : (3 * (125 * kInt ^ 2 + 25 * kInt + 1)) % 5 = 3 := by omega
      have hl_mod : (-11625 * kInt ^ 2 - 1275 * kInt - 35) % 5 = 0 := by omega
      have hd_sq : (3 * (125 * kInt ^ 2 + 25 * kInt + 1)) ^ 2 % 5 = 4 := by
        rw [sq, Int.mul_emod, hd_mod]; norm_num
      have hl_sq : (-11625 * kInt ^ 2 - 1275 * kInt - 35) ^ 2 % 5 = 0 := by
        rw [sq, Int.mul_emod, hl_mod]; norm_num
      omega
    have hnot5U : ¬ (5 ∣ U) :=
      not_prime_dvd_squarefree_of_unit_frac (by decide) hUsq hr hAeq
        (by simpa [Int.cast_pow] using hfrac) hnot5_num hnot5_den
    exact ⟨hw_res.1, hnot5U, hw_res.2.trans hleg_num⟩

/-- Witness for `5 < w` prime with `¬ IsSquare (5 : ZMod w)` and `¬ IsSquare (-3 : ZMod w)`
(Branch `A = 5`, `DL = DLFourthParam t`): produces `t : ℕ` with `t % 5 = 4` such that
`¬ (w ∣ UD)` and `legendreSym w UD = 1`. -/
theorem exists_witness_fourth {w : ℕ} (hwp : w.Prime) (hwgt : 5 < w)
    (hnotFive : ¬ IsSquare (5 : ZMod w)) (hnotThree : ¬ IsSquare (-3 : ZMod w)) :
    @legendreSym w ⟨hwp⟩ 5 = -1 ∧ ¬ (w ∣ 5) ∧
    ∃ tNat : ℕ, tNat % 5 = 4 ∧
      (∀ (r : ℚ) (UD : ℕ), r ≠ 0 → Squarefree UD →
        DLFourthParam (tNat : ℚ) = r ^ 2 * (UD : ℚ) →
        ¬ (w ∣ UD) ∧ @legendreSym w ⟨hwp⟩ (UD : ℤ) = 1) := by
  have : Fact w.Prime := ⟨hwp⟩
  have hwnot5 : ¬ (w ∣ 5) := by
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hleg5 : legendreSym w 5 = -1 :=
    (legendreSym.eq_neg_one_iff w).mpr (by simpa using hnotFive)
  obtain ⟨tMod, hdenMod, hnumMod, hsqMod⟩ :=
    exists_zmod_witness_DLFourthParam hwgt hnotFive hnotThree
  have hcop : Nat.Coprime w 5 := (hwp.coprime_iff_not_dvd).mpr hwnot5
  let crt := Nat.chineseRemainder hcop tMod.val 4
  let tInt : ℤ := (crt.val : ℤ)
  have ht_zmod : (tInt : ZMod w) = tMod := by
    have hnat : crt.val ≡ tMod.val [MOD w] := crt.property.1
    have hcast : (crt.val : ZMod w) = (tMod.val : ZMod w) :=
      (ZMod.natCast_eq_natCast_iff _ _ w).mpr hnat
    simpa [tInt, ZMod.natCast_zmod_val] using hcast
  have ht_mod5 : crt.val % 5 = 4 := by
    have hm : crt.val % 5 = 4 % 5 := crt.property.2
    omega
  refine ⟨hleg5, hwnot5, crt.val, ht_mod5, ?_⟩
  intro r UD hr hUDsq hDLeq
  let denD : ℤ := 5 * (tInt ^ 2 + tInt + 1)
  let numD : ℤ := (33 * tInt ^ 2 + 25 * tInt + 25) * denD
  have hfrac : DLFourthParam (crt.val : ℚ) = (numD : ℚ) / (denD : ℚ) ^ 2 := by
    unfold DLFourthParam
    have hden_ne : (crt.val : ℚ) ^ 2 + (crt.val : ℚ) + 1 ≠ 0 := sq_add_self_add_one_ne_zero _
    have hdenD_ne_q : (denD : ℚ) ≠ 0 := by
      dsimp [denD, tInt]
      push_cast
      exact mul_ne_zero (by norm_num) hden_ne
    rw [eq_div_iff (pow_ne_zero 2 hdenD_ne_q)]
    dsimp [numD, denD, tInt]
    push_cast
    field_simp
    ring
  have hfive_zmod : (5 : ZMod w) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt 5 (by omega) hwgt
  have hdenD_zmod : (denD : ZMod w) = 5 * (tMod ^ 2 + tMod + 1) := by
    dsimp [denD]; push_cast; rw [ht_zmod]
  have hdenD_ne : (denD : ZMod w) ≠ 0 := by
    rw [hdenD_zmod]
    exact mul_ne_zero hfive_zmod hdenMod
  have hnw_denD : ¬ ((w : ℤ) ∣ denD) := by
    intro hdvd
    exact hdenD_ne ((ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mpr hdvd)
  have hnumD_zmod :
      (numD : ZMod w) =
        (5 * (tMod ^ 2 + tMod + 1)) ^ 2 *
          ((33 * tMod ^ 2 + 25 * tMod + 25) / (5 * (tMod ^ 2 + tMod + 1))) := by
    dsimp [numD, denD]
    push_cast
    rw [ht_zmod]
    have hd5 : (5 : ZMod w) * (tMod ^ 2 + tMod + 1) ≠ 0 := mul_ne_zero hfive_zmod hdenMod
    field_simp [hd5]
  have hnumD_ne : (numD : ZMod w) ≠ 0 := by
    dsimp [numD, denD]
    push_cast
    rw [ht_zmod]
    exact mul_ne_zero hnumMod (mul_ne_zero hfive_zmod hdenMod)
  have hnw_numD : ¬ ((w : ℤ) ∣ numD) := by
    intro hdvd
    exact hnumD_ne ((ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mpr hdvd)
  have hnumD_sq : IsSquare (numD : ZMod w) := by
    rw [hnumD_zmod]
    rcases hsqMod with ⟨rq, hrq⟩
    exact ⟨(5 * (tMod ^ 2 + tMod + 1)) * rq, by rw [hrq]; ring⟩
  have hw_res := legendre_squarefree_of_sq_den_frac hwp hUDsq hr hDLeq hfrac hnw_numD hnw_denD
  have hleg_num : legendreSym w numD = 1 :=
    (legendreSym.eq_one_iff w hnumD_ne).mpr hnumD_sq
  exact ⟨hw_res.1, hw_res.2.trans hleg_num⟩

end TruthMines.UniversalDiophantineRationals
