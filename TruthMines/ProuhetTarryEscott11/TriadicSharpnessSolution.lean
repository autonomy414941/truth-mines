import TruthMines.ProuhetTarryEscott11.TriadicLowerBound
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.FinCases

/-!
# Genuine `3`-Adic Symmetric Size-11 Ideal PTE Solution and Exact `v₃ = 6` Sharpness

Resolves the `p = 3` open case of Filaseta–Markovich (2017, p. 4) and Giraudin
(`https://hexagonmath.org/pdf/2611.00057v1#page=15`, Remark 10.3, November 2026) over `ℤ_[3]`
(`PadicInt 3`) with exact `3`-adic minimum valuation `6`:

* Constructs `triadicSharpnessRoots : Fin 11 → ℤ_[3]` via Mathlib's `hensels_lemma` applied to the
  explicit odd-symmetric degree-11 polynomial
  `P₃(X) = X^11 + 38594 X^9 - 5088 X^7 + 57056 X^5 + 2920 X^3 + 35793 X - 64881`
  (`2 c₀ = -178 * 3^6`).
* Proves full degree-11 splitting `monicTuplePoly triadicSharpnessRoots = P₃` over `ℤ_[3]`,
  pairwise distinctness (`i ≠ j → r_i ≠ r_j`), disjointness from opposites (`∀ i j, r_i ≠ -r_j`),
  `IsIdealPtePolyPair triadicSharpnessRoots (-triadicSharpnessRoots) (-178 * 3^6)`, vanishing odd
  moments `1, 3, 5, 7, 9`, matching power sums `1..10`, and exact `3`-adic constant valuation `6`.
* Combines this witness with `padic3_pow_6_dvd_of_isIdealPtePolyPair11` to prove the exact
  characterization `triadic_size11_ideal_pte_power_dvd_iff`:
  `(∀ x y : Fin 11 → ℤ_[3], ∀ c, IsIdealPtePolyPair x y c → (3 : ℤ_[3])^e ∣ c) ↔ e ≤ 6`.
-/

set_option autoImplicit false

namespace TruthMines.ProuhetTarryEscott11

open scoped BigOperators
open Polynomial Finset

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ## Odd-Symmetric Degree-11 Integer Polynomials -/

/-- A monic degree-11 polynomial `X^11 + c₉ X^9 + c₇ X^7 + c₅ X^5 + c₃ X^3 + c₁ X + c₀ ∈ ℤ[X]`
whose odd part has zero even-power coefficients above `X^0`. -/
structure OddSymmetricPoly11 where
  c9 : ℤ
  c7 : ℤ
  c5 : ℤ
  c3 : ℤ
  c1 : ℤ
  c0 : ℤ
  deriving DecidableEq, Repr

namespace OddSymmetricPoly11

/-- Canonical representation of `P` in `ℤ[X]`. -/
noncomputable def toPoly (P : OddSymmetricPoly11) : ℤ[X] :=
  X ^ 11 + C P.c9 * X ^ 9 + C P.c7 * X ^ 7 + C P.c5 * X ^ 5 +
    C P.c3 * X ^ 3 + C P.c1 * X + C P.c0

/-- Integer evaluation of `P` at `x : ℤ`. -/
def evalInt (P : OddSymmetricPoly11) (x : ℤ) : ℤ :=
  x ^ 11 + P.c9 * x ^ 9 + P.c7 * x ^ 7 + P.c5 * x ^ 5 + P.c3 * x ^ 3 + P.c1 * x + P.c0

/-- Integer derivative evaluation `P'(x)` at `x : ℤ`. -/
def derivInt (P : OddSymmetricPoly11) (x : ℤ) : ℤ :=
  11 * x ^ 10 + 9 * P.c9 * x ^ 8 + 7 * P.c7 * x ^ 6 + 5 * P.c5 * x ^ 4 + 3 * P.c3 * x ^ 2 + P.c1

lemma aeval_toPoly_intCast {R : Type*} [CommRing R] [Algebra ℤ R]
    (P : OddSymmetricPoly11) (x : ℤ) :
    P.toPoly.aeval (x : R) = (P.evalInt x : R) := by
  simp only [toPoly, evalInt, map_add, map_mul, map_pow, aeval_X, eq_intCast,
    map_intCast, Int.cast_add, Int.cast_mul, Int.cast_pow]

lemma aeval_derivative_toPoly_intCast {R : Type*} [CommRing R] [Algebra ℤ R]
    (P : OddSymmetricPoly11) (x : ℤ) :
    P.toPoly.derivative.aeval (x : R) = (P.derivInt x : R) := by
  have hder : P.toPoly.derivative =
      11 * X ^ 10 + C (9 * P.c9) * X ^ 8 + C (7 * P.c7) * X ^ 6 +
        C (5 * P.c5) * X ^ 4 + C (3 * P.c3) * X ^ 2 + C P.c1 := by
    unfold toPoly
    simp only [derivative_add, derivative_mul, derivative_X_pow, derivative_X,
      eq_intCast, derivative_intCast, zero_mul, mul_one, zero_add, add_zero,
      Int.cast_mul, Int.cast_ofNat]
    ring
  rw [hder]
  simp only [derivInt, map_add, map_mul, map_pow, map_ofNat, aeval_X, eq_intCast,
    map_intCast, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]

private lemma lower_natDegree_lt_11 (P : OddSymmetricPoly11) :
    (C P.c9 * X ^ 9 + C P.c7 * X ^ 7 + C P.c5 * X ^ 5 +
      C P.c3 * X ^ 3 + C P.c1 * X + C P.c0 : ℤ[X]).natDegree < 11 := by
  have hle : ∀ (A B : ℤ[X]) (m : ℕ), A.natDegree ≤ m → B.natDegree ≤ m → (A + B).natDegree ≤ m :=
    fun A B m hA hB => le_trans (Polynomial.natDegree_add_le A B) (max_le hA hB)
  have hterm : ∀ (c : ℤ) (k : ℕ), k ≤ 9 → (C c * X ^ k : ℤ[X]).natDegree ≤ 9 :=
    fun c k hk => le_trans (Polynomial.natDegree_C_mul_X_pow_le c k) hk
  have h1 : (C P.c1 * X : ℤ[X]).natDegree ≤ 9 := by
    simpa using hterm P.c1 1 (by decide)
  have h0 : (C P.c0 : ℤ[X]).natDegree ≤ 9 := by simp
  have hsum : (C P.c9 * X ^ 9 + C P.c7 * X ^ 7 + C P.c5 * X ^ 5 +
      C P.c3 * X ^ 3 + C P.c1 * X + C P.c0 : ℤ[X]).natDegree ≤ 9 :=
    hle _ _ 9 (hle _ _ 9 (hle _ _ 9 (hle _ _ 9 (hle _ _ 9
      (hterm P.c9 9 le_rfl) (hterm P.c7 7 (by decide)))
      (hterm P.c5 5 (by decide))) (hterm P.c3 3 (by decide))) h1) h0
  omega

theorem toPoly_monic (P : OddSymmetricPoly11) : P.toPoly.Monic := by
  have heq : P.toPoly = X ^ 11 + (C P.c9 * X ^ 9 + C P.c7 * X ^ 7 + C P.c5 * X ^ 5 +
      C P.c3 * X ^ 3 + C P.c1 * X + C P.c0) := by
    unfold toPoly
    ring
  rw [heq]
  exact Polynomial.monic_X_pow_add
    (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (lower_natDegree_lt_11 P)))

theorem toPoly_natDegree (P : OddSymmetricPoly11) : P.toPoly.natDegree = 11 := by
  have heq : P.toPoly = X ^ 11 + (C P.c9 * X ^ 9 + C P.c7 * X ^ 7 + C P.c5 * X ^ 5 +
      C P.c3 * X ^ 3 + C P.c1 * X + C P.c0) := by
    unfold toPoly
    ring
  rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simpa using lower_natDegree_lt_11 P

theorem map_toPoly_comp_neg_X {R : Type*} [CommRing R] (P : OddSymmetricPoly11) :
    (P.toPoly.map (Int.castRingHom R)).comp (-X) =
      -(P.toPoly.map (Int.castRingHom R)) + C ((2 * P.c0 : ℤ) : R) := by
  unfold toPoly
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_intCast, eq_intCast, Polynomial.add_comp,
    Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.intCast_comp,
    Int.cast_mul, Int.cast_ofNat, Polynomial.C_mul, Polynomial.C_ofNat, map_intCast]
  ring

end OddSymmetricPoly11

/-! ## Explicit Triadic Sharpness Polynomial `P₃` and Hensel Seeds -/

/-- Explicit odd-symmetric degree-11 polynomial `P₃` with `2 c₀ = -178 * 3^6`. -/
def triadicSharpnessPoly11 : OddSymmetricPoly11 :=
  ⟨38594, -5088, 57056, 2920, 35793, -64881⟩

/-- The 11 integer Hensel seeds for `triadicSharpnessPoly11`. -/
def triadicSharpnessSeeds : Fin 11 → ℤ
  | ⟨0, _⟩ => 7
  | ⟨1, _⟩ => 56494
  | ⟨2, _⟩ => 61
  | ⟨3, _⟩ => -61727
  | ⟨4, _⟩ => 66782
  | ⟨5, _⟩ => 32
  | ⟨6, _⟩ => 68096
  | ⟨7, _⟩ => 17
  | ⟨8, _⟩ => 47265
  | ⟨9, _⟩ => 39
  | ⟨10, _⟩ => 81

/-- Exact `3`-adic derivative valuations `d_i = v₃(P₃'(x_i))` at the 11 seeds. -/
def triadicSharpnessDerivExp : Fin 11 → ℕ
  | ⟨0, _⟩ => 5
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 3
  | ⟨6, _⟩ => 4
  | ⟨7, _⟩ => 3
  | ⟨8, _⟩ => 2
  | ⟨9, _⟩ => 2
  | ⟨10, _⟩ => 2

theorem triadicSharpness_constant_eq :
    2 * triadicSharpnessPoly11.c0 = -178 * 3 ^ 6 := by decide

private lemma pow3_dvd_intCast_iff (n : ℕ) (a : ℤ) :
    (3 : ℤ_[3]) ^ n ∣ (a : ℤ_[3]) ↔ (3 ^ n : ℤ) ∣ a := by
  simpa using (PadicInt.pow_p_dvd_int_iff (p := 3) n a)

theorem triadicSharpness_constant_padic_valuation :
    (3 : ℤ_[3]) ^ 6 ∣ ((-178 * 3 ^ 6 : ℤ) : ℤ_[3]) ∧
      ¬ (3 : ℤ_[3]) ^ 7 ∣ ((-178 * 3 ^ 6 : ℤ) : ℤ_[3]) := by
  rw [pow3_dvd_intCast_iff, pow3_dvd_intCast_iff]
  refine ⟨⟨-178, by decide⟩, ?_⟩
  intro ⟨q, hq⟩
  have : (-178 : ℤ) = 3 * q := by linarith
  omega

/-! ## `3`-Adic Norm Bounds, Hensel Root Construction, and Degree-11 Splitting -/

private lemma padic3_norm_le_iff_dvd (x : ℤ_[3]) (n : ℕ) :
    ‖x‖ ≤ (3 : ℝ) ^ (-n : ℤ) ↔ (3 : ℤ_[3]) ^ n ∣ x := by
  have h := PadicInt.norm_le_pow_iff_mem_span_pow (p := 3) x n
  rw [Ideal.mem_span_singleton] at h
  simpa using h

private lemma padic3_norm_int_le {z : ℤ} {n : ℕ} (h : (3 ^ n : ℤ) ∣ z) :
    ‖(z : ℤ_[3])‖ ≤ (3 : ℝ) ^ (-n : ℤ) := by
  rwa [padic3_norm_le_iff_dvd, pow3_dvd_intCast_iff]

private lemma padic3_norm_int_eq {z : ℤ} {d : ℕ} (hd : (3 ^ d : ℤ) ∣ z)
    (hnd : ¬ (3 ^ (d + 1) : ℤ) ∣ z) :
    ‖(z : ℤ_[3])‖ = (3 : ℝ) ^ (-d : ℤ) := by
  apply le_antisymm (padic3_norm_int_le hd)
  by_contra hnot
  have hlt : ‖(z : ℤ_[3])‖ < ((3 : ℕ) : ℝ) ^ ((-(d + 1 : ℕ) : ℤ) + 1) := by
    have hexp : (-d : ℤ) = (-(d + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    have hlt' : ‖(z : ℤ_[3])‖ < (3 : ℝ) ^ (-d : ℤ) := lt_of_not_ge hnot
    rw [hexp] at hlt'
    exact_mod_cast hlt'
  have hle := (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one (p := 3) (z : ℤ_[3])
    (-(d + 1 : ℕ) : ℤ)).mpr hlt
  have hle' : ‖(z : ℤ_[3])‖ ≤ (3 : ℝ) ^ (-(d + 1 : ℕ) : ℤ) := by exact_mod_cast hle
  have hdvd : (3 ^ (d + 1) : ℤ) ∣ z := by
    rwa [padic3_norm_le_iff_dvd, pow3_dvd_intCast_iff] at hle'
  exact hnd hdvd

private lemma seed_eval_norm_le (i : Fin 11) :
    ‖triadicSharpnessPoly11.toPoly.aeval (triadicSharpnessSeeds i : ℤ_[3])‖ ≤
      (3 : ℝ) ^ (-11 : ℤ) := by
  rw [OddSymmetricPoly11.aeval_toPoly_intCast]
  apply padic3_norm_int_le
  fin_cases i <;> exact Int.dvd_of_emod_eq_zero (by decide)

private lemma seed_deriv_norm_eq (i : Fin 11) :
    ‖triadicSharpnessPoly11.toPoly.derivative.aeval (triadicSharpnessSeeds i : ℤ_[3])‖ =
      (3 : ℝ) ^ (-(triadicSharpnessDerivExp i : ℤ)) := by
  rw [OddSymmetricPoly11.aeval_derivative_toPoly_intCast]
  apply padic3_norm_int_eq
  · fin_cases i <;> exact Int.dvd_of_emod_eq_zero (by decide)
  · fin_cases i <;> exact fun hd => by
      have hmod := Int.emod_eq_zero_of_dvd hd
      revert hmod
      decide

private lemma seed_hensel_hyp (i : Fin 11) :
    ‖triadicSharpnessPoly11.toPoly.aeval (triadicSharpnessSeeds i : ℤ_[3])‖ <
      ‖triadicSharpnessPoly11.toPoly.derivative.aeval (triadicSharpnessSeeds i : ℤ_[3])‖ ^ 2 := by
  refine lt_of_le_of_lt (seed_eval_norm_le i) ?_
  rw [seed_deriv_norm_eq i]
  fin_cases i <;> norm_num [triadicSharpnessDerivExp]

/-- The 11 genuine `3`-adic roots `r_0, ..., r_{10} ∈ ℤ_[3]` of `triadicSharpnessPoly11`,
constructed via Mathlib's `hensels_lemma`. -/
noncomputable def triadicSharpnessRoots (i : Fin 11) : ℤ_[3] :=
  Classical.choose (hensels_lemma (seed_hensel_hyp i))

theorem triadicSharpnessRoots_aeval_zero (i : Fin 11) :
    triadicSharpnessPoly11.toPoly.aeval (triadicSharpnessRoots i) = 0 :=
  (Classical.choose_spec (hensels_lemma (seed_hensel_hyp i))).1

private lemma triadicSharpnessRoots_dist_lt_deriv (i : Fin 11) :
    ‖triadicSharpnessRoots i - (triadicSharpnessSeeds i : ℤ_[3])‖ <
      ‖triadicSharpnessPoly11.toPoly.derivative.aeval (triadicSharpnessSeeds i : ℤ_[3])‖ :=
  (Classical.choose_spec (hensels_lemma (seed_hensel_hyp i))).2.1

/-- Each `3`-adic root `triadicSharpnessRoots i` is congruent modulo `3^6` in `ℤ_[3]` to its
integer seed `triadicSharpnessSeeds i`. -/
theorem triadicSharpnessRoots_congr_mod_3_pow_6 (i : Fin 11) :
    (3 : ℤ_[3]) ^ 6 ∣ triadicSharpnessRoots i - (triadicSharpnessSeeds i : ℤ_[3]) := by
  let a : ℤ_[3] := (triadicSharpnessSeeds i : ℤ_[3])
  let h : ℤ_[3] := triadicSharpnessRoots i - a
  let F : ℤ[X] := triadicSharpnessPoly11.toPoly
  obtain ⟨q, hq⟩ := (F.map (algebraMap ℤ ℤ_[3])).binomExpansion a h
  simp only [Polynomial.eval_map_algebraMap, Polynomial.derivative_map] at hq
  have ha_add_h : F.aeval (a + h) = 0 := by
    have : a + h = triadicSharpnessRoots i := by dsimp only [a, h]; ring
    rw [this]
    exact triadicSharpnessRoots_aeval_zero i
  have hprod : (F.derivative.aeval a + q * h) * h = -F.aeval a := by
    have h1 : F.aeval a + (F.derivative.aeval a + q * h) * h = 0 := by
      calc
        F.aeval a + (F.derivative.aeval a + q * h) * h
            = F.aeval a + F.derivative.aeval a * h + q * h ^ 2 := by ring
        _ = F.aeval (a + h) := hq.symm
        _ = 0 := ha_add_h
    calc
      (F.derivative.aeval a + q * h) * h =
          (F.aeval a + (F.derivative.aeval a + q * h) * h) - F.aeval a := by ring
      _ = 0 - F.aeval a := by rw [h1]
      _ = -F.aeval a := zero_sub _
  have hqh_lt : ‖q * h‖ < ‖F.derivative.aeval a‖ := by
    calc
      ‖q * h‖ = ‖q‖ * ‖h‖ := norm_mul q h
      _ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right (PadicInt.norm_le_one q) (norm_nonneg h)
      _ = ‖h‖ := one_mul _
      _ < ‖F.derivative.aeval a‖ := triadicSharpnessRoots_dist_lt_deriv i
  have hmax : ‖F.derivative.aeval a + q * h‖ = ‖F.derivative.aeval a‖ := by
    rw [PadicInt.norm_add_eq_max_of_ne (ne_of_gt hqh_lt)]
    exact max_eq_left (le_of_lt hqh_lt)
  have hnorm_eq : ‖F.derivative.aeval a‖ * ‖h‖ = ‖F.aeval a‖ := by
    calc
      ‖F.derivative.aeval a‖ * ‖h‖ = ‖F.derivative.aeval a + q * h‖ * ‖h‖ := by rw [hmax]
      _ = ‖(F.derivative.aeval a + q * h) * h‖ := (norm_mul _ _).symm
      _ = ‖-F.aeval a‖ := by rw [hprod]
      _ = ‖F.aeval a‖ := norm_neg _
  have hle_eval : ‖F.aeval a‖ ≤ (3 : ℝ) ^ (-11 : ℤ) := seed_eval_norm_le i
  have hder_val : ‖F.derivative.aeval a‖ = (3 : ℝ) ^ (-(triadicSharpnessDerivExp i : ℤ)) :=
    seed_deriv_norm_eq i
  have hh_le : ‖h‖ ≤ (3 : ℝ) ^ (-6 : ℤ) := by
    rw [← hnorm_eq, hder_val] at hle_eval
    fin_cases i <;> (norm_num [triadicSharpnessDerivExp] at hle_eval ⊢; linarith)
  exact (padic3_norm_le_iff_dvd h 6).mp hh_le

/-- The 11 `3`-adic roots `triadicSharpnessRoots` are pairwise distinct in `ℤ_[3]`. -/
theorem triadicSharpnessRoots_pairwise_distinct {i j : Fin 11} (hij : i ≠ j) :
    triadicSharpnessRoots i ≠ triadicSharpnessRoots j := by
  intro heq
  have hi := triadicSharpnessRoots_congr_mod_3_pow_6 i
  have hj := triadicSharpnessRoots_congr_mod_3_pow_6 j
  have hsub := dvd_sub hj hi
  have hring : (triadicSharpnessRoots j - (triadicSharpnessSeeds j : ℤ_[3])) -
      (triadicSharpnessRoots i - (triadicSharpnessSeeds i : ℤ_[3])) =
      ((triadicSharpnessSeeds i - triadicSharpnessSeeds j : ℤ) : ℤ_[3]) := by
    rw [heq]; push_cast; ring
  rw [hring, pow3_dvd_intCast_iff] at hsub
  have hmod : (triadicSharpnessSeeds i - triadicSharpnessSeeds j) % (3 ^ 6) = 0 :=
    Int.emod_eq_zero_of_dvd hsub
  have hne : ∀ a b : Fin 11, a ≠ b →
      (triadicSharpnessSeeds a - triadicSharpnessSeeds b) % (3 ^ 6) ≠ 0 := by decide
  exact hne i j hij hmod

/-- No root in `triadicSharpnessRoots` is the negative of any root in `triadicSharpnessRoots`
(so `{r_0, ..., r_{10}}` and `{-r_0, ..., -r_{10}}` are disjoint 11-element subsets of `ℤ_[3]`). -/
theorem triadicSharpnessRoots_ne_neg (i j : Fin 11) :
    triadicSharpnessRoots i ≠ -triadicSharpnessRoots j := by
  intro heq
  have hi := triadicSharpnessRoots_congr_mod_3_pow_6 i
  have hj := triadicSharpnessRoots_congr_mod_3_pow_6 j
  have hadd := dvd_add hi hj
  have hring : (triadicSharpnessRoots i - (triadicSharpnessSeeds i : ℤ_[3])) +
      (triadicSharpnessRoots j - (triadicSharpnessSeeds j : ℤ_[3])) =
      -((triadicSharpnessSeeds i + triadicSharpnessSeeds j : ℤ) : ℤ_[3]) := by
    rw [heq]; push_cast; ring
  rw [hring, dvd_neg, pow3_dvd_intCast_iff] at hadd
  have hmod : (triadicSharpnessSeeds i + triadicSharpnessSeeds j) % (3 ^ 6) = 0 :=
    Int.emod_eq_zero_of_dvd hadd
  have hne : ∀ a b : Fin 11,
      (triadicSharpnessSeeds a + triadicSharpnessSeeds b) % (3 ^ 6) ≠ 0 := by decide
  exact hne i j hmod

private lemma prod_X_sub_C_dvd_of_injective_roots {R : Type*} [CommRing R] [IsDomain R]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι → R) (P : R[X])
    (hinj : Function.Injective r) (hroots : ∀ i ∈ s, P.IsRoot (r i)) :
    (∏ i ∈ s, (X - C (r i))) ∣ P := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨Q, hQ⟩ := ih (fun i hi => hroots i (Finset.mem_insert_of_mem hi))
    have ha_root : P.eval (r a) = 0 := hroots a (Finset.mem_insert_self a s)
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod] at ha_root
    have hprod_ne : (∏ i ∈ s, (X - C (r i)).eval (r a)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      simp only [eval_sub, eval_X, eval_C]
      intro hsub
      exact ha (hinj (sub_eq_zero.mp hsub) ▸ hi)
    have hQ_root : Q.IsRoot (r a) := (mul_eq_zero.mp ha_root).resolve_left hprod_ne
    obtain ⟨Q', hQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hQ_root
    refine ⟨Q', ?_⟩
    rw [hQ, hQ']
    ring

/-- **Full Degree-11 Factorization over `ℤ_[3]`**:
`∏ i : Fin 11, (X - C (triadicSharpnessRoots i))` equals `triadicSharpnessPoly11.toPoly` in
`(ℤ_[3])[X]`. -/
theorem monicTuplePoly_triadicSharpnessRoots :
    monicTuplePoly triadicSharpnessRoots =
      triadicSharpnessPoly11.toPoly.map (Int.castRingHom ℤ_[3]) := by
  let P3 : (ℤ_[3])[X] := triadicSharpnessPoly11.toPoly.map (algebraMap ℤ ℤ_[3])
  have hmap_eq : triadicSharpnessPoly11.toPoly.map (Int.castRingHom ℤ_[3]) = P3 := rfl
  rw [hmap_eq]
  have hinj : Function.Injective triadicSharpnessRoots :=
    fun i j h => by_contra fun hij => triadicSharpnessRoots_pairwise_distinct hij h
  have hroots : ∀ i ∈ (Finset.univ : Finset (Fin 11)), P3.IsRoot (triadicSharpnessRoots i) := by
    intro i _
    rw [Polynomial.IsRoot]
    dsimp only [P3]
    rw [Polynomial.eval_map_algebraMap]
    exact triadicSharpnessRoots_aeval_zero i
  obtain ⟨Q, hQ⟩ := prod_X_sub_C_dvd_of_injective_roots Finset.univ triadicSharpnessRoots P3
    hinj hroots
  change P3 = monicTuplePoly triadicSharpnessRoots * Q at hQ
  have hM_prod : (monicTuplePoly triadicSharpnessRoots).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hdeg_prod : (monicTuplePoly triadicSharpnessRoots).natDegree = 11 := by
    unfold monicTuplePoly
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp
  have hM_P3 : P3.Monic := triadicSharpnessPoly11.toPoly_monic.map (algebraMap ℤ ℤ_[3])
  have hdeg_P3 : P3.natDegree = 11 := by
    rw [triadicSharpnessPoly11.toPoly_monic.natDegree_map (algebraMap ℤ ℤ_[3]),
      triadicSharpnessPoly11.toPoly_natDegree]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQ
    exact hM_P3.ne_zero hQ
  have hQ_deg : Q.natDegree = 0 := by
    have hmul_deg := Polynomial.natDegree_mul hM_prod.ne_zero hQ_ne
    rw [← hQ, hdeg_P3, hdeg_prod] at hmul_deg
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg] at hQ
  have hc11 := congrArg (fun P : (ℤ_[3])[X] => P.coeff 11) hQ
  have hP3_c11 : P3.coeff 11 = 1 := by
    rw [← hdeg_P3, ← Polynomial.leadingCoeff, hM_P3.leadingCoeff]
  have hprod_c11 : (monicTuplePoly triadicSharpnessRoots).coeff 11 = 1 := by
    calc
      (monicTuplePoly triadicSharpnessRoots).coeff 11 =
          (monicTuplePoly triadicSharpnessRoots).coeff
            (monicTuplePoly triadicSharpnessRoots).natDegree := by rw [hdeg_prod]
      _ = 1 := hM_prod.leadingCoeff
  rw [hP3_c11, Polynomial.coeff_mul_C, hprod_c11, one_mul] at hc11
  rw [hQ, ← hc11, map_one, mul_one]

/-- **Genuine Symmetric Size-11 Ideal PTE Solution over `ℤ_[3]` with `c = -178 * 3^6`**:
`triadicSharpnessRoots` and `-triadicSharpnessRoots` satisfy `IsIdealPtePolyPair` over `ℤ_[3]` with
constant `-178 * 3^6` of exact `3`-adic valuation `6`. -/
theorem triadicSharpnessRoots_isIdealPtePolyPair :
    IsIdealPtePolyPair triadicSharpnessRoots (fun i => -triadicSharpnessRoots i)
      ((-178 * 3 ^ 6 : ℤ) : ℤ_[3]) := by
  refine ⟨?_, ?_⟩
  · intro h0
    simp at h0
  · let P3 : (ℤ_[3])[X] := triadicSharpnessPoly11.toPoly.map (Int.castRingHom ℤ_[3])
    have hpos : monicTuplePoly triadicSharpnessRoots = P3 := monicTuplePoly_triadicSharpnessRoots
    have hcomp_prod : (monicTuplePoly triadicSharpnessRoots).comp (-X) =
        -monicTuplePoly (fun i => -triadicSharpnessRoots i) := by
      unfold monicTuplePoly
      rw [Polynomial.prod_comp]
      have hfac : (∏ i : Fin 11, (X - C (triadicSharpnessRoots i)).comp (-X)) =
          ∏ i : Fin 11, ((-1 : (ℤ_[3])[X]) * (X - C (-triadicSharpnessRoots i))) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [sub_comp, X_comp, C_comp, map_neg]
        ring
      rw [hfac, Finset.prod_mul_distrib]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    have hcomp_P3 : P3.comp (-X) = -P3 + C ((-178 * 3 ^ 6 : ℤ) : ℤ_[3]) := by
      dsimp only [P3]
      rw [OddSymmetricPoly11.map_toPoly_comp_neg_X, triadicSharpness_constant_eq]
    have heq_comp : -monicTuplePoly (fun i => -triadicSharpnessRoots i) =
        -monicTuplePoly triadicSharpnessRoots + C ((-178 * 3 ^ 6 : ℤ) : ℤ_[3]) := by
      rw [← hcomp_prod, hpos, hcomp_P3]
    calc
      monicTuplePoly triadicSharpnessRoots - monicTuplePoly (fun i => -triadicSharpnessRoots i)
          = monicTuplePoly triadicSharpnessRoots +
              (-monicTuplePoly (fun i => -triadicSharpnessRoots i)) := sub_eq_add_neg _ _
      _ = monicTuplePoly triadicSharpnessRoots +
            (-monicTuplePoly triadicSharpnessRoots + C ((-178 * 3 ^ 6 : ℤ) : ℤ_[3])) := by
            rw [heq_comp]
      _ = C ((-178 * 3 ^ 6 : ℤ) : ℤ_[3]) := by ring

theorem triadicSharpnessRoots_hasVanishingOddMomentsUpTo4 :
    HasVanishingOddMomentsUpTo 4 triadicSharpnessRoots :=
  isIdealPtePolyPair11_hasVanishingOddMomentsUpTo4 triadicSharpnessRoots_isIdealPtePolyPair

theorem triadicSharpnessRoots_hasEqualPowerSumsUpTo10 :
    HasEqualPowerSumsUpTo 10 triadicSharpnessRoots (fun i => -triadicSharpnessRoots i) :=
  isIdealPtePolyPair_hasEqualPowerSumsUpTo triadicSharpnessRoots_isIdealPtePolyPair

/-- **Exact Universal Triadic Exponent Characterization at Size 11 over `ℤ_[3]`**:
A power `(3 : ℤ_[3])^e` divides the constant `c` of every size-11 ideal PTE pair `(x, y)` over
`ℤ_[3]` if and only if `e ≤ 6`. -/
theorem triadic_size11_ideal_pte_power_dvd_iff (e : ℕ) :
    (∀ (x y : Fin 11 → ℤ_[3]) (c : ℤ_[3]),
      IsIdealPtePolyPair x y c → (3 : ℤ_[3]) ^ e ∣ c) ↔ e ≤ 6 := by
  constructor
  · intro hall
    by_contra hgt
    have he7 : 7 ≤ e := by omega
    have hdvd := hall _ _ _ triadicSharpnessRoots_isIdealPtePolyPair
    exact triadicSharpness_constant_padic_valuation.2
      (dvd_trans (pow_dvd_pow (3 : ℤ_[3]) he7) hdvd)
  · intro he x y c hxy
    exact dvd_trans (pow_dvd_pow (3 : ℤ_[3]) he) (padic3_pow_6_dvd_of_isIdealPtePolyPair11 hxy)

end TruthMines.ProuhetTarryEscott11
