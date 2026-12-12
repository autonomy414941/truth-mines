import TruthMines.Frontier
import TruthMines.LehmerMahlerCongruenceBounds.MahlerMeasureAndResultantDivisibility
import TruthMines.LehmerMahlerCongruenceBounds.WeightedCyclotomicCofactors
import TruthMines.LehmerMahlerCongruenceBounds.SingleClassTwoAndEvenModuli
import TruthMines.LehmerMahlerCongruenceBounds.TorusPhaseFactorizationAndPairedSuprema
import TruthMines.LehmerMahlerCongruenceBounds.MissingModulusSixAndOddPairedBounds
import TruthMines.LehmerMahlerCongruenceBounds.AlternatingResidueClassesAndBarriers

/-!
# Named Questions and Frontier for Lehmer's Mahler Measure Problem under Coefficient Congruences

This module registers the settled pure-kernel theorems and open frontier conjectures for Mahler
measures of monic reciprocal non-cyclotomic integer polynomials under single-class and two-class
alternating interior-coefficient congruences, advancing Piyush Kumar Jha and R. Thangadurai,
*On Lehmer's Problem* (`arXiv:2610.33631v1`, October 24, 2026) and Peter Borwein,
Edward Dobrowolski, and Michael J. Mossinghoff, *Lehmer's problem for polynomials with odd
coefficients* (*Annals of Mathematics* **166** (2007), 347–366).

## Settled questions
* `JhaThangaduraiFlagshipFiveFourTwoSharpeningTheorem` (**proved**): improves Jha and
  Thangadurai's explicit two-class Mahler measure bound `c_{5, 4, 2} ≥ (976 / 975)^(1/3)`
  (`Theorem 1.3` & `Theorem 7.1`) to `(3 / 2)^d ≤ M(P)^(d + 3)` for every even-degree
  `P ∈ 𝒫_{5, 4, 2}`, giving `M(P)^3 ≥ 9 / 4` (`M(P) ≥ (3 / 2)^(2 / 3) ≈ 1.310371`) for `d ≥ 6`,
  `M(P)^7 ≥ 81 / 16` for `d ≥ 4`, and `M(P)^5 ≥ 9 / 4` unconditionally for all even `d ≥ 2`,
  together with the independent-phase unmultiplied quadratic-lift triangle barrier `≥ 5`.
* `ConstructiveAlternatingTwoClassInfiniteFamiliesTheorem` (**proved**): establishes constructive,
  Bilu-free explicit Mahler measure lower bounds `(((m + 1) / 4) : ℝ)^d ≤ M(P)^(d + 3)`
  for `(m - 1, 2)` and `(1, 2)` and `(((m + 1) / 4) : ℝ)^d ≤ M(P)^(d + 2)` for `(0, 2)` and
  `(m - 1, 1)` across all moduli `m ≥ 1` (nontrivial `> 1` for all `m ≥ 4`).
* `OddPairedModSevenAndNineEightMahlerBoundsTheorem` (**proved**): improves Jha–Thangadurai
  `Theorem 1.2` at `(m, r) ∈ {(7, 3), (7, 6), (9, 8)}` via paired linear lifts with exact
  two-torus supremum `12 (s - 1)` (giving `(49 / 24)^(2 / 5) ≈ 1.330392` vs.
  `(7 / 6)^(2 / 3) ≈ 1.108233` at `m = 7`, `r ∈ {3, 6}`, and `(9 / 4)^(2 / 5) ≈ 1.383162` vs.
  `(3 / 2)^(2 / 3) ≈ 1.310371` at `m = 9, r = 8`, where divisor-modulus Lemma 3.1 and all-odd BDM
  reductions do not apply), paired with the independent-phase coprime single linear-lift sign-torus
  barrier `≥ m` for `m ∈ {3, 4, 5, 6}`.
* `SingleClassTwoWeightedAndEvenModulusSharpeningTheorem` (**proved**): upgrades `r = 2` in
  Jha–Thangadurai `Theorem 1.2` from `(m / 4)^(2 / 3)` (`m ≥ 5`) to `((m + 1) / 4)^(4 / 5)` for
  all `m ≥ 4` and `q^(4 / 9)` for all even moduli `m = 2q ≥ 4` (`2^(4 / 9) ≈ 1.360790` at `m = 4`,
  `3^(4 / 9) ≈ 1.629448` at `m = 6`).

## Open frontier questions
* `LehmerUnrestrictedMahlerMeasureGapConjecture`: Lehmer's 1933 conjecture asking for an absolute
  constant `c > 1` such that `M(P) ≥ c` for every monic reciprocal irreducible non-cyclotomic
  `P ∈ ℤ[X]`.
* `StrongLehmerDegreeTenMinimalityConjecture`: whether Lehmer's degree-ten Salem polynomial
  `X^10 + X^9 - X^7 - X^6 - X^5 - X^4 - X^3 + X + 1` (`M ≈ 1.1762808182...`) achieves the global
  minimum Mahler measure among all `IsLehmerCandidate` polynomials.
-/

set_option autoImplicit false

open scoped Polynomial
open Polynomial

namespace TruthMines.LehmerMahlerCongruenceBounds

/-! ## Settled questions -/

/-- Explicit sharpening of Jha–Thangadurai's two-class bound `c_{5, 4, 2} ≥ (976/975)^(1/3)`
to `(3/2)^d ≤ M(P)^(d + 3)` (`M(P)^3 ≥ 9/4` for `d ≥ 6`, `M(P)^7 ≥ 81/16` for `d ≥ 4`, and
`M(P)^5 ≥ 9/4` for all even `d ≥ 2`), paired with the independent-phase unmultiplied quadratic-lift
triangle barrier `≥ 5`. -/
@[open_question, search_keys "2610.33631" "Jha" "Thangadurai" "Lehmer's problem" "Mahler measure" "976/975"]
def JhaThangaduraiFlagshipFiveFourTwoSharpeningTheorem : Prop :=
  (∀ P : ℤ[X], InAlternatingResidueClass 5 4 2 P → Even P.natDegree →
    ((3 : ℝ) / 2) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (P.natDegree + 3) ∧
      (9 : ℝ) / 4 ≤ (intMahlerMeasure P) ^ 5 ∧
      (4 ≤ P.natDegree → (81 : ℝ) / 16 ≤ (intMahlerMeasure P) ^ 7) ∧
      (6 ≤ P.natDegree → (9 : ℝ) / 4 ≤ (intMahlerMeasure P) ^ 3 ∧ (976 : ℝ) / 975 < 9 / 4)) ∧
  (∀ k u_zero u_one u_two v_zero v_one v_two : ℤ,
    ¬ ((5 : ℤ) ∣ k) →
    (5 : ℤ) ∣ (u_zero - k) → (5 : ℤ) ∣ (u_one + k) → (5 : ℤ) ∣ (u_two - k) →
    (5 : ℤ) ∣ (v_zero - k) → (5 : ℤ) ∣ (v_one + k) → (5 : ℤ) ∣ (v_two - k) →
    (5 : ℤ) ≤
      max
        (max (|u_zero + u_one + u_two| + |v_zero + v_one + v_two|)
             (|u_zero - u_one + u_two| + |v_zero - v_one + v_two|))
        (|u_one| + |v_one|))

theorem jhaThangaduraiFlagshipFiveFourTwoSharpeningTheorem_proved :
    JhaThangaduraiFlagshipFiveFourTwoSharpeningTheorem :=
  ⟨fun _ hP hev ↦ alternating_mod_five_four_two_flagship_bounds hP hev,
   fun _ _ _ _ _ _ _ hk hu_z hu_o hu_t hv_z hv_o hv_t ↦
     unmultiplied_quadratic_lift_mod_five_barrier hk hu_z hu_o hu_t hv_z hv_o hv_t⟩

/-- Constructive Bilu-free Mahler measure lower bounds across four infinite two-class alternating
congruence families `(m - 1, 2)`, `(1, 2)`, `(0, 2)`, and `(m - 1, 1)` for all moduli `m ≥ 1`. -/
@[open_question, search_keys "2610.33631" "two residue classes" "Mahler measure" "Bilu equidistribution" "cyclotomic"]
def ConstructiveAlternatingTwoClassInfiniteFamiliesTheorem : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (P : ℤ[X]), Even P.natDegree →
    (InAlternatingResidueClass (m : ℤ) ((m : ℤ) - 1) 2 P →
      (((m : ℝ) + 1) / 4) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (P.natDegree + 3)) ∧
    (InAlternatingResidueClass (m : ℤ) 1 2 P →
      (((m : ℝ) + 1) / 4) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (P.natDegree + 3)) ∧
    (InAlternatingResidueClass (m : ℤ) 0 2 P →
      (((m : ℝ) + 1) / 4) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (P.natDegree + 2)) ∧
    (InAlternatingResidueClass (m : ℤ) ((m : ℤ) - 1) 1 P →
      (((m : ℝ) + 1) / 4) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (P.natDegree + 2))

theorem constructiveAlternatingTwoClassInfiniteFamiliesTheorem_proved :
    ConstructiveAlternatingTwoClassInfiniteFamiliesTheorem :=
  fun _ hm _ hev ↦
    ⟨fun hP ↦ alternating_class_minus_one_two_weighted_pow_bound hm hP hev,
     fun hP ↦ alternating_class_one_two_weighted_pow_bound hm hP hev,
     fun hP ↦ alternating_class_zero_two_weighted_pow_bound hm hP hev,
     fun hP ↦ alternating_class_minus_one_one_weighted_pow_bound hm hP hev⟩

/-- Paired-lift Mahler measure improvements at `(m, r) ∈ {(7, 3), (7, 6), (9, 8)}`
(`(49/24)^(2/5) ≤ M(P)` at `m = 7, r ∈ {3, 6}` and `(9/4)^(2/5) ≤ M(P)` at `m = 9, r = 8`),
together with the independent-phase coprime single linear-lift sign-torus barrier `≥ m` across
`3 ≤ m ≤ 6`. -/
@[open_question, search_keys "2610.33631" "Borwein Dobrowolski Mossinghoff" "paired resultant" "modulus 7" "Lehmer"]
def OddPairedModSevenAndNineEightMahlerBoundsTheorem : Prop :=
  (∀ P : ℤ[X], InSingleResidueClass 7 3 P → ((49 : ℝ) / 24) ^ ((2 : ℝ) / 5) ≤ intMahlerMeasure P) ∧
  (∀ P : ℤ[X], InSingleResidueClass 7 6 P → ((49 : ℝ) / 24) ^ ((2 : ℝ) / 5) ≤ intMahlerMeasure P) ∧
  (∀ P : ℤ[X], InSingleResidueClass 9 8 P → ((9 : ℝ) / 4) ^ ((2 : ℝ) / 5) ≤ intMahlerMeasure P) ∧
  (∀ m k u u_lin v v_lin : ℤ,
    3 ≤ m → m ≤ 6 → IsCoprime k m →
    m ∣ (u - k) → m ∣ (u_lin - 2 * k) → m ∣ (v + 2 * k) → m ∣ (v_lin + k) →
    m ≤ max (|u + u_lin| + |v + v_lin|) (|u - u_lin| + |v - v_lin|))

theorem oddPairedModSevenAndNineEightMahlerBoundsTheorem_proved :
    OddPairedModSevenAndNineEightMahlerBoundsTheorem :=
  ⟨fun _ hP ↦ (single_class_three_mod_seven_mahler_bound hP).2,
   fun _ hP ↦ (single_class_six_mod_seven_mahler_bound hP).2,
   fun _ hP ↦ (single_class_eight_mod_nine_mahler_bound hP).2,
   fun _ _ _ _ _ _ hm_l hm_h hcop hu hul hv hvl ↦
     single_linear_lift_torus_barrier_le_six hm_l hm_h hcop hu hul hv hvl⟩

/-- Weighted cyclotomic sharpening `((m + 1) / 4)^(4 / 5) ≤ M(P)` (`m ≥ 4`) and even-modulus
doubling bound `q^(4 / 9) ≤ M(P)` (`m = 2q ≥ 4`) for `r = 2`, together with Kronecker's strict
gap `1 < M(P)`. -/
@[open_question, search_keys "2610.33631" "Polynomial.mahlerMeasure" "Polynomial.resultant" "r = 2" "even modulus"]
def SingleClassTwoWeightedAndEvenModulusSharpeningTheorem : Prop :=
  (∀ P : ℤ[X], IsLehmerCandidate P → 1 < intMahlerMeasure P) ∧
  (∀ (m : ℕ) (P : ℤ[X]), 4 ≤ m → InSingleResidueClass (m : ℤ) 2 P →
    (((m : ℝ) + 1) / 4) ^ ((4 : ℝ) / 5) ≤ intMahlerMeasure P) ∧
  (∀ (q : ℕ) (P : ℤ[X]), 2 ≤ q → InSingleResidueClass ((2 * q : ℕ) : ℤ) 2 P →
    (q : ℝ) ^ ((4 : ℝ) / 9) ≤ intMahlerMeasure P)

theorem singleClassTwoWeightedAndEvenModulusSharpeningTheorem_proved :
    SingleClassTwoWeightedAndEvenModulusSharpeningTheorem :=
  ⟨fun _ hP ↦ hP.one_lt_intMahlerMeasure,
   fun _ _ hm hP ↦ (single_class_two_weighted_mahler_bound hm hP).2,
   fun _ _ hq hP ↦ (single_class_two_even_modulus_mahler_bound hq hP).2⟩

/-! ## Open frontier questions -/

/-- Lehmer's degree-ten Salem polynomial `X^10 + X^9 - X^7 - X^6 - X^5 - X^4 - X^3 + X + 1`
(`M ≈ 1.1762808182...`). -/
noncomputable def lehmerDegreeTenPoly : ℤ[X] :=
  X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1

/-- **Lehmer's Unrestricted Mahler Measure Gap Conjecture (1933)**:
There exists an absolute constant `c > 1` such that `intMahlerMeasure P ≥ c` for every monic
reciprocal irreducible non-cyclotomic polynomial `P ∈ ℤ[X]` of degree at least `2`. -/
@[open_question, search_keys "Lehmer's problem" "Lehmer's conjecture" "Mahler measure" "1.17628"]
def LehmerUnrestrictedMahlerMeasureGapConjecture : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∀ P : ℤ[X], IsLehmerCandidate P → c ≤ intMahlerMeasure P

/-- **Strong Lehmer Extremality Question (`M(P) ≥ M(L_ten)`)**:
Whether Lehmer's degree-ten Salem polynomial achieves the global minimum Mahler measure among all
monic reciprocal irreducible non-cyclotomic integer polynomials of degree at least `2`. -/
@[open_question, search_keys "Lehmer's polynomial" "1.1762808" "Salem number" "Mahler measure minimum"]
def StrongLehmerDegreeTenMinimalityConjecture : Prop :=
  ∀ P : ℤ[X], IsLehmerCandidate P → intMahlerMeasure lehmerDegreeTenPoly ≤ intMahlerMeasure P

#frontier

end TruthMines.LehmerMahlerCongruenceBounds
