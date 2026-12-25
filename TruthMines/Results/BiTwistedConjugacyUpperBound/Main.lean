module

public import TruthMines.Results.BiTwistedConjugacyUpperBound.Classification

/-!
# Headline Results for Bi-Twisted Conjugacy Upper Bounds

This module collects the headline theorems resolving Question 3.12 (Section 3) of
Pieter Senden and Sam Tertooy, *Bi-twisted conjugacy in finite groups* (`arXiv:2603.01679v2`,
*Mathematische Nachrichten*, 2026), together with an elementary, character-free proof of
Proposition 3.9 (`prop:upperboundBiTwistedConjugacyNumbers`):

* `biTwisted_upperBound_prop` and `biTwisted_upperBound_prop_rat`: the three-way equivalence
  `((p + q - 1) / (p * q)) * |G| < R(φ, ψ) ↔ φ = ψ ∧ φ.range ≤ Z(G) ↔ R(φ, ψ) = |G|`.
* `abelian_not_attains_biTwisted_bound` and `abelian_not_attains_primePair_bound`: no nontrivial
  finite abelian group attains the prime-pair bound `p * q * R(φ, ψ) = (p + q - 1) * |G|` (and
  no finite abelian group attains it for any `2 ≤ p ≤ q` with
  `Nontrivial G → p ≤ smallestPrimeDivisor G`).
* `attains_biTwisted_upperBound_iff`, `attains_biTwisted_upperBound_iff_exists_surjection`,
  `attains_biTwisted_upperBound_rat_iff`, and `attains_biTwisted_upperBound_div_iff`: complete
  if-and-only-if classification of all finite non-abelian groups attaining the bound.
* `attains_biTwisted_upperBound_imp_cyclicImage_self`: attainment via any pair `(φ, ψ)` implies
  attainment via a single cyclic-image endomorphism `(θ, θ)`.

All theorems in this file are universe-polymorphic (`G : Type u`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BiTwistedConjugacyUpperBound

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- Rational form of Proposition 3.9 (`prop:upperboundBiTwistedConjugacyNumbers`) of Senden and
Tertooy (`arXiv:2603.01679v2`): for any finite non-abelian group `G` and endomorphisms
`φ, ψ : G →* G`,
`((p + q - 1) / (p * q)) * |G| < R(φ, ψ) ↔ φ = ψ ∧ φ.range ≤ Z(G) ↔ R(φ, ψ) = |G|`. -/
theorem biTwisted_upperBound_prop_rat_aux (hG : ¬ IsMulCommutative G) (φ ψ : G →* G) :
    ((((smallestPrimeDivisor G : ℚ) + (companionPrimeParam G : ℚ) - 1) /
        ((smallestPrimeDivisor G : ℚ) * (companionPrimeParam G : ℚ))) * (Fintype.card G : ℚ) <
        (reidemeisterNumber φ ψ : ℚ) ↔
      φ = ψ ∧ φ.range ≤ Subgroup.center G) ∧
    (φ = ψ ∧ φ.range ≤ Subgroup.center G ↔ reidemeisterNumber φ ψ = Fintype.card G) := by
  have _ : Nontrivial G := nontrivial_of_not_isMulCommutative hG
  have hp : 1 ≤ smallestPrimeDivisor G := smallestPrimeDivisor_prime.one_le
  have hq : 1 ≤ companionPrimeParam G := companionPrimeParam_prime.one_le
  rw [← bound_lt_mul_iff_rat hp hq]
  exact biTwisted_upperBound_prop hG φ ψ

/-- Rational-equality form of attainment is equivalent to the exact natural-number form for every
finite non-abelian group `G`. -/
theorem attains_biTwisted_upperBound_rat_iff_nat_aux (hG : ¬ IsMulCommutative G) :
    (∃ φ ψ : G →* G,
      (reidemeisterNumber φ ψ : ℚ) =
        (((smallestPrimeDivisor G : ℚ) + (companionPrimeParam G : ℚ) - 1) /
          ((smallestPrimeDivisor G : ℚ) * (companionPrimeParam G : ℚ))) *
          (Fintype.card G : ℚ)) ↔
    ∃ φ ψ : G →* G,
      smallestPrimeDivisor G * companionPrimeParam G * reidemeisterNumber φ ψ =
        (smallestPrimeDivisor G + companionPrimeParam G - 1) * Fintype.card G := by
  have _ : Nontrivial G := nontrivial_of_not_isMulCommutative hG
  have hp : 1 ≤ smallestPrimeDivisor G := smallestPrimeDivisor_prime.one_le
  have hq : 1 ≤ companionPrimeParam G := companionPrimeParam_prime.one_le
  constructor
  · rintro ⟨φ, ψ, h⟩
    exact ⟨φ, ψ, (mul_eq_bound_iff_rat hp hq).mpr h⟩
  · rintro ⟨φ, ψ, h⟩
    exact ⟨φ, ψ, (mul_eq_bound_iff_rat hp hq).mp h⟩

/-- Rational-equality form of the complete classification of finite non-abelian groups attaining
the bi-twisted conjugacy upper bound. -/
theorem attains_biTwisted_upperBound_rat_iff_aux (hG : ¬ IsMulCommutative G) :
    (∃ φ ψ : G →* G,
      (reidemeisterNumber φ ψ : ℚ) =
        (((smallestPrimeDivisor G : ℚ) + (companionPrimeParam G : ℚ) - 1) /
          ((smallestPrimeDivisor G : ℚ) * (companionPrimeParam G : ℚ))) *
          (Fintype.card G : ℚ)) ↔
    ∃ r s : ℕ,
      ((r = smallestPrimeDivisor G ∧ s = companionPrimeParam G) ∨
        (r = companionPrimeParam G ∧ s = smallestPrimeDivisor G)) ∧
      ∃ x : G,
        x ∉ Subgroup.center G ∧
        (∃ k : ℕ, 1 ≤ k ∧ orderOf x = r ^ k) ∧
        x ^ r ∈ Subgroup.center G ∧
        (Subgroup.centralizer ({x} : Set G)).index = s ∧
        orderOf x ∣ Monoid.exponent (Abelianization G) := by
  rw [attains_biTwisted_upperBound_rat_iff_nat_aux hG]
  exact attains_biTwisted_upperBound_iff hG

/-- Natural-number division form of the complete classification (exact because
`p * q ∣ (p + q - 1) * |G|` for every finite non-abelian group `G`). -/
theorem attains_biTwisted_upperBound_div_iff_aux (hG : ¬ IsMulCommutative G) :
    (∃ φ ψ : G →* G,
      reidemeisterNumber φ ψ =
        (smallestPrimeDivisor G + companionPrimeParam G - 1) * Fintype.card G /
          (smallestPrimeDivisor G * companionPrimeParam G)) ↔
    ∃ r s : ℕ,
      ((r = smallestPrimeDivisor G ∧ s = companionPrimeParam G) ∨
        (r = companionPrimeParam G ∧ s = smallestPrimeDivisor G)) ∧
      ∃ x : G,
        x ∉ Subgroup.center G ∧
        (∃ k : ℕ, 1 ≤ k ∧ orderOf x = r ^ k) ∧
        x ^ r ∈ Subgroup.center G ∧
        (Subgroup.centralizer ({x} : Set G)).index = s ∧
        orderOf x ∣ Monoid.exponent (Abelianization G) := by
  have _ : Nontrivial G := nontrivial_of_not_isMulCommutative hG
  have hp : 1 ≤ smallestPrimeDivisor G := smallestPrimeDivisor_prime.one_le
  have hq : 1 ≤ companionPrimeParam G := companionPrimeParam_prime.one_le
  have hdvd := primePair_mul_dvd_boundNum_of_not_isMulCommutative hG
  rw [← attains_biTwisted_upperBound_iff hG]
  constructor
  · rintro ⟨φ, ψ, h⟩
    exact ⟨φ, ψ, (mul_eq_bound_iff_div hp hq hdvd).mpr h⟩
  · rintro ⟨φ, ψ, h⟩
    exact ⟨φ, ψ, (mul_eq_bound_iff_div hp hq hdvd).mp h⟩

/-- Re-export of the abelian non-attainment obstruction. -/
theorem abelian_not_attains_biTwisted_bound_aux (hG : IsMulCommutative G) (φ ψ : G →* G)
    {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (hple : Nontrivial G → p ≤ smallestPrimeDivisor G) :
    p * q * reidemeisterNumber φ ψ ≠ (p + q - 1) * Fintype.card G :=
  abelian_not_attains_bound hG φ ψ hp hpq hple

end TruthMines.Results.BiTwistedConjugacyUpperBound

end
