import TruthMines.Frontier
import TruthMines.BiTwistedConjugacyUpperBound.Main

/-!
# Named Questions and Frontier for Bi-Twisted Conjugacy Upper Bounds

This module registers our complete resolution of Question 3.12 (Section 3) of
Pieter Senden and Sam Tertooy, *Bi-twisted conjugacy in finite groups* (`arXiv:2603.01679v2`,
*Mathematische Nachrichten*, 2026), asking for a characterization of all finite groups `G`
attaining the upper bound `R(φ, ψ) = ((p + q - 1) / (p * q)) * |G|` of Proposition 3.9
(`prop:upperboundBiTwistedConjugacyNumbers`).

Note: `Main.lean` proves all theorems universe-polymorphically (`G : Type u`); the frontier
proposition below instantiates `G : Type` (`Type 0`).

## Settled
* `BiTwistedConjugacyUpperBoundClassification` (**proved**): complete if-and-only-if
  classification of all finite non-abelian groups `G : Type` attaining
  `p * q * R(φ, ψ) = (p + q - 1) * |G|` (equivalently `R(φ, ψ) = ((p + q - 1) / (p * q)) * |G|`),
  together with the cyclic-image single-endomorphism attainment property (a single cyclic-image
  endomorphism `(θ, θ)`) and non-attainment for all nontrivial finite abelian groups.
-/

set_option autoImplicit false

namespace TruthMines.BiTwistedConjugacyUpperBound

open _root_.BiTwistedConjugacyUpperBound

/-! ## Settled question -/

/-- Complete resolution of Question 3.12 (Section 3) of Pieter Senden and Sam Tertooy,
*Bi-twisted conjugacy in finite groups* (`arXiv:2603.01679v2`, *Mathematische Nachrichten*, 2026),
characterizing attainment of the upper bound in Proposition 3.9
(`prop:upperboundBiTwistedConjugacyNumbers`):
1. A finite non-abelian group `G : Type` admits endomorphisms `φ, ψ : G →* G` attaining
   `p * q * R(φ, ψ) = (p + q - 1) * |G|` (where `p = smallestPrimeDivisor G` and
   `q = companionPrimeParam G`) if and only if there exist `(r, s) ∈ {(p, q), (q, p)}` and an
   element `x ∈ G \ Z(G)` of prime-power order `r ^ k` (`1 ≤ k`) such that `x ^ r ∈ Z(G)`,
   `[G : C_G(x)] = s`, and `orderOf x ∣ Monoid.exponent (Abelianization G)`.
2. For every finite non-abelian group `G`, attainment in exact natural-number form is equivalent
   to attainment of the rational bound `R(φ, ψ) = ((p + q - 1) / (p * q)) * |G|`.
3. Whenever a finite non-abelian group `G` attains this bound via some pair `(φ, ψ)`, it attains
   the bound via a single cyclic-image endomorphism `(θ, θ)`.
4. No nontrivial finite abelian group attains `p * q * R(φ, ψ) = (p + q - 1) * |G|`. -/
@[open_question, search_keys "2603.01679" "Senden" "Tertooy" "bi-twisted conjugacy" "Reidemeister"]
def BiTwistedConjugacyUpperBoundClassification : Prop :=
  (∀ (G : Type) [Group G] [Fintype G], ¬ IsMulCommutative G →
    ((∃ φ ψ : G →* G,
        smallestPrimeDivisor G * companionPrimeParam G * reidemeisterNumber φ ψ =
          (smallestPrimeDivisor G + companionPrimeParam G - 1) * Fintype.card G) ↔
      ∃ r s : ℕ,
        ((r = smallestPrimeDivisor G ∧ s = companionPrimeParam G) ∨
          (r = companionPrimeParam G ∧ s = smallestPrimeDivisor G)) ∧
        ∃ x : G,
          x ∉ Subgroup.center G ∧
          (∃ k : ℕ, 1 ≤ k ∧ orderOf x = r ^ k) ∧
          x ^ r ∈ Subgroup.center G ∧
          (Subgroup.centralizer ({x} : Set G)).index = s ∧
          orderOf x ∣ Monoid.exponent (Abelianization G)) ∧
    ((∃ φ ψ : G →* G,
        (reidemeisterNumber φ ψ : ℚ) =
          (((smallestPrimeDivisor G : ℚ) + (companionPrimeParam G : ℚ) - 1) /
            ((smallestPrimeDivisor G : ℚ) * (companionPrimeParam G : ℚ))) *
            (Fintype.card G : ℚ)) ↔
      ∃ φ ψ : G →* G,
        smallestPrimeDivisor G * companionPrimeParam G * reidemeisterNumber φ ψ =
          (smallestPrimeDivisor G + companionPrimeParam G - 1) * Fintype.card G) ∧
    (∀ φ ψ : G →* G,
      smallestPrimeDivisor G * companionPrimeParam G * reidemeisterNumber φ ψ =
        (smallestPrimeDivisor G + companionPrimeParam G - 1) * Fintype.card G →
      ∃ θ : G →* G,
        IsCyclic θ.range ∧
        smallestPrimeDivisor G * companionPrimeParam G * reidemeisterNumber θ θ =
          (smallestPrimeDivisor G + companionPrimeParam G - 1) * Fintype.card G)) ∧
  (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], IsMulCommutative G →
    ∀ φ ψ : G →* G,
      smallestPrimeDivisor G * companionPrimeParam G * reidemeisterNumber φ ψ ≠
        (smallestPrimeDivisor G + companionPrimeParam G - 1) * Fintype.card G)

/-- Proof of `BiTwistedConjugacyUpperBoundClassification`. -/
theorem biTwistedConjugacyUpperBoundClassification_proved :
    BiTwistedConjugacyUpperBoundClassification :=
  ⟨fun _ _ _ hG =>
    ⟨attains_biTwisted_upperBound_iff hG,
     attains_biTwisted_upperBound_rat_iff_nat hG,
     attains_biTwisted_upperBound_imp_cyclicImage_self hG⟩,
   fun _ _ _ _ hG φ ψ => abelian_not_attains_primePair_bound hG φ ψ⟩

end TruthMines.BiTwistedConjugacyUpperBound
