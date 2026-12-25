module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Statements for Bi-Twisted Conjugacy Upper Bounds

Core definitions of bi-twisted conjugacy classes, Reidemeister numbers `R(φ, ψ)`, and the prime
parameters `(smallestPrimeDivisor G, companionPrimeParam G)`, together with the complete
classification resolving Question 3.12 and Proposition 3.9 of Senden and Tertooy
(`arXiv:2603.01679v2`, *Mathematische Nachrichten*, 2026).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BiTwistedConjugacyUpperBound

universe u

section Relations

variable {G : Type u} [Group G]

/-- Bi-twisted conjugacy relation on a group `G` for endomorphisms `φ, ψ : G →* G`:
`x` and `y` are `(φ, ψ)`-twisted conjugate if `y = φ g * x * (ψ g)⁻¹` for some `g : G`. -/
def BiTwistedConjRel (φ ψ : G →* G) (x y : G) : Prop :=
  ∃ g : G, y = φ g * x * (ψ g)⁻¹

/-- The setoid on `G` defined by bi-twisted conjugacy for `φ, ψ : G →* G`. -/
def biTwistedSetoid (φ ψ : G →* G) : Setoid G where
  r := BiTwistedConjRel φ ψ
  iseqv :=
    { refl := fun x => ⟨1, by simp⟩
      symm := by
        rintro x y ⟨g, rfl⟩
        refine ⟨g⁻¹, ?_⟩
        simp [mul_assoc]
      trans := by
        rintro x y z ⟨g, rfl⟩ ⟨h, rfl⟩
        refine ⟨h * g, ?_⟩
        simp [mul_assoc] }

/-- The type of `(φ, ψ)`-twisted conjugacy classes of `G`. -/
abbrev BiTwistedClasses (φ ψ : G →* G) : Type u :=
  Quotient (biTwistedSetoid φ ψ)

/-- The Reidemeister number `R(φ, ψ)`, defined as the cardinality of the set of `(φ, ψ)`-twisted
conjugacy classes of `G`. -/
noncomputable def reidemeisterNumber (φ ψ : G →* G) : ℕ :=
  Nat.card (BiTwistedClasses φ ψ)

end Relations

/-- Smallest prime divisor `p` of `|G|` (or `1` if `|G| = 1`). -/
def smallestPrimeDivisor (G : Type u) [Group G] [Fintype G] : ℕ :=
  (Fintype.card G).minFac

/-- The companion prime parameter `q` from Proposition 3.9
(`prop:upperboundBiTwistedConjugacyNumbers`) of Senden and Tertooy (`arXiv:2603.01679v2`):
if `p ^ 3 ∣ |G|` then `q = p`; otherwise `q` is the smallest prime divisor of `|G|` strictly
greater than `p` (defaulting to `p` when `|G| ∈ {1, p, p²}`, which only occurs for abelian
groups). -/
def companionPrimeParam (G : Type u) [Group G] [Fintype G] : ℕ :=
  let p := smallestPrimeDivisor G
  if p ^ 3 ∣ Fintype.card G then p
  else
    let pFree := Fintype.card G / p ^ (Fintype.card G).factorization p
    if 1 < pFree then pFree.minFac else p

/-- Complete resolution of Question 3.12 (Section 3) of Pieter Senden and Sam Tertooy,
*Bi-twisted conjugacy in finite groups* (`arXiv:2603.01679v2`, *Mathematische Nachrichten*, 2026). -/
def Claim.biTwistedConjugacyUpperBoundClassification_proved : Prop :=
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

/-- Rational form of Proposition 3.9 (`prop:upperboundBiTwistedConjugacyNumbers`) for finite
non-abelian groups `G : Type u`. -/
def Claim.biTwisted_upperBound_prop_rat : Prop :=
  ∀ {G : Type u} [Group G] [Fintype G], ¬ IsMulCommutative G → ∀ φ ψ : G →* G,
    ((((smallestPrimeDivisor G : ℚ) + (companionPrimeParam G : ℚ) - 1) /
        ((smallestPrimeDivisor G : ℚ) * (companionPrimeParam G : ℚ))) * (Fintype.card G : ℚ) <
        (reidemeisterNumber φ ψ : ℚ) ↔
      φ = ψ ∧ φ.range ≤ Subgroup.center G) ∧
    (φ = ψ ∧ φ.range ≤ Subgroup.center G ↔ reidemeisterNumber φ ψ = Fintype.card G)

/-- Equivalence between rational and exact natural-number attainment forms for finite non-abelian
groups `G : Type u`. -/
def Claim.attains_biTwisted_upperBound_rat_iff_nat : Prop :=
  ∀ {G : Type u} [Group G] [Fintype G], ¬ IsMulCommutative G →
    ((∃ φ ψ : G →* G,
        (reidemeisterNumber φ ψ : ℚ) =
          (((smallestPrimeDivisor G : ℚ) + (companionPrimeParam G : ℚ) - 1) /
            ((smallestPrimeDivisor G : ℚ) * (companionPrimeParam G : ℚ))) *
            (Fintype.card G : ℚ)) ↔
      ∃ φ ψ : G →* G,
        smallestPrimeDivisor G * companionPrimeParam G * reidemeisterNumber φ ψ =
          (smallestPrimeDivisor G + companionPrimeParam G - 1) * Fintype.card G)

/-- Rational-equality form of the complete classification for finite non-abelian groups
`G : Type u`. -/
def Claim.attains_biTwisted_upperBound_rat_iff : Prop :=
  ∀ {G : Type u} [Group G] [Fintype G], ¬ IsMulCommutative G →
    ((∃ φ ψ : G →* G,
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
          orderOf x ∣ Monoid.exponent (Abelianization G))

/-- Natural-number division form of the complete classification for finite non-abelian groups
`G : Type u`. -/
def Claim.attains_biTwisted_upperBound_div_iff : Prop :=
  ∀ {G : Type u} [Group G] [Fintype G], ¬ IsMulCommutative G →
    ((∃ φ ψ : G →* G,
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
          orderOf x ∣ Monoid.exponent (Abelianization G))

/-- Abelian non-attainment obstruction for finite abelian groups `G : Type u`. -/
def Claim.abelian_not_attains_biTwisted_bound : Prop :=
  ∀ {G : Type u} [Group G] [Fintype G], IsMulCommutative G → ∀ φ ψ : G →* G,
    ∀ {p q : ℕ}, 2 ≤ p → p ≤ q → (Nontrivial G → p ≤ smallestPrimeDivisor G) →
      p * q * reidemeisterNumber φ ψ ≠ (p + q - 1) * Fintype.card G

end TruthMines.Results.BiTwistedConjugacyUpperBound

end
