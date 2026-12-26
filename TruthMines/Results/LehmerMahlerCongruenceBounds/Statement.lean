module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.MahlerMeasure

/-!
# Statements for Lehmer's Mahler Measure Problem under Coefficient Congruences

Defines the canonical complex Mahler measure `intMahlerMeasure`, reciprocal and non-cyclotomic
integer polynomial predicates `IsReciprocalIntPoly`, `HasNoCyclotomicFactor`, `IsLehmerCandidate`,
and the single-class and two-class alternating congruence families `InSingleResidueClass` and
`InAlternatingResidueClass`, together with the four settled pure-kernel Mahler measure claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.LehmerMahlerCongruenceBounds

open scoped Polynomial
open Polynomial

/-- The canonical complex Mahler measure of an integer polynomial `P : ℤ[X]`. -/
noncomputable def intMahlerMeasure (P : ℤ[X]) : ℝ :=
  (P.map (Int.castRingHom ℂ)).mahlerMeasure

/-- `P : ℤ[X]` is reciprocal if its coefficients satisfy `coeff j = coeff (natDegree - j)`
for all `0 ≤ j ≤ natDegree`. -/
def IsReciprocalIntPoly (P : ℤ[X]) : Prop :=
  ∀ j : ℕ, j ≤ P.natDegree → P.coeff j = P.coeff (P.natDegree - j)

/-- `P : ℤ[X]` has no cyclotomic factor over `ℤ`. -/
def HasNoCyclotomicFactor (P : ℤ[X]) : Prop :=
  ∀ n : ℕ, 0 < n → ¬ cyclotomic n ℤ ∣ P

/-- A monic, irreducible, reciprocal, non-cyclotomic integer polynomial of even degree `d ≥ 2`. -/
structure IsLehmerCandidate (P : ℤ[X]) : Prop where
  monic : P.Monic
  irreducible : Irreducible P
  reciprocal : IsReciprocalIntPoly P
  noCyclotomic : HasNoCyclotomicFactor P
  evenDeg : Even P.natDegree
  twoLeDeg : 1 + 1 ≤ P.natDegree

/-- Single interior-coefficient congruence class `𝒫_{m, r}`: all interior coefficients `coeff j`
(`1 ≤ j < deg P`) are congruent to `r` modulo `m`. -/
def InSingleResidueClass (m r : ℤ) (P : ℤ[X]) : Prop :=
  IsLehmerCandidate P ∧
    ∀ j : ℕ, 1 ≤ j → j < P.natDegree → m ∣ (P.coeff j - r)

/-- Two-class alternating interior-coefficient congruence class `𝒫_{m, a, b}`: odd-indexed
interior coefficients are `≡ a (mod m)` and even-indexed interior coefficients are `≡ b (mod m)`. -/
def InAlternatingResidueClass (m a b : ℤ) (P : ℤ[X]) : Prop :=
  IsLehmerCandidate P ∧
    (∀ j : ℕ, 1 ≤ j → j < P.natDegree → Odd j → m ∣ (P.coeff j - a)) ∧
    (∀ j : ℕ, 1 ≤ j → j < P.natDegree → Even j → m ∣ (P.coeff j - b))

/-- Explicit sharpening of Jha–Thangadurai's two-class bound `c_{5, 4, 2} ≥ (976/975)^(1/3)`
paired with the independent-phase unmultiplied quadratic-lift triangle barrier `≥ 5`. -/
def Claim.jhaThangaduraiCase5_4_2SharpeningTheorem : Prop :=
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

/-- Constructive Bilu-free Mahler measure lower bounds across four infinite two-class alternating
congruence families `(m - 1, 2)`, `(1, 2)`, `(0, 2)`, and `(m - 1, 1)` for all moduli `m ≥ 1`. -/
def Claim.constructiveAlternatingTwoClassInfiniteFamiliesTheorem : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (P : ℤ[X]), Even P.natDegree →
    (InAlternatingResidueClass (m : ℤ) ((m : ℤ) - 1) 2 P →
      (((m : ℝ) + 1) / 4) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (P.natDegree + 3)) ∧
    (InAlternatingResidueClass (m : ℤ) 1 2 P →
      (((m : ℝ) + 1) / 4) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (P.natDegree + 3)) ∧
    (InAlternatingResidueClass (m : ℤ) 0 2 P →
      (((m : ℝ) + 1) / 4) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (P.natDegree + 2)) ∧
    (InAlternatingResidueClass (m : ℤ) ((m : ℤ) - 1) 1 P →
      (((m : ℝ) + 1) / 4) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (P.natDegree + 2))

/-- Paired-lift Mahler measure improvements at `(m, r) ∈ {(7, 3), (7, 6), (9, 8)}`,
together with the independent-phase coprime single linear-lift sign-torus barrier `≥ m` across
`3 ≤ m ≤ 6`. -/
def Claim.oddPairedMod7And9MahlerBoundsTheorem : Prop :=
  (∀ P : ℤ[X], InSingleResidueClass 7 3 P → ((49 : ℝ) / 24) ^ ((2 : ℝ) / 5) ≤ intMahlerMeasure P) ∧
  (∀ P : ℤ[X], InSingleResidueClass 7 6 P → ((49 : ℝ) / 24) ^ ((2 : ℝ) / 5) ≤ intMahlerMeasure P) ∧
  (∀ P : ℤ[X], InSingleResidueClass 9 8 P → ((9 : ℝ) / 4) ^ ((2 : ℝ) / 5) ≤ intMahlerMeasure P) ∧
  (∀ m k u u_lin v v_lin : ℤ,
    3 ≤ m → m ≤ 6 → IsCoprime k m →
    m ∣ (u - k) → m ∣ (u_lin - 2 * k) → m ∣ (v + 2 * k) → m ∣ (v_lin + k) →
    m ≤ max (|u + u_lin| + |v + v_lin|) (|u - u_lin| + |v - v_lin|))

/-- Weighted cyclotomic sharpening `((m + 1) / 4)^(4 / 5) ≤ M(P)` (`m ≥ 4`) and even-modulus
doubling bound `q^(4 / 9) ≤ M(P)` (`m = 2q ≥ 4`) for `r = 2`, together with Kronecker's strict
gap `1 < M(P)`. -/
def Claim.singleClass2WeightedAndEvenModulusSharpeningTheorem : Prop :=
  (∀ P : ℤ[X], IsLehmerCandidate P → 1 < intMahlerMeasure P) ∧
  (∀ (m : ℕ) (P : ℤ[X]), 4 ≤ m → InSingleResidueClass (m : ℤ) 2 P →
    (((m : ℝ) + 1) / 4) ^ ((4 : ℝ) / 5) ≤ intMahlerMeasure P) ∧
  (∀ (q : ℕ) (P : ℤ[X]), 2 ≤ q → InSingleResidueClass ((2 * q : ℕ) : ℤ) 2 P →
    (q : ℝ) ^ ((4 : ℝ) / 9) ≤ intMahlerMeasure P)

end TruthMines.Results.LehmerMahlerCongruenceBounds
