module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Adjoin.Basic

/-!
# Statements for Composite `k`-ary Legendre Pairs and Theorem 5

Defines `k`-ary Legendre pairs, Butson Hadamard matrices, Theorem 5 border coordinates,
the cyclotomic integer ring `cycloRing k`, the `-1 ∈ ⟨2⟩ (mod m)` condition, and all
headline claims of this package.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.KaryLegendrePairs

open scoped BigOperators Matrix ComplexConjugate

/-- Canonical primitive `m`-th root of unity `exp(2πi / m)` in `ℂ`. -/
noncomputable def primRoot (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

/-- A sequence `A : ZMod ℓ → ℂ` is `k`-ary if every entry satisfies `a ^ k = 1`. -/
def IsKary (k : ℕ) {ℓ : ℕ} (A : ZMod ℓ → ℂ) : Prop :=
  ∀ j : ZMod ℓ, A j ^ k = 1

/-- Periodic autocorrelation function `PAF(A, s) = ∑ j, A j * star (A (j + s))`. -/
def paf {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) (s : ZMod ℓ) : ℂ :=
  ∑ j : ZMod ℓ, A j * star (A (j + s))

/-- Sequence sum `∑ j, A j`. -/
def seqSum {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) : ℂ :=
  ∑ j : ZMod ℓ, A j

/-- Two sequences `A, B : ZMod ℓ → ℂ` form a `k`-ary Legendre pair if both are `k`-ary and
`PAF(A, s) + PAF(B, s) = -2` for every nonzero lag `s`. -/
def IsKaryLegendrePair (k : ℕ) {ℓ : ℕ} [NeZero ℓ] (A B : ZMod ℓ → ℂ) : Prop :=
  IsKary k A ∧ IsKary k B ∧ ∀ s : ZMod ℓ, s ≠ 0 → paf A s + paf B s = -2

/-- A Butson Hadamard matrix `H(m, n)` is an `n × n` matrix with `m`-th root-of-unity entries
satisfying `H * Hᴴ = n • 1`. -/
def IsButsonHadamard (m n : ℕ) (H : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i j : Fin n, H i j ^ m = 1) ∧
    H * Hᴴ = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)

/-- Border coordinate `z = (α - β - star α - star β) / 2` in equation (7) of Theorem 5 (I). -/
noncomputable def borderOddZ (α β : ℂ) : ℂ :=
  (α - β - star α - star β) / 2

/-- Border coordinate `w = star ζ * (β - α - star α - star β) / 2` in equation (7) of
Theorem 5 (I). -/
noncomputable def borderOddW (ζ α β : ℂ) : ℂ :=
  star ζ * (β - α - star α - star β) / 2

/-- Border coordinate `x = (α - β - star α - star β) / 2` in equation (8) of Theorem 5 (II). -/
noncomputable def borderEvenX (α β : ℂ) : ℂ :=
  (α - β - star α - star β) / 2

/-- Border coordinate `y = (β - α - star α - star β) / 2` in equation (8) of Theorem 5 (II). -/
noncomputable def borderEvenY (α β : ℂ) : ℂ :=
  (β - α - star α - star β) / 2

/-- The cyclotomic integer subring `ℤ[primRoot k] ⊆ ℂ`. -/
noncomputable abbrev cycloRing (k : ℕ) : Subalgebra ℤ ℂ :=
  Algebra.adjoin ℤ ({primRoot k} : Set ℂ)

/-- Arithmetic condition `-1 ∈ ⟨2⟩ ⊆ (ℤ / mℤ)ˣ` (equivalently `∃ r, (2 : ZMod m) ^ r = -1`).
Note that for `m = 1`, `r = 0` witnesses this because `1 = -1` in `ZMod 1`. -/
def NegOneIn2Subgroup (m : ℕ) : Prop :=
  ∃ r : ℕ, (2 : ZMod m) ^ r = -1

/-- Odd prime-power generalization of Theorem 1 and Corollary 6 (`arXiv:2611.31067v1`). -/
def OddPrimePowLegendreButson : Prop :=
  ∀ (p e ℓ : ℕ) [NeZero ℓ],
    Nat.Prime p → Odd p → 1 ≤ e → 2 ≤ ℓ →
    ∀ A B : ZMod ℓ → ℂ, IsKaryLegendrePair (p ^ e) A B →
      p ∣ (ℓ + 1) ∧
      ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
        IsButsonHadamard (2 * p ^ e) (2 * ℓ + 2) H

/-- Butson Hadamard existence for composite alphabets `k = 2^a * m` with `-1 ∈ ⟨2⟩ (mod m)`. -/
def NegOneIn2SubgroupLegendreButson : Prop :=
  ∀ (a m ℓ : ℕ) [NeZero ℓ],
    0 < m → Odd m → NegOneIn2Subgroup m →
    ∀ A B : ZMod ℓ → ℂ, IsKaryLegendrePair (2 ^ a * m) A B →
      (a = 0 → ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
        IsButsonHadamard (2 * (2 ^ a * m)) (2 * ℓ + 2) H) ∧
      (1 ≤ a → ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
        IsButsonHadamard (2 ^ a * m) (2 * ℓ + 2) H)

/-! ## Claims -/

def Claim.odd_prime_pow_theorem5_and_butsonHadamard : Prop :=
  ∀ {p e ℓ : ℕ} [NeZero ℓ],
    Nat.Prime p → Odd p → 1 ≤ e → ∀ {A B : ZMod ℓ → ℂ},
    IsKaryLegendrePair (p ^ e) A B → 2 ≤ ℓ →
    p ∣ (ℓ + 1) ∧
    (∃ u v : ℂ, u ^ (p ^ e) = 1 ∧ v ^ (p ^ e) = 1 ∧
      borderOddZ (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ (2 * p ^ e) = 1 ∧
      borderOddW (primRoot (2 * p ^ e))
        (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ (2 * p ^ e) = 1) ∧
    (∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
      IsButsonHadamard (2 * p ^ e) (2 * ℓ + 2) H)

def Claim.butsonHadamard_of_pow_2 : Prop :=
  ∀ {a ℓ : ℕ} [NeZero ℓ], 1 ≤ a → ∀ {A B : ZMod ℓ → ℂ},
    IsKaryLegendrePair (2 ^ a) A B →
    (Even ℓ → 2 ≤ a) ∧
    (∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
      IsButsonHadamard (2 ^ a) (2 * ℓ + 2) H)

def Claim.negOneIn2Subgroup_odd_theorem5_and_butsonHadamard : Prop :=
  ∀ {k ℓ : ℕ} [NeZero ℓ],
    0 < k → Odd k → NegOneIn2Subgroup k → ∀ {A B : ZMod ℓ → ℂ},
    IsKaryLegendrePair k A B →
    (seqSum A * star (seqSum A) = 1 ∧ seqSum B * star (seqSum B) = 1) ∧
    (∃ u v : ℂ, u ^ k = 1 ∧ v ^ k = 1 ∧
      borderOddZ (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ (2 * k) = 1 ∧
      borderOddW (primRoot (2 * k))
        (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ (2 * k) = 1) ∧
    (∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
      IsButsonHadamard (2 * k) (2 * ℓ + 2) H)

def Claim.negOneIn2Subgroup_even_theorem5_and_butsonHadamard : Prop :=
  ∀ {a m ℓ : ℕ} [NeZero ℓ],
    1 ≤ a → 0 < m → Odd m → NegOneIn2Subgroup m →
    ∀ {A B : ZMod ℓ → ℂ}, IsKaryLegendrePair (2 ^ a * m) A B →
    ((∃ u v : ℂ, u ^ (2 ^ a * m) = 1 ∧ v ^ (2 ^ a * m) = 1 ∧
        borderEvenX (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ (2 ^ a * m) = 1 ∧
        borderEvenY (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ (2 ^ a * m) = 1) ∨
     (∃ u v : ℂ, u ^ (2 ^ a * m) = 1 ∧ v ^ (2 ^ a * m) = 1 ∧
        borderEvenX (seqSum (fun j => u * B j)) (seqSum (fun j => v * A j)) ^ (2 ^ a * m) = 1 ∧
        borderEvenY (seqSum (fun j => u * B j)) (seqSum (fun j => v * A j)) ^ (2 ^ a * m) = 1)) ∧
    (∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
      IsButsonHadamard (2 ^ a * m) (2 * ℓ + 2) H)

def Claim.butsonHadamard_of_lt_14 : Prop :=
  ∀ {k ℓ : ℕ} [NeZero ℓ], 2 ≤ k → k < 14 →
    2 ≤ ℓ → ∀ {A B : ZMod ℓ → ℂ}, IsKaryLegendrePair k A B →
    (Odd k → ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
      IsButsonHadamard (2 * k) (2 * ℓ + 2) H) ∧
    (Even k → ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
      IsButsonHadamard k (2 * ℓ + 2) H)

def Claim.norm_2_barrier_witnesses : Prop :=
  (∃ β ∈ cycloRing 14, β * star β = 2) ∧
  (∃ β ∈ cycloRing 15, β * star β = 2) ∧
  (∃ β ∈ cycloRing 28, β * star β = 2 ∧
    ∀ (n : ℕ) (w : ℂ), 0 < n → w ^ n = 1 → β ≠ (1 + Complex.I) * w) ∧
  (∃ β ∈ cycloRing 60, β * star β = 2 ∧
    ∀ (n : ℕ) (w : ℂ), 0 < n → w ^ n = 1 → β ≠ (1 + Complex.I) * w)

def Claim.oddPrimePowLegendreButson_proved : Prop :=
  OddPrimePowLegendreButson

def Claim.negOneIn2SubgroupLegendreButson_proved : Prop :=
  NegOneIn2SubgroupLegendreButson

end TruthMines.Results.KaryLegendrePairs
