module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Statements for Translative Cross-Polytope Packing and Exceptional `abc` Triples

States the uniform translative cross-polytope packing density upper bound (`0.696^n`),
the finite box packing bound (`0.69598^n`), and the resulting infinitely many exceptional
`abc` triples with logarithmic saving approaching `4 * √(exp 0.89510 / 0.85172) > 6.7807`.
-/

@[expose] public noncomputable section

open Finset MeasureTheory Real UniqueFactorizationMonoid

namespace TruthMines.Results.CrossPolytopePacking

/-! ## Claims -/

/-- Uniform upper bound on the fraction covered by any packing of
translates of the unit ℓ¹ ball, in every sufficiently large cube. -/
def Claim.cross_polytope_density : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ L : ℝ, 70000 ≤ L →
    ∀ o : Fin n → ℝ, ∀ C : Set (Fin n → ℝ),
    (∀ p ∈ C, ∀ q ∈ C, p ≠ q → 2 ≤ ∑ i, |p i - q i|) →
    let Q := Set.Icc o (fun i => o i + L)
    volume (Q ∩ ⋃ p ∈ C, {x : Fin n → ℝ | ∑ i, |x i - p i| ≤ 1}) ≤
      ENNReal.ofReal (0.696^n) * volume Q

/-- The box estimate is uniform down to side lengths of order 1/n. -/
def Claim.cross_polytope_packing : Prop :=
  ∃ (N : ℕ) (D : ℝ), 0 < N ∧ 0 < D ∧
    ∀ n : ℕ, N ≤ n → ∀ L : ℝ, D ≤ n*L →
    ∀ C : Finset (Fin n → ℝ), (∀ p ∈ C, ∀ i, 0 ≤ p i ∧ p i ≤ L) →
      (∀ p ∈ C, ∀ q ∈ C, p ≠ q → 2 ≤ ∑ i, |p i - q i|) →
      (#C : ℝ) * (2^n / n.factorial) ≤ (0.69598*L)^n

/-- Arbitrarily large logarithmic heights with a saving approaching the
constant 4 √(exp(0.89510) / 0.85172). -/
def Claim.exceptional_log : Prop :=
  ∀ {κ : ℝ}, 0 < κ → κ^2 * 0.85172 < 16 * exp 0.89510 → ∀ (A : ℝ),
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
      A < log c ∧ 2 ≤ log (log c) ∧
      log (radical (a * b * c) : ℕ) + κ * √(log c) / log (log c) < log c

/-- Infinitely many distinct heights attain each constant in the stated range. -/
def Claim.infinitely_many_exceptional : Prop :=
  ∀ {κ : ℝ}, 0 < κ → κ^2 * 0.85172 < 16 * exp 0.89510 →
    Set.Infinite {c : ℕ | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
      (radical (a * b * c) : ℕ) * exp (κ * √(log c) / log (log c)) < (c : ℝ)}

/-- A numerical specialization above 6.78. -/
def Claim.infinitely_many_exceptional_67807 : Prop :=
  Set.Infinite {c : ℕ | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
    (radical (a * b * c) : ℕ) * exp (6.7807 * √(log c) / log (log c)) < (c : ℝ)}

end TruthMines.Results.CrossPolytopePacking
