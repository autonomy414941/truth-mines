module

public import TruthMines.Core.NumberTheory.PowerFree.EulerSieve
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statements for Uniform Power-Free Values of Polynomials

Defines `Bounded` and `Admissible` and declares the six headline claims:

* `Claim.squarefree_progressions`
* `Claim.power_distribution`
* `Claim.power_free`
* `Claim.density_lower`
* `Claim.first_power_free`
* `Claim.squarefree_values`
-/

@[expose] public section

open Real Finset Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical

noncomputable section

namespace UniformSquarefree

def Bounded (f : ℤ[X]) (H : ℝ) : Prop :=
  ∀ j : ℕ, ((f.coeff j).natAbs : ℝ) ≤ H

def Admissible (f : ℤ[X]) (k : ℕ) :=
  ∀ p : Nat.Primes, ∃ n : ℕ, ¬p.val^k ∣ value f n

end UniformSquarefree

namespace TruthMines.Results.UniformSquarefree

open _root_.UniformSquarefree

/-- The error is a square root of the number of terms times an arbitrarily
small power of a common upper bound for the start, step and length. -/
def Claim.squarefree_progressions : Prop :=
  ∀ {ε : ℝ}, 0 < ε →
    ∃ B : ℝ, 0 < B ∧ ∀ (a q N : ℕ) (H : ℝ), 0 < q → a.Coprime q → 0 < N →
      (a : ℝ) ≤ H → (q : ℝ) ≤ H → (N : ℝ) ≤ H →
      |(#((range N).filter (fun n => Squarefree (a + q*n))) : ℝ) -
        N * (∏' p : Nat.Primes, if p.val ∣ q then (1 : ℝ) else 1 - 1 / (p.val : ℝ)^2)| ≤
        B * (N : ℝ)^(1/2 : ℝ) * H^ε

/-- Absolute discrepancy, with all moduli and all polynomial heights allowed.
The multiplicative constant depends only on the degree bound, k and ε. -/
def Claim.power_distribution : Prop :=
  ∀ (d : ℕ) {k : ℕ}, 2 ≤ k → ∀ {ε : ℝ}, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℤ[X]) (N : ℕ) (H : ℝ), f.natDegree ≤ d →
      (f.map (algebraMap ℤ ℚ)).Separable → Bounded f H → 0 < N → (N : ℝ) ≤ H →
      Summable (discrepancy f k N) ∧
        ∑' m, discrepancy f k N m ≤ C * (N : ℝ)^(1/(k : ℝ)) * H^ε

/-- Uniform error for the Euler product count. No local hypothesis. -/
def Claim.power_free : Prop :=
  ∀ (d : ℕ) {k : ℕ}, 2 ≤ k → ∀ {ε : ℝ}, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℤ[X]) (N : ℕ) (H : ℝ), f.natDegree ≤ d →
      (f.map (algebraMap ℤ ℚ)).Separable → Bounded f H → 0 < N → (N : ℝ) ≤ H →
      |(count f k N : ℝ) - N * density f k| ≤ C * (N : ℝ)^(1/(k : ℝ)) * H^ε

/-- No fixed prime power gives positive density with a subpolynomial reciprocal. -/
def Claim.density_lower : Prop :=
  ∀ (d : ℕ) {k : ℕ}, 2 ≤ k → ∀ {ε : ℝ}, 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∀ (f : ℤ[X]) (H : ℝ), f.natDegree ≤ d →
      (f.map (algebraMap ℤ ℚ)).Separable → Bounded f H → 1 ≤ H → Admissible f k →
      c ≤ H^ε * density f k

/-- The first k-free value occurs at an input subpolynomial in the height.
Admissibility here means that no single p^k divides every value. -/
def Claim.first_power_free : Prop :=
  ∀ (d : ℕ) {k : ℕ}, 2 ≤ k → ∀ {ε : ℝ}, 0 < ε →
    ∃ B : ℝ, 0 < B ∧ ∀ (f : ℤ[X]) (H : ℝ), f.natDegree ≤ d →
      (f.map (algebraMap ℤ ℚ)).Separable → Bounded f H → 1 ≤ H →
      (∀ p : Nat.Primes, ∃ n : ℕ, ¬p.val^k ∣ value f n) →
      ∃ n : ℕ, (n : ℝ) ≤ B * H^ε ∧ Free k (value f n)

/-- Uniform in degree-bounded integral polynomials with the displayed height bound. -/
def Claim.squarefree_values : Prop :=
  ∀ (d : ℕ) {ε : ℝ}, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℤ[X]) (N : ℕ) (H : ℝ), f.natDegree ≤ d →
      (f.map (algebraMap ℤ ℚ)).Separable → Bounded f H → 0 < N → (N : ℝ) ≤ H →
      |(#((range N).filter (fun n : ℕ => Squarefree (f.eval (n : ℤ)))) : ℝ) - N * density f 2| ≤
        C * (N : ℝ)^(1/2 : ℝ) * H^ε

end TruthMines.Results.UniformSquarefree
