module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Statements for Uniform Bounded Length in Cantor's Integral Series Theorem

Declares `Claim.uniform_cantor`, strengthening Cantor's rationality theorem
for bounded-characteristic integral power series to a uniform bound on the
total coefficient length of an integer polynomial presentation.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UniformCantor

open Finset PowerSeries

/-- Total coefficient `ℓ₁` length of an integer polynomial. -/
def length (P : Polynomial ℤ) : ℕ := ∑ i ∈ P.support, (P.coeff i).natAbs

/-- **Uniform form of Cantor's bounded characteristic theorem.**
An integral power series written as a quotient of two complex series of
bounded square norm, with denominator normalized at zero, is a quotient
of integer polynomials of uniformly bounded total coefficient length.
The degrees and common factors of `U` and `V` are unrestricted. -/
def Claim.uniform_cantor : Prop :=
  ∀ (B : ℝ),
    ∃ K : ℕ, ∀ (F : PowerSeries ℤ) (G H : PowerSeries ℂ), constantCoeff H = 1 →
      PowerSeries.map (Int.castRingHom ℂ) F * H = G →
      (∀ N, ∑ i ∈ range N, (‖coeff i G‖ ^ 2 + ‖coeff i H‖ ^ 2) ≤ B) →
      ∃ U V : Polynomial ℤ, V ≠ 0 ∧ length U + length V ≤ K ∧
        (U : PowerSeries ℤ) = ↑V * F

end TruthMines.Results.UniformCantor
