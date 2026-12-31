module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.EulerHalfDisk
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2TracePolynomials

/-!
# A zero-free interval for fourfold products

Theorem 3 of the accompanying paper. Use the local variable
w = 200 (s - 1) after moving the height to the unitary twist. The
functions include the factors w^r that clear poles. The label type is
arbitrary. In the automorphic application it indexes all powers of
unramified prime ideals and the weights are the common positive factors
in their logarithmic derivatives. The four inputs are squared absolute
values of two-dimensional traces, z the real part of the tensor trace.

For comparison see Thorner, arXiv:2608.12257v1, (1.4)–(1.5), and
Thorner–Zhao, arXiv:2601.04189v1, Theorem 1.3.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.Fourfold

open Metric

variable {ι : Type}

export TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk (Regular Represents Companion)
export TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace (adj fourth doubled)

/-- The standard factors and Rankin products for separate fourth powers.
All products of traces are pointwise. -/
def Separate (L : ℝ) (m : ℝ → ι → ℝ) (x : Fin 4 → ι → ℝ) : Prop :=
  (∀ i, Companion L m (fourth (x i)) 0) ∧
  (∀ i k, Companion L m (adj (x i) * fourth (x k)) 0) ∧
  (∀ i k, i < k → Companion L m (fourth (x i) * fourth (x k)) 0) ∧
  ∀ i, Companion L m (fourth (x i) * fourth (x i)) 1

/-- A coincident pair, labeled 0 and 1. The last trace represents the
quotient of the adjoint times the fourth power by the fourth power. -/
def Coincident (L : ℝ) (m : ℝ → ι → ℝ) (x : Fin 4 → ι → ℝ) : Prop :=
  fourth (x 0) = fourth (x 1) ∧
  fourth (doubled (x 0)) = fourth (doubled (x 1)) ∧
  ∀ i : Fin 4, i ≤ 1 →
    Companion L m (fourth (x i) * fourth (x i)) 1 ∧
    Companion L m ((adj (x i) - 1) * fourth (x i)) 0

/-- The tensor trace may be complex before taking its real part.
Only the resulting pointwise inequality is used. -/
def System (L : ℝ) (m : ℝ → ι → ℝ) (x : Fin 4 → ι → ℝ)
    (z : ι → ℝ) (f : ℂ → ℂ) : Prop :=
  (∀ u : ℝ, 0 < u → u ≤ 1 → ∀ j, 0 ≤ m u j) ∧
  (∀ i j, 0 ≤ x i j) ∧
  (∀ j, z j ^ 2 ≤ x 0 j * x 1 j * x 2 j * x 3 j) ∧
  Represents L m z 0 f ∧
  Companion L m 1 1 ∧
  (∀ i, Companion L m (adj (x i)) 0) ∧
  (∀ i k, i < k → Companion L m (adj (x i) * adj (x k)) 0) ∧
  (Separate L m x ∨ Coincident L m x)

/-- An explicit interval without even one exceptional real zero. -/
def Claim.fourfold : Prop :=
  ∀ {ι : Type} {L : ℝ} {m : ℝ → ι → ℝ} {x : Fin 4 → ι → ℝ}
    {z : ι → ℝ} {f : ℂ → ℂ}, 1 ≤ L → System L m x z f →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 / (10^14 * L) → f (-(h : ℂ)) ≠ 0

end TruthMines.Results.Fourfold
