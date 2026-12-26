module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Rows of the simultaneous prime interpolation problem -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

/-- The indexing set can be infinite. The size parameter q is the logarithm
of a conductor. Exponential summability in q follows from any polynomial
count by conductor. The distinguished row is denoted by key. -/
structure Rows (ι : Type) where
  dual : ι → ι
  key : ι
  q : ι → ℝ
  sign : ι → ℂ
  β : ℝ
  symm : Function.Involutive dual
  fixed : dual key = key
  q_dual : ∀ i, q (dual i) = q i
  q_key : q key = 0
  q_nonneg : ∀ i, 0 ≤ q i
  sign_unit : ∀ i, ‖sign i‖ = 1
  sign_dual : ∀ i, sign (dual i) = conj (sign i)
  exponent : 1 ≤ β
  count : Summable (fun i => (1 + q i) * Real.exp (-β * q i))

variable {ι : Type}

/-- Weight for the regular part of the logarithm. L is a logarithmic
scale, so the second term in the kernel bound can be absorbed by L. -/
def Rows.height (D : Rows ι) (L : ℝ) (i : ι) (t : ℝ) : ℝ :=
  L + D.q i + Real.log (1 + |t|)

/-- Size of a boundary input at a row and ordinate. -/
def Rows.decay (D : Rows ι) (i : ι) (t : ℝ) : ℝ :=
  Real.exp (-D.β * D.q i) / (1 + |t|)^2

/-- A constant determined by the row count, before choosing the local
polynomials or the large archimedean parameter. -/
def Rows.mass (D : Rows ι) : ℝ :=
  1 + ∑' i, ∫ t : ℝ, D.height 1 i t * D.decay i t

/-- The size parameter for regular parts. Here C is the coefficient
of logarithmic growth of the prime correlations. -/
def Rows.budget (D : Rows ι) (C : ℝ) : ℝ :=
  10000 * C * D.mass

/-- The lower bound on the slope is independent of the size and
Lipschitz constants of the local perturbations. -/
def Rows.slope (D : Rows ι) (A : ℝ) : ℝ :=
  10^7 * (A + D.β + 1)

/-- Archimedean data given by analytic logarithms in the variable
z = s - 1/2. The half-plane is larger than the working closed strip
of half-width 1/8. -/
def Rows.Arch (D : Rows ι) (L A : ℝ) (g : ι → ℂ → ℂ) : Prop :=
  (∀ i z, -(3/20 : ℝ) < z.re → DifferentiableAt ℂ (g i) z) ∧
  (∀ i z, -(3/20 : ℝ) < z.re → g (D.dual i) (conj z) = conj (g i z)) ∧
  (∀ i z, |z.re| ≤ 1/8 → D.slope A * D.height L i z.im ≤ (deriv (g i) z).re)

/-- The exact divisor in the continuation. Set move to false to require
all zeros on the line, or true for the specified real pair. -/
def Rows.Reflected (D : Rows ι) (move : Bool) (a : ℝ) (Y : ι → ℂ → ℂ) : Prop :=
  (∀ i, Differentiable ℂ (Y i)) ∧
  (∀ i z, Y i z = D.sign i * Y (D.dual i) (-z)) ∧
  (∀ i z, Y i z = 0 → deriv (Y i) z ≠ 0) ∧
  (∀ i z, z.re ≠ 0 →
    (Y i z = 0 ↔ move = true ∧ i = D.key ∧ (z = (a : ℂ) ∨ z = -(a : ℂ))))

end TruthMines.Results.PositiveTwists
