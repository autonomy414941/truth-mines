-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Include Geometry.Slope.TangentSlopeCriterion and Geometry.Slope.TangentTensorCriterion.
module

public import TruthMines.Core.NumberTheory.Vojta.Geometry.Slope.AdelicMetric
public import TruthMines.Core.NumberTheory.Vojta.Geometry.LogDifferential.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Jacobian control on GloballyValuedFields

The arithmetic ultralimit will satisfy `GloballyValuedField.LogJac`. Roughly this says that
on finite-type purely transcendental subfields, the determinant heights of tuples of
differentials dlog y (with an independent chart at each place)
are bounded above by the corresponding reduced boundary counts.
In this GloballyValuedField normalization these counts are integrals of a step weight τ,
zero e.g. in the Archimedean region in the intended application.
-/

@[expose] public section
noncomputable section

open MeasureTheory Module

namespace TruthMines.Core.NumberTheory.Vojta.Geometry.GloballyValuedField

variable {K V : Type} [Field K] [MeasurableSpace V]

/-- Primitive step data for counting costs. τ = 0 also signals no charge. -/
structure Steps (G : GloballyValuedField K V) (τ : V → ℝ) : Prop where
  meas : AEMeasurable τ G.μ
  nonneg : ∀ᵐ v ∂G.μ, 0 ≤ τ v
  discrete : ∀ᵐ v ∂G.μ, ∀ x : K, Real.log (G.abs v x) ≤ 0 ∨ τ v ≤ Real.log (G.abs v x)

def logJacAt (G : GloballyValuedField K V) (τ : V → ℝ)
    {k : Type} [Field k] [Algebra k K] {E : IntermediateField k K}
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι E Ω[E⁄k])
    (y : ι → E) (v : V) : ℝ :=
  Real.log (G.abs v (b.det (fun i => dlog k (y i)) : K)) -
    if (∀ i, G.abs v (y i : K) = 1) then 0 else τ v

/-- Archimedean-free GloballyValuedField Jacobian inequality after dividing by a scale. -/
def LogJac (G : GloballyValuedField K V) (k : Type) [Field k] [Algebra k K] (τ : V → ℝ) : Prop :=
  ∀ (E : IntermediateField k K) (ι : Type) [Fintype ι] [DecidableEq ι]
    (x : ι → E),
    AlgebraicIndependent k x →
    IntermediateField.adjoin k (Set.range x) = ⊤ →
    ∀ (b : Basis ι E Ω[E⁄k]) (α : Type) [Fintype α] [Nonempty α]
    (y : α → ι → E),
    (∀ a i, y a i ≠ 0) →
    (∀ a, b.det (fun i => dlog k (y a i)) ≠ 0) →
    ∫ v, (⨆ a, G.logJacAt τ b (y a) v) ∂G.μ ≤ 0

end TruthMines.Core.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end

/-!
# Tangent slopes on a product-formula field

Transfer from LogJac to (co)tangent slopes via the first-integrals argument.
-/

@[expose] public section

open MeasureTheory Module

namespace TruthMines.Core.NumberTheory.Vojta.Geometry

/-- From LogJac transfer to the slope bound on the tangent space
(with the unit-dlog refinement at places with a counting step). -/
def TangentBound : Prop :=
  ∀ (K V k : Type) [Field k] [CharZero k] [Field K] [Countable K] [Algebra k K]
    [MeasurableSpace V] [FiniteDimensional K (Derivation k K K)]
    (G : GloballyValuedField K V) (τ : V → ℝ),
    (∀ᵐ v ∂G.μ, ∀ x : k, G.abs v (algebraMap k K x) ≤ 1) →
    G.Steps τ →
    G.LogJac k τ →
    ∃ m : AdelicMetric G (Derivation k K K), m.Good ∧ m.MinGE 0 ∧
      ∀ᵐ v ∂G.μ, (∀ D, D ≠ 0 → ∀ c : ℝ, 1 < c →
        ∃ a, m v D ≤ G.abs v a ∧ G.abs v a < c * m v D) ∧
        ∀ D c, m v D ≤ c ↔ ∀ x : K, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (D x / x) ≤ c

end TruthMines.Core.NumberTheory.Vojta.Geometry
end

/-!
# Tangent tensor bound

Final output of the slope-transfer stage in the proof of A. Applied to a
limit GloballyValuedField built from arithmetic data. For the analytic and algebraic arguments
this is a convenient concrete formulation auxiliary-free: for the explicitly
given tangent unit balls we control all multilinear forms.
-/

open MeasureTheory
namespace TruthMines.Core.NumberTheory.Vojta.Geometry

@[expose] public def TensorBound : Prop :=
  ∀ (K V k : Type) [Field k] [CharZero k] [Field K] [Countable K] [Algebra k K]
    [MeasurableSpace V] [FiniteDimensional K (Derivation k K K)]
    (G : GloballyValuedField K V) (τ : V → ℝ),
    (∀ᵐ v ∂G.μ, ∀ x : k, G.abs v (algebraMap k K x) ≤ 1) →
    G.Steps τ →
    G.LogJac k τ →
    ∀ (ι : Type) [Fintype ι] (t : MultilinearMap K (fun _ : ι ↦ Derivation k K K) K), t ≠ 0 →
    ∀ (g : V → ℝ), Integrable g G.μ →
    (∀ᵐ v ∂G.μ, ∀ d : ι → Derivation k K K,
      (∀ i x, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (d i x / x) ≤ 1) →
      G.abs v (t d) ≤ Real.exp (g v)) →
    0 ≤ ∫ v, g v ∂G.μ

end TruthMines.Core.NumberTheory.Vojta.Geometry
