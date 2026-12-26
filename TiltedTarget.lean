module
public import TruthMines.VacuumShrinkingEndContinuation.RankedBianchi

/-!
Research target only. This file imports legacy geometry for comparison and is not a
submission module. No endpoint or field-equation estimate is postulated as an axiom.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Matrix Set
open scoped ContDiff Topology
open TruthMines.VacuumShrinkingEndContinuation

namespace TiltedTarget

/-- Time argument is remaining time. Integrability on every truncated interval
precludes the default value of a nonintegrable Bochner integral. -/
def SplitBudget (R ε : ℝ) (f b : ℝ → ℝ) : Prop :=
  Measurable f ∧ Measurable b ∧
  (∀ τ ∈ Ioc 0 R, 0 ≤ f τ ∧ 0 ≤ b τ) ∧
  IntegrableOn b (Ioc 0 R) ∧
  (∀ r ∈ Ioo 0 R, IntegrableOn (fun τ => τ * (f τ)^2) (Ioc r R)) ∧
  ∃ θ : ℝ, θ < ε^2 ∧ ∃ r₀ ∈ Ioc 0 R, ∀ r ∈ Ioo 0 r₀,
    (∫ τ in r..R, τ * (f τ)^2) ≤ θ * Real.log (R/r)

/-- No normality, Frobenius or PDE condition on the observer. -/
def Observer (g : Sym2Field4) (R Λ : ℝ) (U : SpacetimePt4 → Fin 4 → ℝ) : Prop :=
  (∃ Ω : Set SpacetimePt4, IsOpen Ω ∧ shrinkingCone4 R ⊆ Ω ∧
    ContDiffOn ℝ (⊤ : ℕ∞) U Ω ∧ ∀ q ∈ Ω, dotProduct (U q) ((g q).mulVec (U q)) = -1) ∧
  ∀ q ∈ shrinkingCone4 R,
    1 ≤ -dotProduct (U q) (admObserverCovec4 g q) ∧
    -dotProduct (U q) (admObserverCovec4 g q) ≤ Λ

/-- Statement of the proposed theorem. The final neighborhood is in the original M. -/
def target.{u} : Prop :=
  ∀ Λ : ℝ, 2 ≤ Λ → ∃ ε : ℝ, 0 < ε ∧
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M] (dev : VacuumDevelopment4 M),
      IsMaximalVacuumDevelopment4 dev →
      ∀ (R : ℝ), 0 < R → ∀ Φ : SpacetimePt4 → M,
      Nonempty (ShrinkingVacuumEndWindow4 dev R Λ Φ) →
      ∀ (U : SpacetimePt4 → Fin 4 → ℝ) (f b : ℝ → ℝ),
      Observer (dev.pullbackMetric Φ) R Λ U →
      SplitBudget R ε f b →
      (∀ q ∈ shrinkingCone4 R, unitObserverDeformationNorm4 (dev.pullbackMetric Φ) U q
        ≤ f (-q 0) + b (-q 0)) →
      ∃ p : M, ∀ O ∈ nhds p, ∃ a : ℝ, 0 < a ∧
        ∀ q ∈ shrinkingCone4 R, -a < q 0 → Φ q ∈ O

end TiltedTarget
end
