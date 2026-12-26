module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Statement for Dimension-Free Neumann Counting Bound

States the variational Neumann counting lower bound of one quarter of the Weyl term
for every finite-volume measurable set in `ℝ^d` (`d ≥ 1`) and every energy `Λ > 0`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric
open scoped Real ContDiff

namespace TruthMines.Results.NeumannCount

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def ballMass (d : ℕ) (R : ℝ) := volume.real (ball (0 : Space d) R)

/-! ## Claims -/

/-- Every integer strictly below one quarter of the Weyl term admits one more
smooth trial state. Every nonzero coefficient vector yields positive squared
mass and Dirichlet energy strictly below `Λ` times that mass. Thus the restrictions
are independent even modulo almost-everywhere equality. -/
def Claim.neumann_quarter : Prop :=
  ∀ {d k : ℕ} [NeZero d] {Ω : Set (Space d)},
    MeasurableSet Ω → volume Ω ≠ ⊤ → ∀ {Λ : ℝ}, 0 < Λ →
    (k : ℝ) < volume.real Ω * volume.real (ball (0 : Space d) 1) *
        (Real.sqrt Λ / (2*π))^d / 4 →
    ∃ f : Fin (k+1) → Space d → ℂ, (∀ i, ContDiff ℝ ∞ (f i)) ∧
      ∀ c : Fin (k+1) → ℂ, c ≠ 0 →
        let u := fun x => ∑ i, c i * f i x
        IntegrableOn (fun x => ‖u x‖^2) Ω ∧
        (∀ j : Fin d, IntegrableOn
          (fun x => ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖^2) Ω) ∧
        0 < (∫ x in Ω, ‖u x‖^2) ∧
        (∫ x in Ω, ∑ j : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖^2) <
          Λ * ∫ x in Ω, ‖u x‖^2

end TruthMines.Results.NeumannCount
