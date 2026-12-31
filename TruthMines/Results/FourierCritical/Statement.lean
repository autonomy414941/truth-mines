module

public import TruthMines.Core.Analysis.TransportDual.Sliced
public import TruthMines.Core.Analysis.TransportDual.UnboundedSliced
public import TruthMines.Core.Analysis.TransportDual.PowerTailScaling
public import TruthMines.Results.SlicingSharpness.Statement
public import TruthMines.Core.Analysis.TransportDual.Fourier.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statement: Sharp critical transport from Fourier distance

Specification for `upper` and `lower`, along with shared `depth`, `rate`,
`Regime`, and `Available` definitions.
-/

@[expose] public section

open MeasureTheory Real

noncomputable section

namespace TruthMines.FourierCritical

open TruthMines.Core.Analysis.SlicedTransport

/-- Number of visible logarithmic scales. -/
def depth (D : ℝ) := log (1/D)

/-- The order s transport cost, before taking its s-th root. -/
def rate (m q D B : ℝ) :=
  B^(1-Scaling.weight m q) * (D * depth D)^Scaling.weight m q

structure Regime (D B : ℝ) : Prop where
  pos : 0 < D
  one : 1 ≤ B
  cap : B ≤ depth D

/-- At the largest value of B only a tail bound is needed. -/
structure Available {d : ℕ} (μ : Measure (Space d)) (q D B : ℝ) : Prop where
  tail : Tails μ q 1
  bound : B = depth D ∨ (Integrable (fun x => ‖x‖^q) μ ∧ ∫ x, ‖x‖^q ∂μ ≤ B)

end TruthMines.FourierCritical

namespace TruthMines.Results.FourierCritical

open MeasureTheory TruthMines.Core.Analysis.SlicedTransport
open TruthMines.SlicingSharpness TruthMines.Core.Analysis.FourierTransport TruthMines.FourierCritical

def Claim.upper : Prop :=
  ∀ {p q : ℝ} (d : ℕ) [NeZero d], 1 ≤ p → p < q →
    let s := Scaling.point p (loss d) q
    ∃ C : ℝ, 0 < C ∧
    ∀ {D B : ℝ}, Regime D B →
    ∀ {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    Available μ q D B → Available ν q D B → Angular μ ν p D →
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Integrable (fun z => dist z.1 z.2 ^ s) η ∧
      ∫ z, dist z.1 z.2 ^ s ∂η ≤ C * rate (loss d) q D B

def Claim.lower : Prop :=
  ∀ {p q : ℝ} (d : ℕ) [NeZero d], 1 ≤ p → p < q →
    let s := Scaling.point p (loss d) q
    ∃ c : ℝ, 0 < c ∧
    ∀ {D B : ℝ}, Regime D B → 4*q ≤ depth D →
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∃ R, Inside μ R ∧ Inside ν R) ∧ Tails μ q 1 ∧ Tails ν q 1 ∧
      (Integrable (fun x => ‖x‖^q) μ ∧ ∫ x, ‖x‖^q ∂μ ≤ B) ∧
      (Integrable (fun x => ‖x‖^q) ν ∧ ∫ x, ‖x‖^q ∂ν ≤ B) ∧
      Uniform μ ν p D ∧
      ∀ γ : Measure (Space d × Space d), IsProbabilityMeasure γ → γ.fst = μ → γ.snd = ν →
        Integrable (fun z => dist z.1 z.2 ^ s) γ ∧
        c * rate (loss d) q D B ≤ ∫ z, dist z.1 z.2 ^ s ∂γ

end TruthMines.Results.FourierCritical
