module

public import TruthMines.Core.Analysis.TransportDual.UnboundedSliced
public import TruthMines.Core.Analysis.TransportDual.PowerTailScaling
public import TruthMines.Results.WeakSlicing.Statement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statement: Inverse sliced transport under polynomial tails

Specification for `endpoint` and `first_moment`. Shared weak tails,
scaling and sliced first distances are imported from Core.
-/

@[expose] public section

open TruthMines.Core.MeasureTheory.WeakMoment

open Set Metric MeasureTheory Real
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.WeakSlicing

def localConstant := 72 * inflation * rateConstant^4

def globalConstant := 8 * localConstant

def optimum (m : ℕ) (q M S : ℝ) := (M/(64^(m+1)*S)) ^ (q-1)⁻¹

def absolute := 64 * globalConstant

def budget (m : ℕ) (q M S : ℝ) :=
  absolute ^ critical m q * lossFactor q * M^(1-mix m q) * S^mix m q

def exponent (m : ℕ) (q p : ℝ) :=
  min (p/(m+1 : ℝ)) ((q-p)/(q-1))

def powerConstant (m : ℕ) (q p : ℝ) :=
  Scaling.momentFactor (critical m q) (absolute ^ critical m q * lossFactor q) q p

def pricePower (m : ℕ) (q p M S : ℝ) :=
  powerConstant m q p * M^((p - exponent m q p)/q) * S^exponent m q p

end TruthMines.MomentSlicing

namespace TruthMines.Results.MomentSlicing

open MeasureTheory TruthMines.Core.Analysis.SlicedTransport TruthMines.MomentSlicing

def Claim.endpoint : Prop :=
  ∀ {d m : ℕ} [NeZero d] {V : Submodule ℝ (Space d)}
    {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q M : ℝ},
    0 < m → m < d → Module.finrank ℝ V = m → 1 < q →
    Tails μ q M → Tails ν q M →
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Weak η (fun z => dist z.1 z.2) (critical m q) (budget m q M (average μ ν V)) ∧
      ∀ p : ℝ, 0 < p → p < q → p ≠ critical m q →
        Integrable (fun z => dist z.1 z.2 ^ p) η ∧
        ∫ z, dist z.1 z.2 ^ p ∂η ≤ pricePower m q p M (average μ ν V)

def Claim.first_moment : Prop :=
  ∀ {d m : ℕ} [NeZero d] {V : Submodule ℝ (Space d)}
    {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q M : ℝ},
    0 < m → m < d → Module.finrank ℝ V = m → 1 < q →
    Integrable (fun x : Space d => ‖x‖^q) μ → Integrable (fun x : Space d => ‖x‖^q) ν →
    ∫ x, ‖x‖^q ∂μ ≤ M → ∫ x, ‖x‖^q ∂ν ≤ M →
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Integrable (fun z => dist z.1 z.2) η ∧
      ∫ z, dist z.1 z.2 ∂η ≤ powerConstant m q 1 * M^((m:ℝ)/(q*(m+1))) *
        (average μ ν V)^(1/(m+1:ℝ))

end TruthMines.Results.MomentSlicing
