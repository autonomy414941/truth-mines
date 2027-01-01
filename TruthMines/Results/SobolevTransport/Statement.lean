module

public import TruthMines.Core.Analysis.TransportDual.Sliced
public import TruthMines.Core.Analysis.TransportDual.BoundedSupport
public import TruthMines.Core.Analysis.TransportDual.Fourier.Basic
public import TruthMines.Results.WeightedFourier.Statement
public import TruthMines.Core.Analysis.TransportDual.DyadicWeights

/-!
# Statement: Optimal transport from a homogeneous negative Sobolev norm

Specification for `upper` and `lower`, along with shared Sobolev `Energy` and `modulus`.
-/

@[expose] public section

open Finset MeasureTheory Real
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers

noncomputable section

namespace TruthMines.SobolevTransport

open TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.Analysis.FourierTransport

section EnergyDefs

variable {d : ℕ} (μ ν : Measure (Space d))

/-- The characteristic functions are evaluated at 2πξ. The value of the
integrand at zero is set to zero by the real division convention. -/
def density (h : ℝ) (ξ : Space d) :=
  residual μ ν ξ ^ 2 / ‖ξ‖^(2*h+(d:ℝ))

/-- Finite discrepancy of Sobolev order -(h+d/2), bounded by D. -/
structure Energy (h D : ℝ) : Prop where
  nn : 0 ≤ D
  int : Integrable (density μ ν h)
  bound : (∫ ξ, density μ ν h ξ) ≤ D^2

end EnergyDefs

/-- Here b is the transport order minus the Fourier order.
The exponent u is the excess Sobolev order relative to the transport order. -/
def weight (W : WeightedFourier.Profile) (b u : ℝ) (i : ℕ) :=
  radius i ^ b * W.atLevel i ^ (-u)

def squares (W : WeightedFourier.Profile) (b u : ℝ) (N : ℕ) :=
  ∑ i ∈ range N, weight W b u i ^ 2

def score (W : WeightedFourier.Profile) (b u D : ℝ) (n : ℕ) :=
  min (1 / W.atLevel n) ((D^2 * squares W b u (n+1)) ^ (2*(1+u))⁻¹)

def modulus (W : WeightedFourier.Profile) (b u D : ℝ) := ⨆ n, score W b u D n

end TruthMines.SobolevTransport

namespace TruthMines.Results.SobolevTransport

open MeasureTheory TruthMines.Core.Analysis.SlicedTransport
open TruthMines.Core.Analysis.FourierTransport TruthMines.SobolevTransport

def Claim.upper : Prop :=
  ∀ {p h : ℝ} (d : ℕ) [NeZero d], 1 ≤ p → 0 < h → p < h + loss d →
    ∃ C : ℝ, 0 < C ∧ ∀ (W : WeightedFourier.Profile) {D : ℝ}, 0 < D →
    ∀ {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      W.Fits p μ → W.Fits p ν → Energy μ ν h D →
      ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
        Integrable (fun z => dist z.1 z.2 ^ p) η ∧
        ∫ z, dist z.1 z.2 ^ p ∂η ≤ C * modulus W (p-h) ((h+loss d-p)/p) D

def Claim.lower : Prop :=
  ∀ {p h : ℝ} (d : ℕ) [NeZero d], 1 ≤ p → 0 < h → p < h + loss d →
    ∃ c : ℝ, 0 < c ∧ ∀ (W : WeightedFourier.Profile) {D : ℝ}, 0 < D →
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∃ R : ℝ, Inside μ R ∧ Inside ν R) ∧ W.Fits p μ ∧ W.Fits p ν ∧ Energy μ ν h D ∧
      ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η → η.fst = μ → η.snd = ν →
        Integrable (fun z => dist z.1 z.2 ^ p) η ∧
        c * modulus W (p-h) ((h+loss d-p)/p) D ≤ ∫ z, dist z.1 z.2 ^ p ∂η

end TruthMines.Results.SobolevTransport
