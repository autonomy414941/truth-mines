module

public import TruthMines.Core.Analysis.TransportDual.Sliced
public import TruthMines.Core.Analysis.TransportDual.BoundedSupport
public import TruthMines.Core.Analysis.TransportDual.Fourier.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import TruthMines.Core.Analysis.TransportDual.DyadicWeights

/-!
# Statement: The sharp effect of moment weights on recovery from Fourier distance

Specification for `upper` and `lower`, along with shared `Profile` and `modulus` definitions.
-/

@[expose] public section

open Finset MeasureTheory Real
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.Core.Analysis.SlicedTransport

/-- The weight only enters for radii at least one. -/
structure Profile where
  w : ℝ → ℝ
  mono : Monotone w
  one : w 1 = 1

namespace Profile

variable (W : Profile)

def atLevel (i : ℕ) := W.w (radius i)

def cost {d : ℕ} (p : ℝ) (x : Space d) := ‖x‖^p * W.w (max 1 ‖x‖)

def Fits {d : ℕ} (p : ℝ) (μ : Measure (Space d)) : Prop :=
  Integrable (W.cost p) μ ∧ ∫ x, W.cost p x ∂μ ≤ 1

/-- Accumulated contribution of the first N annuli. Here u will be d/(2p). -/
def partialSum (u : ℝ) (N : ℕ) := ∑ i ∈ range N, W.atLevel i ^ (-u)

def score (u D : ℝ) (n : ℕ) :=
  min (1 / W.atLevel n) ((D * W.partialSum u (n+1)) ^ (1+u)⁻¹)

def modulus (u D : ℝ) := ⨆ n, W.score u D n

end Profile

end TruthMines.WeightedFourier

namespace TruthMines.Results.WeightedFourier

open MeasureTheory TruthMines.Core.Analysis.SlicedTransport
open TruthMines.Core.Analysis.FourierTransport TruthMines.WeightedFourier

def Claim.upper : Prop :=
  ∀ {p : ℝ} (d : ℕ) [NeZero d], 1 ≤ p →
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Profile) {D : ℝ}, 0 < D →
    ∀ {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      W.Fits p μ → W.Fits p ν → Angular μ ν p D →
      ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
        Integrable (fun z => dist z.1 z.2 ^ p) η ∧
        ∫ z, dist z.1 z.2 ^ p ∂η ≤ C * W.modulus (loss d / p) D

def Claim.lower : Prop :=
  ∀ {p : ℝ} (d : ℕ) [NeZero d], 1 ≤ p →
    ∃ c : ℝ, 0 < c ∧ ∀ (W : Profile) {D : ℝ}, 0 < D →
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∃ R : ℝ, Inside μ R ∧ Inside ν R) ∧ W.Fits p μ ∧ W.Fits p ν ∧ Uniform μ ν p D ∧
      ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η → η.fst = μ → η.snd = ν →
        Integrable (fun z => dist z.1 z.2 ^ p) η ∧
        c * W.modulus (loss d / p) D ≤ ∫ z, dist z.1 z.2 ^ p ∂η

end TruthMines.Results.WeightedFourier
