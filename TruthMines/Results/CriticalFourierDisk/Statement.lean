module

public import TruthMines.Core.Analysis.TransportDual.Sliced
public import TruthMines.Results.SlicingSharpness.Statement
public import TruthMines.Core.Analysis.TransportDual.Fourier.Basic
public import TruthMines.Results.FourierCritical.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Statement: Critical transport on the ball from Fourier distance

Specification for `upper` and `lower`, along with shared `realize`, `tail`, and `TailSquare`.
-/

@[expose] public section

open Finset MeasureTheory Real

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.Core.Analysis.SlicedTransport

def realize {d : ℕ} (μ : Measure (Disk d)) := μ.map Subtype.val

def tail {X : Type*} [MetricSpace X] [MeasurableSpace X] (γ : Measure (X × X))
    (p r : ℝ) := r^p * γ.real {z | r ≤ dist z.1 z.2}

def TailSquare {X : Type*} [MetricSpace X] [MeasurableSpace X] (γ : Measure (X × X))
    (p K : ℝ) : Prop :=
  ∀ t : ℕ → ℝ, (∀ j, 0 < t j) → (∀ j, 2*t (j+1) ≤ t j) → ∀ N : ℕ,
    (∑ j ∈ range (N+1), tail γ p (t j) ^ 2) ≤ K^2

end TruthMines.CriticalFourierDisk

namespace TruthMines.Results.CriticalFourierDisk

open MeasureTheory Real TruthMines.Core.Analysis.SlicedTransport TruthMines.SlicingSharpness
open TruthMines.Core.Analysis.FourierTransport TruthMines.FourierCritical TruthMines.CriticalFourierDisk

def Claim.upper : Prop :=
  ∀ (d : ℕ) [NeZero d] {h : ℝ}, 0 < h → 1 < h + loss d →
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
    ∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (D : ℝ),
      Inside μ 1 → Inside ν 1 → Angular μ ν h D →
      ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧
        TailSquare γ (h + loss d) (K*D) ∧ Integrable (fun z => dist z.1 z.2 ^ (h + loss d)) γ ∧
        (0 < D → 1 ≤ depth D →
          (∫ z, dist z.1 z.2 ^ (h + loss d) ∂γ) ≤ C * D * √(depth D))

def Claim.lower : Prop :=
  ∀ (d : ℕ) [NeZero d] {h : ℝ}, 0 < h → 1 < h + loss d →
    ∃ B a c : ℝ, 1 ≤ B ∧ 0 < a ∧ 0 < c ∧
    ∀ D : ℝ, 0 < D → B ≤ depth D →
    ∃ (μ ν : Measure (Space d)) (N : ℕ) (v : ℕ → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Inside μ 1 ∧ Inside ν 1 ∧ Uniform μ ν h D ∧
      depth D / B ≤ N ∧ (N:ℝ) ≤ depth D ∧ (∀ i, 0 < v i) ∧ (∀ i, 2*v i ≤ v (i+1)) ∧
      ∀ γ : Measure (Space d × Space d), IsProbabilityMeasure γ → γ.fst = μ → γ.snd = ν →
        (∀ i < N, a * D / √N ≤ tail γ (h + loss d) (v i)) ∧
        Integrable (fun z => dist z.1 z.2 ^ (h + loss d)) γ ∧
        c * D * √(depth D) ≤ ∫ z, dist z.1 z.2 ^ (h + loss d) ∂γ

end TruthMines.Results.CriticalFourierDisk
