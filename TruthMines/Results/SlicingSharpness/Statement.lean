module

public import TruthMines.Core.Analysis.TransportDual.Sliced
public import TruthMines.Core.Analysis.TransportDual.UnboundedSliced
public import TruthMines.Core.Analysis.TransportDual.PowerTailScaling

/-!
# Statement: Critical sliced transport requires a loss under weak moment bounds

Specification for `critical_loss` and shared `Inside` and `radius` definitions.
-/

@[expose] public section

open Set MeasureTheory Real

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.Core.Analysis.SlicedTransport

def Inside {d : ℕ} (P : Measure (Space d)) (B : ℝ) := ∀ᵐ x ∂P, ‖x‖ ≤ B

def radius (i : ℕ) := (2:ℝ)^i

end TruthMines.SlicingSharpness

namespace TruthMines.Results.SlicingSharpness

open Set MeasureTheory Real TruthMines.Core.Analysis.SlicedTransport TruthMines.SlicingSharpness

def Claim.critical_loss : Prop :=
  ∀ {d m : ℕ} [NeZero d] {V : Submodule ℝ (Space d)} {q : ℝ},
    0 < m → m < d → Module.finrank ℝ V = m → 1 < q →
    ∃ M c δ : ℝ, 0 < M ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ S ∈ Ioo (0:ℝ) δ,
      ∃ (μ ν : Measure (Space d)) (R : ℝ),
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Inside μ R ∧ Inside ν R ∧ Tails μ q M ∧ Tails ν q M ∧
        average μ ν V = S ∧
        ∀ γ : Measure (Space d × Space d), IsProbabilityMeasure γ → γ.fst = μ → γ.snd = ν →
          Integrable (fun z => dist z.1 z.2 ^ critical m q) γ ∧
          c * S ^ mix m q * log (1/S) ^ (1 - mix m q) ≤
            ∫ z, dist z.1 z.2 ^ critical m q ∂γ

end TruthMines.Results.SlicingSharpness
