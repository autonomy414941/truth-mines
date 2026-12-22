module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation.Existence
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanMeasure

/-!
# Euclidean realization of reflected correlation integrals

Starting with a reflection-positive measure and a strongly continuous
Koopman time action, construct a minimal model with a full cyclic
time-zero slice. Only the reflected correlations are identified.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation

open scoped NNReal Topology

open MeasureTheory

universe u

/-- Realize all original shifted reflection integrals simultaneously as
ambient matrix coefficients in the minimal dilation. The new time-zero
slice is the full physical Hilbert space of the original measure. -/
theorem measure_realization {X : Type u} [MeasurableSpace X] {μ : Measure X}
    {D : ReflectionPositiveMeasure μ} (A : D.TimeAction) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (M : Realization A.flow.timeTransfer E),
      ∀ (s t : ℝ) (v w : D.positive),
        inner ℂ (M.vector s (D.space.q v)) (M.vector t (D.space.q w)) =
          ∫ x, star (v.val (D.reflection x)) * w.val (A.shift (nndist s t) x) ∂μ := by
  obtain ⟨h₀, hadd, hT, hc⟩ := A.flow.semigroup_quantization
  have h : HermitianFlow A.flow.timeTransfer :=
    ⟨h₀, hadd, fun t => (hT t).2.1, fun t => (A.flow.forward t).norm_transfer_apply_le, hc⟩
  obtain ⟨E, i, j, k, ⟨M⟩⟩ := exists_realization h
  refine ⟨E, i, j, k, M, ?_⟩
  intro s t v w
  rw [M.gram, A.shifted_correlator]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation
