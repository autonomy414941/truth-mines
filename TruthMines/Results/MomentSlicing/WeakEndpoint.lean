module

public import TruthMines.Results.MomentSlicing.Optimization

/-!
# A dimension-free tail estimate on unbounded Euclidean space
-/

@[expose] public section

open TruthMines.Core.MeasureTheory.WeakMoment

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

variable {d m : ℕ} [NeZero d] {V : Submodule ℝ (Space d)}
  {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q M : ℝ}

/-- The coefficient and the coupling are independent of the distance threshold. -/
theorem weak_endpoint (hm : 0 < m) (hd : m < d) (hv : Module.finrank ℝ V = m)
    (hq : 1 < q) (hμ : Tails μ q M) (hν : Tails ν q M) :
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Weak η (fun z => dist z.1 z.2) (critical m q) (budget m q M (average μ ν V)) := by
  rcases (Weak.nonneg hμ).eq_or_lt with hM|hM
  · subst M
    have hu := hμ.point.trans hν.point.symm
    rw [hu,budget,Real.zero_rpow (sub_pos.mpr (mix_lt hm hq)).ne',mul_zero,zero_mul]
    exact diagonal ν _
  rcases (average_nn V (hμ.first hq) (hν.first hq)).eq_or_lt with hS|hS
  · rw [← hS,budget,Real.zero_rpow (mix_pos m hq).ne',mul_zero,
      average_zero hm hd hv hq hμ hν hS.symm]
    exact diagonal ν _
  rw [← optimized m hq hM hS]
  exact arbitrary_radius hm hd hv hq hμ hν (by unfold optimum; positivity) (optimal_balance m hq hM hS)

end TruthMines.MomentSlicing
