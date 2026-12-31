module

public import TruthMines.Results.SlicingSharpness.Holes
public import TruthMines.Core.Analysis.TransportDual.DiracMixture
public import TruthMines.Core.Analysis.TransportDual.BoundedSupport

/-!
# Every coupling pays on every radius
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

variable {d m N : ℕ} [NeZero d] {q t : ℝ} {γ : Measure (Space d × Space d)}

theorem plan_cost (hm : 0 < m) (hq : 1 < q) [IsProbabilityMeasure γ]
    (hl : γ.fst = pile d m q N true) (hr : γ.snd = diracMixture (pile d m q N false) t) :
    Integrable (fun z => dist z.1 z.2 ^ critical m q) γ ∧
      costRate m q * (N:ℝ) * level m q N ^ mix m q ≤
        ∫ z, dist z.1 z.2 ^ critical m q ∂γ := by
  have hh : 0 ≤ critical m q := by linarith [critical_gt hm hq]
  have hc : Continuous (fun x : Space d => witness m q N (coord x)) :=
    (witness_cont hm hq N).comp coord_cont
  refine Inside.cost_lower (pile_inside d m hq N true)
    (diracMixture_ae_norm_le (pile_inside d m hq N false) (mul_pos (extent_pos _) (radius_pos' _)).le)
    hh hl hr hc (source_lower d hm hq N) ?_
  have hy : ∀ᵐ y ∂diracMixture (pile d m q N false) t, coord y ∈ allowed m q N :=
    diracMixture_ae (avoids d m hq N) (by rw [coord_zero]; exact allowed_zero m hq N)
  filter_upwards [hy] with y hz
  intro x
  refine Real.rpow_le_rpow infDist_nonneg ((infDist_le_dist_of_mem hz).trans ?_) hh
  rw [Real.dist_eq]
  exact coord_lip ..

end TruthMines.SlicingSharpness
