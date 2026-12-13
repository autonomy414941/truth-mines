module

public import TruthMines.SlicingSharpness.Holes
public import TruthMines.SlicingSharpness.Adjustment

/-!
# Every coupling pays on every radius
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

variable {d m N : ℕ} [NeZero d] {q t : ℝ} {γ : Measure (Space d × Space d)}

theorem plan_cost (hm : 0 < m) (hq : 1 < q) [IsProbabilityMeasure γ]
    (hl : γ.fst = pile d m q N true) (hr : γ.snd = adjust (pile d m q N false) t) :
    Integrable (fun z => dist z.1 z.2 ^ critical m q) γ ∧
      costRate m q * (N:ℝ) * level m q N ^ mix m q ≤
        ∫ z, dist z.1 z.2 ^ critical m q ∂γ := by
  let B := extent (2*m) * radius N
  have hh : 0 ≤ critical m q := by linarith [critical_gt hm hq]
  have hi : Integrable (fun z => dist z.1 z.2 ^ critical m q) γ := by
    refine Integrable.of_bound ((Real.continuous_rpow_const hh).comp
      (continuous_fst.dist continuous_snd)).aestronglyMeasurable ((B+B) ^ critical m q) ?_
    have h₁ : Inside γ.fst B := by rw [hl]; exact pile_inside d m hq N true
    have h₂ : Inside γ.snd B := by
      rw [hr]
      exact adjust_inside (pile_inside d m hq N false) (mul_pos (extent_pos _) (radius_pos' _)).le
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h₁,
      ae_of_ae_map measurable_snd.aemeasurable h₂] with z hx hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
    exact Real.rpow_le_rpow dist_nonneg
      ((dist_le_norm_add_norm ..).trans (add_le_add hx hy)) hh
  refine ⟨hi,?_⟩
  have hc : Continuous (fun x : Space d => witness m q N (coord x)) :=
    (witness_cont hm hq N).comp coord_cont
  have hx : Inside γ.fst B := by rw [hl]; exact pile_inside d m hq N true
  have hy : ∀ᵐ y ∂γ.snd, coord y ∈ allowed m q N := by
    rw [hr]
    exact adjust_ae (avoids d m hq N) (by rw [coord_zero]; exact allowed_zero m hq N)
  have ha := source_lower d hm hq N
  rw [← hl,Measure.fst,integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable] at ha
  refine ha.trans (integral_mono_ae ((hx.int hc).comp_aemeasurable
    measurable_fst.aemeasurable) hi ?_)
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hy] with z hz
  refine Real.rpow_le_rpow infDist_nonneg ((infDist_le_dist_of_mem hz).trans ?_) hh
  rw [Real.dist_eq]
  exact coord_lip ..

end TruthMines.SlicingSharpness
