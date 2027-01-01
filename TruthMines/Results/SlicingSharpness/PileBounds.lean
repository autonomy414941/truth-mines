module

public import TruthMines.Results.SlicingSharpness.Pile

/-!
# Uniform weak moment bounds and the total sliced cost
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

variable {d m : ℕ} [NeZero d] {q : ℝ}

theorem pile_tails (d m : ℕ) [NeZero d] (hq : 1 < q) (N : ℕ) (b : Bool) :
    Tails (pile d m q N b) q (extent (2*m)^q) := by
  exact layers_tails (fun i => component d m q N i b) (zero_lt_one.trans hq)
    (extent_pos _) (fun _ hi => component_inside d m hq hi b)

variable (V : Submodule ℝ (Space d))

lemma pile_direction (m N : ℕ) (hq : 1 < q) (g : Orth d) :
    direction (pile d m q N true) (pile d m q N false) V g ≤
      ∑ i ∈ Finset.range N, mass q i *
        direction (component d m q N i true) (component d m q N i false) V g := by
  refine ciSup_le fun p => ?_
  have hc : Continuous (fun x => p.f (project V g x)) := by fun_prop
  rw [mean,mean,pile_integral m N hq true hc,pile_integral m N hq false hc,
    add_sub_add_right_eq_sub,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_sub]
  have hi' := Finset.mem_range.mp hi
  exact mul_le_mul_of_nonneg_left (le_ciSup (pair_bdd V
    (component_inside d m hq hi' true).first (component_inside d m hq hi' false).first g) p)
    (mass_pos_of_pos (zero_lt_one.trans hq) i).le

theorem pile_average (hm : 0 < m) (hv : Module.finrank ℝ V = m) (hq : 1 < q) (N : ℕ) :
    average (pile d m q N true) (pile d m q N false) V ≤
      bandCost V m * share q * (N:ℝ) * level m q N := by
  have hμ := pile_prob d m hq N true
  have hν := pile_prob d m hq N false
  let D (i : ℕ) := direction (component d m q N i true) (component d m q N i false) V
  have hi (i : ℕ) (hi : i ∈ Finset.range N) :
      Integrable (fun g => mass q i * D i g) (orthHaar d) :=
    (direction_int V (component_inside d m hq (Finset.mem_range.mp hi) true).first
      (component_inside d m hq (Finset.mem_range.mp hi) false).first).const_mul _
  have ha := direction_int V (pile_inside d m hq N true).first (pile_inside d m hq N false).first
  refine (integral_mono ha (integrable_finsetSum _ hi) (pile_direction V m N hq)).trans ?_
  rw [integral_finsetSum _ hi]
  calc
    _ ≤ ∑ _i ∈ Finset.range N, bandCost V m * (share q * level m q N) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_const_mul,← balance_slice m q N i,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (band_average V hm hv (radius_pos' _) (spacing_pos ..))
        (mass_pos_of_pos (zero_lt_one.trans hq) _).le
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

end TruthMines.SlicingSharpness
