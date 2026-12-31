module

public import TruthMines.Results.WeightedFourier.Stopping

/-!
# The weighted moment controls exceptional pairs
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical

variable {d k : ℕ} {p F : ℝ} {μ : Measure (Space d)} {W : Profile}

namespace Stop

variable (C : Stop W F k)

include C

lemma far {x : Space d} (hx : radius k ≤ ‖x‖) : ‖x‖^p ≤ F * W.cost p x := by
  have he := le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg x) p) C.last
  rw [mul_assoc,mul_comm (W.atLevel k)] at he
  exact he.trans (mul_le_mul_of_nonneg_left (W.level_le hx) C.pos.le)

lemma tail_mass [IsProbabilityMeasure μ] (hp : 0 < p) (hμ : W.Fits p μ) :
    radius k ^ p * μ.real (outer d (radius k)) ≤ F := by
  have he : (outer d (radius k)).indicator (fun _ => radius k ^ p) ≤
      fun x : Space d => F * W.cost p x := by
    intro x
    by_cases h : x ∈ outer d (radius k)
    · rw [indicator_of_mem h]
      exact (Real.rpow_le_rpow (radius_pos' _).le h hp.le).trans (C.far h)
    rw [indicator_of_notMem h]
    exact mul_nonneg C.pos.le (W.cost_nn _ _)
  have hi := integral_mono ((integrable_const _).indicator (outer_measurable ..))
    (hμ.1.const_mul F) he
  rw [integral_indicator_const _ (outer_measurable ..),smul_eq_mul,integral_const_mul,
    mul_comm] at hi
  exact hi.trans (mul_le_of_le_one_right C.pos.le hμ.2)

lemma dist_bound (hp : 0 < p) (x y : Space d) :
    dist x y ^ p ≤ (2:ℝ)^p * (radius k ^ p + F * (W.cost p x + W.cost p y)) := by
  have ha (z : Space d) : ‖z‖^p ≤ radius k ^ p + F * W.cost p z := by
    rcases le_total ‖z‖ (radius k) with h|h
    · exact (Real.rpow_le_rpow (norm_nonneg _) h hp.le).trans
        (le_add_of_nonneg_right (mul_nonneg C.pos.le (W.cost_nn _ _)))
    exact (C.far h).trans (le_add_of_nonneg_left (Real.rpow_nonneg (radius_pos' _).le _))
  have hd : dist x y ≤ 2 * max ‖x‖ ‖y‖ := by
    rw [two_mul]
    exact (dist_le_norm_add_norm ..).trans (add_le_add (le_max_left ..) (le_max_right ..))
  refine (Real.rpow_le_rpow dist_nonneg hd hp.le).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖x‖ ‖y‖ with h|h
  · rw [max_eq_right h]
    exact (ha y).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (W.cost_nn _ _)) C.pos.le))
  rw [max_eq_left h]
  exact (ha x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (W.cost_nn _ _)) C.pos.le))

end Stop

end TruthMines.WeightedFourier
