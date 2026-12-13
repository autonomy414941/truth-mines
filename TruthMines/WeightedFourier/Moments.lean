module

public import TruthMines.WeightedFourier.Portions

/-!
# Weighted moment bounds without a doubling hypothesis
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical TruthMines.SlicingSharpness

open TruthMines.FourierCritical.Examples FourierTransport.Sharp Finset

namespace Profile

variable (W : Profile) {p u : ℝ} {d n : ℕ}

lemma cost_int {μ : Measure (Space d)} [IsFiniteMeasure μ] (hp : 0 < p)
    {f : Space d → Space d} (hf : Measurable f) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ radius n) :
    Integrable (fun x => W.cost p (f x)) μ := by
  refine Integrable.of_bound ((W.cost_meas p).comp hf).aestronglyMeasurable
    (radius n ^ p * W.atLevel n) ?_
  filter_upwards [h] with x hx
  rw [Real.norm_of_nonneg (W.cost_nn _ _)]
  exact W.cost_le hp hx

lemma fits [NeZero d] {M : ℕ → Law d} (hp : 0 < p) (hu : 0 < u) (h : Bounded M (n+1)) :
    W.Fits p (law M p (W.portion u n) (n+1)) := by
  have := law_prob M (n+1) hp (W.portion_mem hu n)
  have he (i : ℕ) (hi : i < n+1) : ∀ᵐ x ∂(move i (M i)).μ, ‖shrink x‖ ≤ radius i :=
    (moved_inside i (h i hi)).mono fun _ hx => shrink_le hx
  have hi (i : ℕ) (hh : i < n+1) := W.cost_int hp shrink_cont.measurable (he i hh)
  refine ⟨W.cost_int hp measurable_id (law_inside h),?_⟩
  rw [law_integral hp (fun i => (W.portion_mem hu n i).1) (W.cost_meas _) (W.cost_zero hp) hi]
  have hs : share p ≤ 1 := sub_le_self _ (by positivity)
  refine le_trans ?_ ((W.portion_total p u n).trans_le (show share p / 24 ≤ 1 by linarith))
  refine sum_le_sum fun i hh => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (mass_pos_of_pos hp i).le (W.portion_mem hu n i).1)
  have hb := integral_mono_ae (hi i (mem_range.mp hh))
    (integrable_const (radius i ^ p * W.atLevel i))
    ((he i (mem_range.mp hh)).mono fun _ hx => W.cost_le hp hx)
  rwa [integral_const,probReal_univ,one_smul] at hb

end Profile

end TruthMines.WeightedFourier
