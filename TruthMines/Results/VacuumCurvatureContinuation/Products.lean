module

public import TruthMines.Results.VacuumCurvatureContinuation.Rescale
import Mathlib.Tactic.Ring

/-! # Triangle inequality for the commutator sources -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Energy
namespace Estimates

variable {g : Tensor} {E : Tetrad} {R Λ t : ℝ}

theorem spatial_add {f k : V → ℝ} (ht : t ∈ Time.span R)
    (hf : ContinuousOn f (cone R)) (hk : ContinuousOn k (cone R)) :
    Energy.spatial (fun p => f p + k p) t ≤ Energy.spatial f t + Energy.spatial k t := by
  have he := CompactIntegral.ltwo_linear (D := body t) (slice_cont hf ht) (slice_cont hk ht)
    le_rfl le_rfl zero_le_one zero_le_one
  simp only [one_mul] at he
  exact he

theorem spatial_sum (F : ℕ → V → ℝ) (ht : t ∈ Time.span R) (h : ∀ i, ContinuousOn (F i) (cone R))
    (j : ℕ) :
    Energy.spatial (fun p => ∑ i ∈ Finset.range j, F i p) t ≤
      ∑ i ∈ Finset.range j, Energy.spatial (F i) t := by
  induction j with
  | zero => simp [Energy.spatial,CompactIntegral.ltwo,CompactIntegral.total,Energy.slice]
  | succ j ih =>
    simp_rw [Finset.sum_range_succ]
    have ha : ContinuousOn (fun p => ∑ i ∈ Finset.range j, F i p) (cone R) :=
      continuousOn_finsetSum _ (fun i _ => h i)
    exact (spatial_add ht ha (h j)).trans (add_le_add ih le_rfl)

theorem mixing_le (h : Data g E R Λ) (ht : t ∈ Time.span R) (n : ℕ) :
    mixing g E (n+1) t ≤ ∑ i ∈ Finset.range (n+1), mixed g E i (n-i) t :=
  spatial_sum (fun i p => amplitude g E i p * amplitude g E (n-i) p) ht
    (fun i => (h.amp_cont i).mul (h.amp_cont (n-i))) (n+1)

theorem first_mix (h : Data g E R Λ) (ht : t ∈ Time.span R) (hs : small g E Λ 0 t) :
    mixing g E 1 t ≤ moment (amplitude g E 0) t *
      (stepCost Λ 0 * (normTwo g E 0 t + (-t)*normTwo g E 1 t)) := by
  have he := mixing_le h ht 0
  simp at he
  have hc := profile_cont (h.amp_cont 0) ht
  have ha := input_product h ht 0 hc (fun _ _ => amp_nn _ _ _ _)
  have hb := ha.trans (mul_le_mul_of_nonneg_left (input_bound h ht hs) (scales_nn hc))
  refine he.trans ?_
  rw [mixed,spatial_scale _ ht.2]
  refine (mul_le_mul_of_nonneg_left hb (Time.weight_pos ht.2 _).le).trans_eq ?_
  unfold normTwo unitTwo moment
  rw [spatial_scale _ ht.2,spatial_scale _ ht.2]
  ring

end Estimates

end TruthMines.Results.VacuumCurvatureContinuation
