module

public import TruthMines.Results.Zolotarev.FaceNet

/-!
# Compact smooth tests at an arbitrary spatial scale
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

namespace Plates

open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d p : ℕ} {r H : ℝ} {x y : Space d}

lemma bell_bound (d p : ℕ) :
    ∃ H, 0 < H ∧ Smooth (bell d) p H := by
  have hc : ContDiff ℝ ∞ (bell d) := (bell d).contDiff
  obtain ⟨H,hH⟩ := ((bell d).hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) p).exists_bound_of_continuous
    (hc.continuous_iteratedFDeriv (by simp))
  exact ⟨max 1 H,lt_max_of_lt_left zero_lt_one,hc,fun x => (hH x).trans (le_max_right ..)⟩

def spike (r : ℝ) (y x : Space d) := bell d ((2*r)⁻¹ • (x-y))

lemma spike_one (hr : 0 < r) (hx : dist x y ≤ r) : spike r y x = 1 := by
  apply (bell d).one_of_mem_closedBall
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity),← dist_eq_norm]
  change dist x y ≤ 2*r*(1/2)
  linarith

lemma spike_zero (hr : 0 < r) (hx : 2*r < dist x y) : spike r y x = 0 := by
  apply (bell d).zero_of_le_dist
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    le_inv_mul_iff₀ (by positivity),← dist_eq_norm]
  change 2*r*1 ≤ dist x y
  linarith

lemma scale_smooth {f : Space d → ℝ} (hb : Smooth f p H) (hr : 0 < r) :
    Smooth (fun x => f (r⁻¹ • x)) p (H / r^p) := by
  let L : Space d →L[ℝ] Space d := r⁻¹ • ContinuousLinearMap.id ℝ _
  change Smooth (f ∘ L) _ _
  refine ⟨hb.regular.comp L.contDiff,fun x => ?_⟩
  rw [L.iteratedFDeriv_comp_right hb.regular _ (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans ?_
  have hL : ‖L‖ ≤ r⁻¹ := by
    rw [show L = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  rw [prod_const,card_univ,Fintype.card_fin,div_eq_mul_inv,← inv_pow]
  exact mul_le_mul (hb.bound _) (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) hb.nonneg

lemma spike_smooth (hb : Smooth (bell d) p H) (hr : 0 < r) (y : Space d) :
    Smooth (spike r y) p (H / (2*r)^p) := by
  have hs := scale_smooth hb (show 0 < 2*r by positivity)
  let F := fun z => bell d ((2*r)⁻¹ • z)
  change Smooth (fun x => F (x + -y)) _ _
  refine ⟨hs.regular.comp (contDiff_id.add contDiff_const),fun x => ?_⟩
  rw [iteratedFDeriv_comp_add_right]
  exact hs.bound _

end Plates

end TruthMines.Zolotarev
