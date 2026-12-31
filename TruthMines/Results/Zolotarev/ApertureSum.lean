module

public import TruthMines.Results.Zolotarev.Plates

/-!
# Uniform summability of the angular profiles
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
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

namespace Plates

open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d : ℕ}

def quota (d : ℕ) :=
  ((∫ x : Space d, decay 0 x) + 1) /
    (((1/2:ℝ)^d * unitVolume (Space d)) / 2^(d+1))

lemma quota_pos (d : ℕ) : 0 < quota d := by
  have ha : 0 ≤ ∫ x : Space d, decay 0 x := integral_nonneg (fun x : Space d => decay_nn 0 x)
  have := unitVolume_pos (Space d)
  unfold quota
  positivity

lemma cell (x : Space d) :
    decay 0 x * (((1/2:ℝ)^d * unitVolume (Space d)) / 2^(d+1)) ≤
      ∫ y in ball x (1/2), decay 0 y := by
  have hi := (decay_int (d := d) (le_refl 0))
  have hs : (∫ _ : Space d in ball x (1/2), decay 0 x / 2^(d+1)) ≤
      ∫ y in ball x (1/2), decay 0 y := by
    refine setIntegral_mono_on (ball_int continuous_const ..) hi.integrableOn
      measurableSet_ball ?_
    intro y hy
    have hu : 1 + ‖y‖ ≤ (1+‖x‖) * 2 := by
      linarith [mem_ball.mp hy,dist_triangle y x 0,dist_zero_right y,
        dist_zero_right x,norm_nonneg x]
    rw [decay_formula,decay_formula,div_eq_mul_inv,← mul_inv,← mul_pow]
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hu _)
  rw [setIntegral_const,smul_eq_mul,ball_real _ _ (by norm_num : (0:ℝ) < 1/2),
    finrank_euclideanSpace_fin] at hs
  convert hs using 1
  ring

lemma separated_total {ι : Type} [Fintype ι] (f : ι → Space d)
    (hs : ∀ i j, i ≠ j → 1 ≤ dist (f i) (f j)) :
    ∑ i, decay 0 (f i) ≤ quota d := by
  have hv := unitVolume_pos (Space d)
  have hi := (decay_int (d := d) (le_refl 0))
  have hd : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint (fun i => ball (f i) (1/2)) :=
    fun i _ j _ hn => ball_disjoint_ball (by rw [add_halves]; exact hs i j hn)
  rw [quota,le_div_iff₀ (by positivity),sum_mul]
  refine (sum_le_sum (fun i _ => cell (f i))).trans ?_
  rw [← integral_biUnion_finset _ (s := fun i => ball (f i) (1/2))
    (fun _ _ => measurableSet_ball) hd (fun _ _ => hi.integrableOn)]
  exact (setIntegral_le_integral hi (ae_of_all _ (decay_nn _))).trans
    (le_add_of_nonneg_right zero_le_one)

end Plates

end TruthMines.Zolotarev
