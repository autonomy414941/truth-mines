module

public import TruthMines.Results.Zolotarev.Plates

/-!
# A volume estimate for the thickened first face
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

variable {d m : ℕ} {R h A : ℝ} {v : Space d}

def slab (v : Space d) (A R h : ℝ) :=
  {x | ‖x‖ ≤ (A+1)*R ∧ |⟪x,v⟫| ≤ h/2}

lemma slab_meas (v : Space d) (A R h : ℝ) : MeasurableSet (slab v A R h) := by
  change MeasurableSet ({x : Space d | ‖x‖ ≤ (A+1)*R} ∩ {x | |⟪x,v⟫| ≤ h/2})
  exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (by fun_prop) (by fun_prop))

lemma slab_fin (v : Space d) (A R h : ℝ) : volume (slab v A R h) ≠ ⊤ :=
  (measure_mono (show slab v A R h ⊆ closedBall 0 ((A+1)*R) from
    fun _ hx => mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.1))).trans_lt
    measure_closedBall_lt_top |>.ne

variable [NeZero d]

def copy (v : Space d) (A R h : ℝ) (i : ℕ) :=
  (fun x => x + along d (2*h*i)) ⁻¹' slab v A R h

lemma Normal.disjoint (hv : Normal v) (A R : ℝ) (hh : 0 < h) {i j : ℕ} (hne : i ≠ j) :
    Disjoint (copy v A R h i) (copy v A R h j) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have hi := abs_le.mp hx.2
  have hj := abs_le.mp hy.2
  simp only [along,inner_add_left,real_inner_smul_left,show ⟪e0 d,v⟫ = 1 from hv.head,
    mul_one] at hi hj
  rcases lt_or_gt_of_ne hne with hn|hn
  · have hl : (i:ℝ) + 1 ≤ j := by exact_mod_cast hn
    nlinarith
  have hl : (j:ℝ) + 1 ≤ i := by exact_mod_cast hn
  nlinarith

lemma Normal.slab_volume (hv : Normal v) (hA : 0 < A) (hh : 0 < h) (hm : 0 < m) :
    (m:ℝ) * volume.real (slab v A (m*h) h) ≤
      ((A+4)*(m*h))^d * unitVolume (Space d) := by
  let R := (m:ℝ)*h
  have hR : 0 < R := by unfold R; positivity
  let S := copy v A R h
  have hi (i : ℕ) : volume (copy v A R h i) = volume (slab v A R h) :=
    measure_preimage_add_right volume _ _
  have hs : ⋃ i ∈ range m, S i ⊆ ball 0 ((A+4)*R) := by
    refine Set.iUnion₂_subset fun i hi x hx => ?_
    have hl : (i:ℝ) < m := by exact_mod_cast mem_range.mp hi
    have hu : ‖x + along d (2*h*i)‖ ≤ (A+1)*R := hx.1
    have hb := norm_sub_le (x + along d (2*h*i)) (along d (2*h*i))
    rw [add_sub_cancel_right,norm_axis,abs_of_nonneg (by positivity)] at hb
    rw [mem_ball,dist_zero_right]
    unfold R at *
    nlinarith
  have ht := measureReal_mono (μ := volume) hs measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset (fun _ _ _ _ hn => hv.disjoint A R hh hn)
    (fun _ _ => (slab_meas ..).preimage (by fun_prop))
    (fun i _ => (hi i).trans_ne (slab_fin v A R h)),
    ball_real _ _ (by positivity),finrank_euclideanSpace_fin] at ht
  simpa only [Measure.real_def,hi,sum_const,card_range,nsmul_eq_mul] using ht

end Plates

end TruthMines.Zolotarev
