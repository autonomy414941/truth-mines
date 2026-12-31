module

public import TruthMines.Results.AngularMoments.Readings
public import TruthMines.Results.AngularMoments.Locations

/-!
# Directional estimates for the entire fan
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.AngularMoments

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.MixedSlicing
open scoped ContDiff

namespace Fan

open TruthMines.Core.Analysis.FourierTransport.Sharp TruthMines.SlicingSharpness
open TruthMines.Core.Analysis.RadialDecay
open TruthMines.Core.Probability.ProbabilityMixtures

variable {d n i j k M : ℕ} [NeZero d] {h t s c : ℝ}

open TruthMines.Zolotarev.Plates (mix_integral quota quota_pos)

namespace Frame

variable (f : Frame d) [NeZero M] (hh : 0 < h) (hu : h ≤ 1)
    (hz : ∀ i : Fin M, (i.val:ℝ)*h ≤ 1)

include hz

lemma array_integral (k : ℕ) (b : Bool) {F : Space d → ℝ} (hc : Continuous F) :
    (∫ x, F x ∂(f.array M k hh hu b).μ) =
      (∑ i : Fin M, ∫ x, F x ∂f.sample k h (i.val*h) b) / M := by
  simpa only [array,Pi.zero_apply,add_zero,Fintype.card_fin] using
    mix_integral (0 : Fin M → Space d) (fun i => f.sample k h (i.val*h) b)
      (f.sample_inside hh hu hz k b) hc

lemma estimate (g : Orth d) (n : ℕ) :
    discrepancy (f.pair M (2*n) hh hu).l.μ (f.pair M (2*n) hh hu).r.μ g ≤
      (∑ i : Fin M, cap n h (f.angle g (i.val*h))) / M * (directionalCost d n * h) := by
  have hM : 0 < (M:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  refine ciSup_le fun p => ?_
  have hc : Continuous (fun x => p.f ⟪x,MixedSlicing.axis g⟫) := by fun_prop
  rw [gap,pair,f.array_integral hh hu hz _ _ hc,f.array_integral hh hu hz _ _ hc,
    ← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (by positivity : 0 < (M:ℝ)),
    div_mul_eq_mul_div,Finset.sum_mul]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun i _ => ?_)) (by positivity)
  exact (f.sample_bound g (i.val*h) hh n p).trans_eq (by ring)

lemma peak_estimate (g : Orth d) (hn : 0 < n) (hm : 1 ≤ M*h) :
    discrepancy (f.pair M (2*n) hh hu).l.μ (f.pair M (2*n) hh hu).r.μ g ≤
      128 * quota 1 * directionalCost d n * h^2 := by
  have hM : 0 < (M:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  refine (f.estimate hh hu hz g n).trans ?_
  have hc := directionalCost_pos d n
  have he : (∑ i : Fin M, cap n h (f.angle g (i.val*h))) / M ≤ 128 * quota 1 * h := by
    rw [div_le_iff₀ (by positivity)]
    refine (f.overlap g hn hh hz).trans ?_
    have := quota_pos 1
    rw [mul_assoc,mul_comm h]
    exact le_mul_of_one_le_right (by positivity) hm
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ directionalCost d n * h)).trans_eq
    (by ring)

end Frame

end Fan

end TruthMines.AngularMoments
