module

public import TruthMines.Results.Zolotarev.Directions
public import TruthMines.Results.Zolotarev.Averaging

/-!
# A uniform bound for all projected distances of the mixtures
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

variable {d : ℕ} [NeZero d] {ι : Type} [Fintype ι] {h m : ℝ} {v u : ι → Space d}

def blend (v u : ι → Space d) (R h : ℝ) (r : ℕ) (b : Bool) :=
  mix u (fun i => tile (v i) R h r b)

instance blend_prob [Nonempty ι] (v u : ι → Space d) (R h : ℝ) (r : ℕ) (b : Bool) :
    IsProbabilityMeasure (blend v u R h r b) := by unfold blend; infer_instance

lemma blend_inside {r : ℕ} {R : ℝ} (hv : ∀ i, Normal (v i)) (hh : 0 < h) (hr : h ≤ R)
    (hu : ∀ i, ‖u i‖ ≤ 1/2) (hb : width d r * R ≤ 1/2) (b : Bool) :
    Inside (blend v u R h r b) 1 :=
  mix_inside _ _ (fun i => (hv i).inside hh hr r b) hu hb

def tariff (d : ℕ) := (d+2:ℝ)^(d+1) * quota d

lemma tariff_pos (d : ℕ) : 0 < tariff d := by
  have := quota_pos d
  unfold tariff
  positivity

lemma blend_projected (hv : ∀ i, Normal (v i)) (hh : 0 < h) (hm : 1 ≤ m)
    (hs : ∀ i j, i ≠ j → 1 ≤ dist (m • v i) (m • v j)) (u : ι → Space d) (k : ℕ) :
    Projected (blend v u (m*h) h (k+(d+1)) true) (blend v u (m*h) h (k+(d+1)) false)
      (k+1) (tariff d * h^(k+1) / Fintype.card ι) := by
  have ht := tariff_pos d
  refine ⟨by positivity,fun θ hθ g L hg => ?_⟩
  have hL := hg.nonneg
  have he (b : Bool) : (∫ x, g ⟪x,θ⟫ ∂blend v u (m*h) h (k+(d+1)) b) =
      (∑ i, read (tile (v i) (m*h) h (k+(d+1)) b) θ g ⟪u i,θ⟫) / Fintype.card ι := by
    have hc : Continuous (fun x => g ⟪x,θ⟫) := hg.regular.continuous.comp (by fun_prop)
    rw [blend,mix_integral _ _ (fun i => (hv i).inside hh
      (le_mul_of_one_le_left hh.le hm) _ _) hc]
    simp only [inner_add_left,read]
  rw [gap,he,he,← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ Fintype.card ι by positivity),← mul_div_assoc,
    ← sum_sub_distrib]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans ?_) (Nat.cast_nonneg _)
  have hc := separated_total (fun i => sight m θ - m • v i)
    (fun i j hn => by rw [dist_sub_left]; exact hs i j hn)
  refine (sum_le_sum (fun i _ => (hv i).price m hh k hθ hg ⟪u i,θ⟫)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_
  unfold tariff
  ring

end Plates

end TruthMines.Zolotarev
