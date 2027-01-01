module

public import TruthMines.Results.Zolotarev.Neighbors

/-!
# Distinguishing the two mixtures by a single test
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

variable {d k p : ℕ} [NeZero d] {ι : Type} [Fintype ι] [DecidableEq ι] {v u : ι → Space d}
    {f : Space d → ℝ} {r H R A h : ℝ}

def shadows (v : ι → Space d) (R h : ℝ) (k : ℕ) :=
  charge (fun i => tile (v i) R h k false) (fun j => slab (v j) (width d k) R h)

lemma leak (hv : ∀ i, Normal (v i)) (hh : 0 < h) (hr : h ≤ R)
    (hx : 2*r ≤ R) (he : 2*r*√d ≤ h/2) (hd : Detects (faces v u (width d k) R) r f p H)
    (i : ι) :
    (∫ x, f (x + u i) ∂tile (v i) R h k false) ≤ (5:ℝ)^d * shadows v R h k u i := by
  let μ := tile (v i) R h k false
  let g (j : ι) (x : Space d) := mark (slab (v j) (width d k) R h) (x + u i - u j)
  have hi (j : ι) (_ : j ∈ univ.erase i) : Integrable (g j) μ :=
    mark_int (slab_meas ..) (f := fun x => x + u i - u j) (by fun_prop)
  have hc := hd.smooth.regular.continuous
  have ha := ((hv i).inside hh hr k false).int (f := fun x => f (x+u i)) (by fun_prop)
  refine (integral_mono_ae ha ((integrable_finsetSum _ hi).const_mul ((5:ℝ)^d)) ?_).trans_eq ?_
  · filter_upwards [(hv i).back R hh k] with x hg using false_positive hv hh hx he hd i hg
  rw [integral_const_mul,integral_finsetSum _ hi]
  rfl

variable [Nonempty ι]

lemma spread (hv : ∀ i, Normal (v i)) (hh : 0 < h) (hr : h ≤ R)
    (hx : 2*r ≤ R) (he : 2*r*√d ≤ h/2) (hd : Detects (faces v u (width d k) R) r f p H)
    {B : ℝ} (hb : ∑ i, shadows v R h k u i ≤ Fintype.card ι * B)
    (hs : (5:ℝ)^d * B ≤ 1 / 2^k / 2) :
    1 / (2:ℝ)^k / 2 ≤ gap (blend v u R h k true) (blend v u R h k false) f := by
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  have hi (b : Bool) (i : ι) := (hv i).inside hh hr k b
  have hc := hd.smooth.regular.continuous
  rw [gap,blend,blend,mix_integral _ _ (hi true) hc,mix_integral _ _ (hi false) hc]
  have hl := sum_le_sum (s := univ) (fun i _ => true_positive hv hh hr hd i)
  rw [sum_const,card_univ,nsmul_eq_mul] at hl
  have hu := sum_le_sum (s := univ) (fun i _ => leak hv hh hr hx he hd i)
  rw [← mul_sum] at hu
  have hr' := hu.trans ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (5:ℝ)^d)).trans
    ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left hs hn.le)))
  rw [← sub_div,le_div_iff₀ hn]
  linarith

end Plates

end TruthMines.Zolotarev
