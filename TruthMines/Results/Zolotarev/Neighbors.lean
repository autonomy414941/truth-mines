module

public import TruthMines.Results.Zolotarev.Detection
public import TruthMines.Results.Zolotarev.Placement
public import TruthMines.Results.Zolotarev.Bundle

/-!
# Crossings are the only false positives for the detector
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

variable {d k p : ℕ} [NeZero d] {ι : Type} {v u : ι → Space d}
    {f : Space d → ℝ} {r H R A h : ℝ}

def faces (v u : ι → Space d) (A R : ℝ) :=
  {x | ∃ i, ‖x - u i‖ ≤ A*R ∧ ⟪x-u i,v i⟫ = 0}

omit [NeZero d] in
lemma faces_inside (hu : ∀ i, ‖u i‖ ≤ 1/2) (ha : A*R ≤ 1/2) :
    ∀ x ∈ faces v u A R, ‖x‖ ≤ 1 := by
  rintro x ⟨i,hi,_⟩
  have he := norm_add_le (x-u i) (u i)
  rw [sub_add_cancel] at he
  linarith [hu i]

lemma Detects.crossing (hd : Detects (faces v u A R) r f p H) (hv : ∀ i, Normal (v i))
    (hr : 2*r ≤ R) (he : 2*r*√d ≤ h/2) {x : Space d} (hx : f x ≠ 0) :
    ∃ i, x - u i ∈ slab (v i) A R h := by
  obtain ⟨y,⟨i,hi,hj⟩,hy⟩ := hd.near x hx
  rw [dist_eq_norm] at hy
  refine ⟨i,?_,?_⟩
  · have hh := norm_add_le (x-y) (y-u i)
    rw [sub_add_sub_cancel] at hh
    linarith
  have ht : ⟪x-u i,v i⟫ = ⟪x-y,v i⟫ := by
    conv_lhs => rw [← sub_add_sub_cancel x y (u i),inner_add_left,hj,add_zero]
  rw [ht]
  exact (abs_real_inner_le_norm ..).trans
    ((mul_le_mul hy (hv i).bound (norm_nonneg _) ((norm_nonneg _).trans hy)).trans he)

lemma true_positive (hv : ∀ i, Normal (v i)) (hh : 0 < h) (hr : h ≤ R)
    (hd : Detects (faces v u (width d k) R) r f p H) (i : ι) :
    1 / (2:ℝ)^k ≤ ∫ x, f (x + u i) ∂tile (v i) R h k true := by
  have hc := hd.smooth.regular.continuous
  refine (hv i).front hh hr k (by fun_prop) (fun _ => hd.nn _) ?_
  intro x hx he
  exact hd.hit _ ⟨i,by simpa using hx,by simpa using he⟩

variable [Fintype ι] [DecidableEq ι]

lemma false_positive (hv : ∀ i, Normal (v i)) (hh : 0 < h) (hr : 2*r ≤ R)
    (he : 2*r*√d ≤ h/2) (hd : Detects (faces v u A R) r f p H)
    (i : ι) {x : Space d} (hx : h ≤ ⟪x,v i⟫) :
    f (x + u i) ≤ (5:ℝ)^d *
      ∑ j ∈ univ.erase i, mark (slab (v j) A R h) (x + u i - u j) := by
  have hn (j : ι) (_ : j ∈ univ.erase i) :
      0 ≤ mark (slab (v j) A R h) (x + u i - u j) := (mark_bounds ..).1
  by_cases hz : f (x + u i) = 0
  · exact hz.le.trans (mul_nonneg (by positivity) (sum_nonneg hn))
  obtain ⟨j,hj⟩ := hd.crossing hv hr he hz
  have hne : j ≠ i := by
    rintro rfl
    have hu := hj.2
    rw [add_sub_cancel_right] at hu
    linarith [(le_abs_self ⟪x,v j⟫)]
  refine (hd.bound _).trans (le_mul_of_one_le_right (by positivity) ?_)
  refine le_trans ?_ (single_le_sum hn (mem_erase.mpr ⟨hne,mem_univ _⟩))
  simp [mark,hj]

end Plates

end TruthMines.Zolotarev
