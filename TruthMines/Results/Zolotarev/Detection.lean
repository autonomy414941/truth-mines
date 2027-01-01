module

public import TruthMines.Results.Zolotarev.Spikes

/-!
# A smooth detector for any bounded set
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

variable {d p : ℕ} {S : Set (Space d)} {r H : ℝ} {Y : Finset (Space d)}

structure Detects (S : Set (Space d)) (r : ℝ) (f : Space d → ℝ) (p : ℕ) (H : ℝ) : Prop where
  smooth : Smooth f p ((5:ℝ)^d * H / (2*r)^p)
  nn : ∀ x, 0 ≤ f x
  bound : ∀ x, f x ≤ 5^d
  hit : ∀ x ∈ S, 1 ≤ f x
  near : ∀ x, f x ≠ 0 → ∃ y ∈ S, dist x y ≤ 2*r

lemma Spaced.smooth (hs : Spaced r Y) (hr : 0 < r) (hb : Smooth (bell d) p H) (hp : 0 < p) :
    Smooth (fun x => ∑ y ∈ Y, spike r y x) p ((5:ℝ)^d * H / (2*r)^p) := by
  have hc := spike_smooth hb hr
  refine ⟨ContDiff.sum (fun i _ => (hc i).regular),fun x => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply (f := spike r)
    (fun y _ => ((hc y).regular.of_le (by simp)).contDiffAt)]
  have he (y : Space d) (_ : y ∈ Y) (hy : ¬ dist x y ≤ 2*r) :
      iteratedFDeriv ℝ p (spike r y) x = 0 := by
    have hu : spike r y =ᶠ[𝓝 x] fun _ => 0 :=
      ((continuous_id.dist (continuous_const (y := y))).continuousAt.eventually
        (lt_mem_nhds (not_le.mp hy))).mono fun _ hz => spike_zero hr hz
    rw [(hu.iteratedFDeriv ℝ p).eq_of_nhds,iteratedFDeriv_const_of_ne hp.ne']
    rfl
  rw [← sum_filter_of_ne (p := fun y => dist x y ≤ 2*r)
    (fun y hy hn => by_contra (fun he' => hn (he y hy he')))]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun y _ => (hc y).bound x)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (hs.local_count hr x)
    (div_nonneg hb.nonneg (by positivity))

lemma detector {A : ℝ} (hs : ∀ x ∈ S, ‖x‖ ≤ A) (hr : 0 < r) (hb : Smooth (bell d) p H)
    (hp : 0 < p) : ∃ f, Detects S r f p H := by
  obtain ⟨Y,hy,hsep,hnet⟩ := net hr hs
  have hn (x y : Space d) : 0 ≤ spike r y x := (bell d).nonneg
  refine ⟨_,hsep.smooth hr hb hp,fun x => sum_nonneg (fun y _ => hn x y),?_,?_,?_⟩
  · intro x
    rw [← sum_filter_of_ne (p := fun y => dist x y ≤ 2*r)
      (fun _ _ hn => le_of_not_gt (fun hl => hn (spike_zero hr hl)))]
    refine (sum_le_sum (fun y _ => (show spike r y x ≤ 1 from (bell d).le_one))).trans ?_
    simpa using hsep.local_count hr x
  · intro x hx
    obtain ⟨y,hmem,hd⟩ := hnet x hx
    exact (spike_one hr hd).ge.trans (single_le_sum (f := fun z => spike r z x)
      (fun z _ => hn x z) hmem)
  intro x hx
  obtain ⟨y,hm,hne⟩ := exists_ne_zero_of_sum_ne_zero hx
  exact ⟨y,hy hm,le_of_not_gt (fun hl => hne (spike_zero hr hl))⟩

end Plates

end TruthMines.Zolotarev
