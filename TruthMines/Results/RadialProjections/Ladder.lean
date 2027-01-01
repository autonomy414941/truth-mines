module

public import TruthMines.Results.RadialProjections.Copies

/-!
# A single bounded test covering arbitrarily many dyadic annuli
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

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
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {n d k p N : ℕ} {S : Set (Space (n+2))} {f : Space (n+2) → ℝ} {a r h t H : ℝ}

def ladder (f : Space (n+2) → ℝ) (p : ℕ) (t : ℝ) (N : ℕ) (x : Space (n+2)) :=
  ∑ i ∈ range (N+1), replica f p (t*radius i) x

lemma ladder_smooth (hS : ∀ x ∈ S, level x ∈ Set.Icc (1/2:ℝ) 2)
    (hf : Detects (sweep S) r f p H) (hr : 2*r ≤ 1/4) (ht : 0 < t) (hp : 0 < p) (N : ℕ) :
    Smooth (ladder f p t N) p (5 * ((5:ℝ)^(n+2) * H / (2*r)^p)) := by
  let g (i : ℕ) := replica f p (t*radius i)
  have he (i : ℕ) := replica_smooth hf.smooth (mul_pos ht (radius_pos' i))
  refine ⟨ContDiff.sum (fun i _ => (he i).regular),fun x => ?_⟩
  unfold ladder
  rw [iteratedFDeriv_fun_sum_apply (f := g)
    (fun i _ => ((he i).regular.of_le (by simp)).contDiffAt)]
  have hz (i : ℕ) (_ : i ∈ range (N+1))
      (hi : level x ∉ Set.Icc (t*radius i/4) (5*(t*radius i))) :
      iteratedFDeriv ℝ p (g i) x = 0 := by
    have hu : g i =ᶠ[𝓝 x] fun _ => 0 :=
      (level_cont.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds hi)).mono
        fun _ hy => replica_zero hS hf hr (mul_pos ht (radius_pos' i)) hy
    rw [(hu.iteratedFDeriv ℝ p).eq_of_nhds,iteratedFDeriv_const_of_ne hp.ne']
    rfl
  rw [← sum_filter_of_ne (p := fun i => level x ∈ Set.Icc (t*radius i/4) (5*(t*radius i)))
    (fun i hi hn => by_contra (fun he' => hn (hz i hi he')))]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun i _ => (he i).bound x)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast overlap ht (level x) N) hf.smooth.nonneg

lemma ladder_nn (hf : Detects (sweep S) r f p H) (ht : 0 < t) (N : ℕ) (x : Space (n+2)) :
    0 ≤ ladder f p t N x := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (pow_nonneg (mul_pos ht (radius_pos' i)).le _) (hf.nn _)

lemma ladder_integrable (hf : Detects (sweep S) r f p H) (ht : 0 < t) (N : ℕ)
    (μ : Measure (Space (n+2))) [IsFiniteMeasure μ] : Integrable (ladder f p t N) μ := by
  have hc : Continuous (ladder f p t N) := by
    exact continuous_finsetSum _ (fun i _ =>
      (replica_smooth hf.smooth (mul_pos ht (radius_pos' i))).regular.continuous)
  refine Integrable.of_bound hc.aestronglyMeasurable
    (∑ i ∈ range (N+1), (t*radius i)^p * 5^(n+2)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (ladder_nn hf ht N x)]
  exact sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (hf.bound _) (pow_nonneg (mul_pos ht (radius_pos' i)).le _))

end TruthMines.RadialProjections
