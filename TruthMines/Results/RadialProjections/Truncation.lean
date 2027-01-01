module

public import TruthMines.Results.RadialProjections.Coverage

/-!
# Capturing a fixed portion of the radial moment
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

open TruthMines.CramerWold.Sharp

variable {n m k p N : ℕ} {f : Space (n+2) → ℝ} {a r h s t H : ℝ}

lemma half_moment (hp : 0 < p) (hps : (p:ℝ) < s) :
    ∃ N : ℕ, (s/(s-p))/2 ≤ ∫ a in Set.Iic (radius N), a^p ∂law s := by
  let I (i : ℕ) := Set.Iic (radius i)
  have he : (⋃ i, I i) = Set.univ := by
    refine eq_univ_of_forall (fun a => ?_)
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt a (by norm_num : (1:ℝ) < 2)
    exact Set.mem_iUnion.mpr ⟨i,hi.le⟩
  have hc := tendsto_setIntegral_of_monotone (s := I) (fun _ => measurableSet_Iic)
    (fun _ _ hij => Set.Iic_subset_Iic.mpr (radius_mono hij)) (power_int hp hps).integrableOn
  rw [he,setIntegral_univ,power_mean hp hps] at hc
  have hs := one_lt_shape hp hps
  have hz : 0 < s/(s-p) := div_pos (by linarith) (by linarith)
  exact (hc.eventually (le_mem_nhds (show (s/(s-p))/2 < s/(s-p) by linarith))).exists

variable [NeZero m]

lemma Spacing.read_front (hs : Spacing k m h)
    (hf : Detects (sweep (front n m k h)) r f p H) (ht : 0 < t)
    (hc : Continuous (ladder f p t N)) (ha : 1 ≤ a) (hu : a ≤ radius N) :
    (1/(2:ℝ)^k/2 * (t/2)^p) * a^p ≤
      ∫ x, ladder f p t N ((t*a) • x) ∂pair n m k p h true := by
  have he := zero_lt_one.trans_le ha
  have hi := hs.source (n := n) p (f := fun x => ladder f p t N ((t*a) • x) / ((t/2)^p*a^p))
    (by fun_prop) (fun _ => div_nonneg (ladder_nn hf ht N _) (by positivity))
    (fun _ hx => (one_le_div (by positivity)).mpr (ladder_hit hf ht ha hu hx))
  rw [integral_div,le_div_iff₀ (by positivity),← mul_assoc] at hi
  exact hi

end TruthMines.RadialProjections
