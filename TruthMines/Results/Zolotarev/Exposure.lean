module

public import TruthMines.Results.Zolotarev.Slab

/-!
# Expected mass exposed by one randomly translated region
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

variable {d : ℕ} {S : Set (Space d)} {A R h : ℝ} {m : ℕ}

def draw (d : ℕ) : Measure (Space d) :=
  (volume (ball (0 : Space d) (1/2)))⁻¹ • (volume.restrict (ball 0 (1/2)))

instance draw_prob (d : ℕ) : IsProbabilityMeasure (draw d) := by
  constructor
  rw [draw,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (measure_ball_pos _ _ (by norm_num : (0:ℝ) < 1/2)).ne'
    measure_ball_lt_top.ne

lemma draw_inside (d : ℕ) : Inside (draw d) (1/2) := by
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  simpa only [dist_zero_right] using (mem_ball.mp hx).le

def fraction (S : Set (Space d)) := volume.real S / volume.real (ball (0 : Space d) (1/2))

lemma fraction_nn (S : Set (Space d)) : 0 ≤ fraction S := by unfold fraction; positivity

lemma Normal.fraction_le [NeZero d] {v : Space d} (hv : Normal v) (hA : 0 < A)
    (hh : 0 < h) (hm : 0 < m) :
    fraction (slab v A (m*h) h) ≤ (2*(A+4))^d * ((m:ℝ)*h)^d / m := by
  have he := hv.slab_volume hA hh hm
  have hu := unitVolume_pos (Space d)
  rw [fraction,ball_real _ _ (by norm_num : (0:ℝ) < 1/2),finrank_euclideanSpace_fin,
    div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (m:ℝ)]
  apply he.trans_eq
  rw [mul_pow,mul_pow,div_pow,one_pow]
  field_simp
  rw [mul_pow]

def mark (S : Set (Space d)) := S.indicator (1 : Space d → ℝ)

lemma mark_bounds (S : Set (Space d)) (x : Space d) : mark S x ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hx : x ∈ S <;> simp [mark,hx]

lemma mark_meas (hs : MeasurableSet S) : Measurable (mark S) :=
  measurable_const.indicator hs

lemma draw_chance (hs : MeasurableSet S) (hf : volume S ≠ ⊤) (x v : Space d) :
    (∫ u, mark S (x+u-v) ∂draw d) ≤ fraction S := by
  let T := (fun u => u + (x-v)) ⁻¹' S
  have ht : MeasurableSet T := hs.preimage (by fun_prop)
  have he (u : Space d) : mark S (x+u-v) = mark T u := by
    rw [show x+u-v = u + (x-v) by abel]
    by_cases hm : u + (x-v) ∈ S <;> simp [mark,T,hm]
  simp_rw [he]
  rw [draw,integral_smul_measure,mark,integral_indicator_one ht,Measure.real_def,
    Measure.restrict_apply ht,ENNReal.toReal_inv,smul_eq_mul,fraction,div_eq_inv_mul (volume.real S),
    Measure.real_def,Measure.real_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply ENNReal.toReal_mono hf
  exact (measure_mono Set.inter_subset_left).trans_eq (measure_preimage_add_right volume _ _)

end Plates

end TruthMines.Zolotarev
