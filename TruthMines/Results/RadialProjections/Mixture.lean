module

public import TruthMines.Results.RadialProjections.Separation

/-!
# Averaging the patches and adding the reflected copy
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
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

variable {n m k p : ℕ} {x y θ : Space (n+2)} {h s L : ℝ} {i j : Index n m}

def piece (i : Index n m) (k : ℕ) (h : ℝ) (b : Bool) :=
  (strata (n+2) 1 h k b).map (patch i h)

instance piece_prob (i : Index n m) (k : ℕ) (h : ℝ) (b : Bool) :
    IsProbabilityMeasure (piece i k h b) :=
  ⟨by rw [piece,Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

def spread (n m k : ℕ) (h : ℝ) (b : Bool) :=
  mix (fun _ : Index n m => 0) fun i => piece i k h b

def swap (p : ℕ) (b : Bool) := if Even p then b else !b

def flipped (n m k : ℕ) (h : ℝ) (b : Bool) :=
  (spread n m k h b).map (fun x => -x)

def pair (n m k p : ℕ) (h : ℝ) (b : Bool) :=
  half (spread n m k h b) (flipped n m k h (swap p b))

lemma Spacing.piece (hs : Spacing k m h) (i : Index n m) (b : Bool) :
    Inside (piece i k h b) (size (n+2) k) := by
  rw [Inside,RadialProjections.piece,ae_map_iff (by fun_prop)
    (measurableSet_le (by fun_prop) (by fun_prop))]
  filter_upwards [hs.inside n b] with x hx using hs.bound i hx

lemma Spacing.bounded (hs : Spacing k m h) (n : ℕ) (b : Bool) :
    Inside (spread n m k h b) (size (n+2) k) := by
  apply Measure.ae_smul_measure
  rw [ae_finsetSum_measure_iff]
  intro i _
  simp only [add_zero,Measure.map_id']
  exact hs.piece i b

lemma Spacing.flip_bound (hs : Spacing k m h) (n : ℕ) (b : Bool) :
    Inside (flipped n m k h b) (size (n+2) k) := by
  rw [Inside,flipped,ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))]
  simpa only [Inside,norm_neg] using hs.bounded n b

lemma Spacing.pair_bound (hs : Spacing k m h) (n p : ℕ) (b : Bool) :
    Inside (pair n m k p h b) (size (n+2) k) :=
  ae_half (hs.bounded n b) (hs.flip_bound n (swap p b))

variable [NeZero m]

instance spread_prob (n k : ℕ) (h : ℝ) (b : Bool) :
    IsProbabilityMeasure (spread n m k h b) := by unfold spread; infer_instance

instance flipped_prob (n k : ℕ) (h : ℝ) (b : Bool) :
    IsProbabilityMeasure (flipped n m k h b) :=
  ⟨by rw [flipped,Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

instance pair_prob (n k p : ℕ) (h : ℝ) (b : Bool) :
    IsProbabilityMeasure (pair n m k p h b) := by unfold pair; infer_instance

omit [NeZero m] in
lemma Spacing.mean (hs : Spacing k m h) (b : Bool) {f : Space (n+2) → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂spread n m k h b) =
      (∑ i : Index n m, ∫ x, f (patch i h x) ∂strata (n+2) 1 h k b) / Fintype.card (Index n m) := by
  rw [spread,mix_integral _ _ (fun i => hs.piece i b) hf]
  simp only [add_zero,RadialProjections.piece,
    integral_map (patch_cont _ _).measurable.aemeasurable hf.aestronglyMeasurable]

lemma Spacing.sym_mean (hs : Spacing k m h) (p : ℕ) (b : Bool) {f : Space (n+2) → ℝ}
    (hf : Continuous f) :
    (∫ x, f x ∂pair n m k p h b) =
      ((∫ x, f x ∂spread n m k h b) + ∫ x, f (-x) ∂spread n m k h (swap p b))/2 := by
  rw [pair,half_integral_of_integrable ((hs.bounded n b).int hf)
    ((hs.flip_bound n (swap p b)).int hf),flipped,integral_map (by fun_prop) hf.aestronglyMeasurable]

end TruthMines.RadialProjections
