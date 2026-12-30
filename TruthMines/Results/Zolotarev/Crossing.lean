module

public import TruthMines.Results.Zolotarev.Exposure
public import Mathlib.Probability.Independence.Basic

/-!
# Pairwise overlap averaged over independent centers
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

variable {d : ℕ} {S : Set (Space d)} (μ : Measure (Space d)) [IsProbabilityMeasure μ]

def cross (S : Set (Space d)) (z : Space d × Space d) :=
  ∫ x, mark S (x + z.1 - z.2) ∂μ

lemma cross_meas (hs : MeasurableSet S) : Measurable (cross μ S) := by
  have he : Measurable (fun z : (Space d × Space d) × Space d =>
      mark S (z.2 + z.1.1 - z.1.2)) := (mark_meas hs).comp (by fun_prop)
  exact (he.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

lemma mark_int {α : Type} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ]
    (hs : MeasurableSet S) {f : α → Space d} (hf : Measurable f) :
    Integrable (fun z => mark S (f z)) ρ := by
  refine Integrable.of_bound ((mark_meas hs).comp hf).aestronglyMeasurable 1 ?_
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (mark_bounds _ _).1]
  exact (mark_bounds _ _).2

lemma cross_bound (S : Set (Space d)) (z : Space d × Space d) : ‖cross μ S z‖ ≤ 1 := by
  have he : ∀ᵐ x ∂μ, ‖mark S (x + z.1 - z.2)‖ ≤ 1 := by
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (mark_bounds _ _).1]
    exact (mark_bounds _ _).2
  simpa [cross] using norm_integral_le_of_norm_le_const he

lemma draw_pair (hs : MeasurableSet S) (hf : volume S ≠ ⊤) (x : Space d) :
    (∫ z, mark S (x + z.1 - z.2) ∂(draw d).prod (draw d)) ≤ fraction S := by
  have hg : Integrable (fun z => mark S (x + z.1 - z.2)) ((draw d).prod (draw d)) :=
    mark_int (ρ := (draw d).prod (draw d)) hs (f := fun z => x + z.1 - z.2) (by fun_prop)
  rw [integral_prod_symm _ hg]
  refine (integral_mono hg.integral_prod_right (integrable_const (fraction S)) ?_).trans_eq
    (by simp)
  intro v
  exact draw_chance hs hf x v

lemma cross_mean (hs : MeasurableSet S) (hf : volume S ≠ ⊤) :
    (∫ z, cross μ S z ∂(draw d).prod (draw d)) ≤ fraction S := by
  let f (z : Space d × Space d) (x : Space d) := mark S (x + z.1 - z.2)
  have hi : Integrable (Function.uncurry f) (((draw d).prod (draw d)).prod μ) :=
    mark_int (ρ := ((draw d).prod (draw d)).prod μ) hs (f := fun z => z.2 + z.1.1 - z.1.2) (by fun_prop)
  change (∫ z, ∫ x, f z x ∂μ ∂(draw d).prod (draw d)) ≤ _
  rw [integral_integral_swap hi]
  refine (integral_mono hi.integral_prod_right (integrable_const (fraction S)) ?_).trans_eq
    (by simp)
  intro x
  exact draw_pair hs hf x

variable {ι : Type} [Fintype ι] {i j : ι}

def centers (ι : Type) [Fintype ι] (d : ℕ) := Measure.pi (fun _ : ι => draw d)

instance centers_prob (ι : Type) [Fintype ι] (d : ℕ) :
    IsProbabilityMeasure (centers ι d) := by unfold centers; infer_instance

lemma two_centers (d : ℕ) (hne : i ≠ j) :
    (centers ι d).map (fun u => (u i,u j)) = (draw d).prod (draw d) := by
  have h := (ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι => draw d)
    (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun hne
  change ProbabilityTheory.IndepFun (Function.eval i) (Function.eval j) (centers ι d) at h
  have ht := h.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable
  rw [centers,(measurePreserving_eval _ i).map_eq,(measurePreserving_eval _ j).map_eq] at ht
  exact ht

end Plates

end TruthMines.Zolotarev
