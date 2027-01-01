module

public import TruthMines.Results.Zolotarev.Crossing

/-!
# Placing all stacks with small total cross-interference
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

variable {d : ℕ} {ι : Type} [Fintype ι] {i j : ι} {S : Set (Space d)}
    (μ : Measure (Space d)) [IsProbabilityMeasure μ]

lemma cross_int (hs : MeasurableSet S) (i j : ι) :
    Integrable (fun u => cross μ S (u i,u j)) (centers ι d) :=
  Integrable.of_bound ((cross_meas μ hs).comp (by fun_prop)).aestronglyMeasurable 1
    (ae_of_all _ fun _ => cross_bound ..)

lemma cross_le (hs : MeasurableSet S) (hf : volume S ≠ ⊤) (hne : i ≠ j) :
    (∫ u, cross μ S (u i,u j) ∂centers ι d) ≤ fraction S := by
  have he := integral_map (μ := centers ι d)
    (φ := fun u => (u i,u j)) (by fun_prop) (cross_meas μ hs).aestronglyMeasurable
  rw [two_centers d hne] at he
  exact he.ge.trans (cross_mean μ hs hf)

variable [DecidableEq ι] (ν : ι → Measure (Space d)) [∀ i, IsProbabilityMeasure (ν i)]
    (T : ι → Set (Space d))

def charge (u : ι → Space d) (i : ι) :=
  ∑ j ∈ univ.erase i, cross (ν i) (T j) (u i,u j)

lemma charge_int (ht : ∀ i, MeasurableSet (T i)) (i : ι) :
    Integrable (fun u => charge ν T u i) (centers ι d) :=
  integrable_finsetSum _ fun j _ => cross_int _ (ht j) i j

lemma placement (ht : ∀ i, MeasurableSet (T i)) (hf : ∀ i, volume (T i) ≠ ⊤)
    {B : ℝ} (hb : 0 ≤ B) (ha : ∀ i, fraction (T i) ≤ B) :
    ∃ u : ι → Space d, (∀ i, ‖u i‖ ≤ 1/2) ∧
      ∑ i, charge ν T u i ≤ Fintype.card ι * (Fintype.card ι * B) := by
  have hin : ∀ᵐ u ∂centers ι d, ∀ i, ‖u i‖ ≤ 1/2 := by
    refine ae_all_iff.mpr fun i => ?_
    exact (Measure.quasiMeasurePreserving_eval (fun _ : ι => draw d) i).ae (draw_inside d)
  have hi : Integrable (fun u => ∑ i, charge ν T u i) (centers ι d) :=
    integrable_finsetSum _ fun i _ => charge_int ν T ht i
  obtain ⟨u,hu,he⟩ := exists_notMem_null_le_integral hi (ae_iff.mp hin)
  refine ⟨u,not_not.mp hu,he.trans ?_⟩
  rw [integral_finsetSum _ (fun i _ => charge_int ν T ht i)]
  calc
    _ ≤ ∑ _ : ι, Fintype.card ι * B := by
      refine sum_le_sum fun i _ => ?_
      unfold charge
      rw [integral_finsetSum _ (fun j _ => cross_int (ν i) (ht j) i j)]
      refine (sum_le_sum (s := univ.erase i) (fun j hj =>
        (cross_le (ν i) (ht j) (hf j) (mem_erase.mp hj).1.symm).trans (ha j))).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) hb
    _ = _ := by simp

end Plates

end TruthMines.Zolotarev
