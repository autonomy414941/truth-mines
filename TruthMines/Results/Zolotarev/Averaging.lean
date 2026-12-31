module

public import TruthMines.Results.Zolotarev.Plates

/-!
# Uniform mixtures with prescribed displacements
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
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

namespace Plates

open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d : ℕ} {ι : Type} [Fintype ι] {B : ℝ} (u : ι → Space d)
    (M : ι → Measure (Space d))

def mix := (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, (M i).map (fun x => x + u i)

lemma mix_inside (hm : ∀ i, Inside (M i) B) (hu : ∀ i, ‖u i‖ ≤ 1/2)
    (hb : B ≤ 1/2) : Inside (mix u M) 1 := by
  apply Measure.ae_smul_measure
  rw [ae_finsetSum_measure_iff]
  intro i _
  rw [ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))]
  filter_upwards [hm i] with x hx
  exact (norm_add_le ..).trans (by linarith [hu i])

variable [∀ i, IsProbabilityMeasure (M i)]

instance mix_prob [Nonempty ι] : IsProbabilityMeasure (mix u M) := by
  have hn : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by positivity
  constructor
  have he (i : ι) : ((M i).map (fun x => x + u i)) Set.univ = 1 := by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]
  simp only [mix,Measure.smul_apply,Measure.finsetSum_apply,
    he,sum_const,card_univ,nsmul_eq_mul,mul_one,smul_eq_mul,
    ENNReal.inv_mul_cancel hn (by finiteness)]

lemma mix_integral (hm : ∀ i, Inside (M i) B) {f : Space d → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂mix u M) =
      (∑ i, ∫ x, f (x + u i) ∂M i) / Fintype.card ι := by
  have hi (i : ι) (_ : i ∈ (univ : Finset ι)) :
      Integrable f ((M i).map (fun x => x + u i)) :=
    (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mpr
      ((hm i).int (by fun_prop))
  rw [mix,integral_smul_measure,integral_finsetSum_measure hi,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,smul_eq_mul,div_eq_inv_mul]
  congr 1
  exact sum_congr rfl fun _ _ => integral_map (by fun_prop) hf.aestronglyMeasurable

end Plates

end TruthMines.Zolotarev
