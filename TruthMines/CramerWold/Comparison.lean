module

public import TruthMines.CramerWold.Oscillation

/-!
# Angular characteristic-function discrepancy is controlled by the sliced distances
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

variable {d : ℕ} (μ ν : Measure (Space d))

def angular (ξ : Space d) := √(∫ g, defect μ ν (turn g ξ)^2 ∂orthHaar d)

/-- Supremum over frequency radii of the root-mean-square characteristic-function
difference divided by the frequency radius. -/
def discrepancy := ⨆ ξ, angular μ ν ξ

variable {μ ν} [NeZero d] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : First μ) (hν : First ν)
include hμ hν

omit [NeZero d] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma transport_nn : 0 ≤ transport μ ν := (abs_nonneg _).trans (gap_le hμ hν default)

omit [NeZero d] in
lemma uniform_defect (ξ : Space d) : defect μ ν ξ ≤ transport μ ν := by
  by_cases hz : ξ = 0
  · simpa [hz,defect,freq] using transport_nn hμ hν
  exact (defect_le hμ hν (unitDir_norm hz) (unitDir_scale hz)).trans
    (line_le hμ hν (unitDir_norm hz))

lemma angular_le (ξ : Space d) : angular μ ν ξ ≤ rms μ ν := by
  unfold angular rms
  by_cases hz : ξ = 0
  · simp [hz,defect,freq]
  have hi : Integrable (fun g : Orth d => defect μ ν (turn g ξ)^2) (orthHaar d) := by
    refine Integrable.of_bound (((defect_measurable μ ν).comp
      (show Measurable (fun g : Orth d => turn g ξ) by fun_prop)).pow_const 2).aestronglyMeasurable
      (transport μ ν ^ 2)
      (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (defect_nonneg ..) (uniform_defect hμ hν _) _
  rw [← random_unit (fun x => line μ ν x ^ 2) (unitDir_norm hz) (norm_e0 d)]
  refine Real.sqrt_le_sqrt (integral_mono hi (line_int hμ hν (unitDir_norm hz)) fun g => ?_)
  refine pow_le_pow_left₀ (defect_nonneg ..) (defect_le hμ hν ?_ ?_) _
  · simp [unitDir_norm hz]
  rw [LinearIsometryEquiv.norm_map,← map_smul,unitDir_scale hz]

lemma discrepancy_le : discrepancy μ ν ≤ rms μ ν := ciSup_le (angular_le hμ hν)

theorem discrepancy_spec : Spectral μ ν (discrepancy μ ν) := by
  have he (ξ : Space d) : angular μ ν ξ ≤ discrepancy μ ν :=
    le_ciSup (show BddAbove (range (angular μ ν)) from
      ⟨_,forall_mem_range.mpr (angular_le hμ hν)⟩) ξ
  refine ⟨(Real.sqrt_nonneg _).trans (he 0),⟨_,uniform_defect hμ hν⟩,fun ξ => ?_⟩
  have hc := pow_le_pow_left₀ (Real.sqrt_nonneg _) (he ξ) 2
  rw [Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at hc
  exact hc

end TruthMines.CramerWold
