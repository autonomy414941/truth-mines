module

public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.Measures
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # Weighted area inequality with multiplicities -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

open MeasureTheory Measure ManifoldDivergence
open scoped ENNReal
lemma measurable_sigma {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {s : Set X} (hs : IsSigmaCompact s) :
    MeasurableSet s := by
  obtain ⟨K,hK,rfl⟩ := hs
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

lemma measurable_pull {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X] [BorelSpace Y]
    {s : Set X} {t : Set Y} {f : X → Y}
    (hs : MeasurableSet s) (hf : ContinuousOn f s) (ht : MeasurableSet t) :
    MeasurableSet (s ∩ f ⁻¹' t) := by
  rw [← Subtype.image_preimage_val]
  exact (MeasurableEmbedding.subtype_coe hs).measurableSet_image'
    ((continuousOn_iff_continuous_domRestrict.mp hf).measurable ht)

/-- The weighted area inequality needs no injectivity even on a null exceptional set.
The test function can be completely arbitrary. -/
lemma weighted_image_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {s : Set E} {f : E → E} {F : E → E →L[ℝ] E}
    (hs : MeasurableSet s) (hd : ∀ x ∈ s, HasFDerivWithinAt f (F x) s x)
    (w : E → ℝ≥0∞) :
    ∫⁻ x in f '' s, w x ∂μ ≤ ∫⁻ x in s, ENNReal.ofReal |(F x).det| * w (f x) ∂μ := by
  let j := fun x => ENNReal.ofReal |(F x).det|
  let ν := (μ.withDensity j).restrict s
  have hf : ContinuousOn f s := fun x hx => (hd x hx).continuousWithinAt
  have hm : AEMeasurable f ν := hf.aemeasurable hs
  have h : μ.restrict (f '' s) ≤ ν.map f := by
    apply Measure.le_iff.mpr
    intro t ht
    have ha := measurable_pull hs hf ht
    rw [Measure.restrict_apply ht,Measure.map_apply_of_aemeasurable hm ht,←image_preimage_inter]
    have hb : ν (f ⁻¹' t) = ∫⁻ x in f ⁻¹' t ∩ s, j x ∂μ := by
      unfold ν
      rw [Measure.restrict_apply' hs,withDensity_apply j (inter_comm _ _ ▸ ha)]
    rw [hb]
    exact addHaar_image_le_lintegral_abs_det_fderiv μ (by rwa [inter_comm])
      (fun x hx => (hd x hx.2).mono inter_subset_right)
  have hx := lintegral_map_le w hm
  refine (lintegral_mono' h (le_refl w)).trans (hx.trans_eq ?_)
  exact setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μ
    (aemeasurable_ofReal_abs_det_fderivWithin μ hs hd) (fun x => w (f x)) hs
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
