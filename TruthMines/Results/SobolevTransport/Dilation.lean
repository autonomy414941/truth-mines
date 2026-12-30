module

public import TruthMines.Results.SobolevTransport.Absorb

/-!
# Homogeneity of the discrepancy and the cost of a coupling
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SobolevTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical
open TruthMines.SlicingSharpness hiding band level
open TruthMines.WeightedFourier

variable {d : ℕ} {h p D K c : ℝ} {μ ν : Measure (Space d)}

/-- The Jacobian cancels the dimension part of the denominator. -/
lemma homogeneity (f : Space d → ℝ) (h : ℝ) (hc : 0 < c) :
    (∫ ξ, c^(2*h+(d:ℝ)) * f (c • ξ)) = c^(2*h) * ∫ ξ, f ξ := by
  rw [integral_const_mul,Measure.integral_comp_smul volume f,finrank_euclideanSpace_fin,
    smul_eq_mul,abs_of_pos (by positivity),Real.rpow_add hc,Real.rpow_natCast]
  field_simp

lemma Energy.shrink [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (E : Energy μ ν h D)
    (hh : 0 < h) (hc : 0 < c) (hu : c ≤ 1) :
    Energy (μ.map (c • ·)) (ν.map (c • ·)) h D := by
  have he : density (μ.map (c • ·)) (ν.map (c • ·)) h =
      fun ξ => c^(2*h+(d:ℝ)) * density μ ν h (c • ξ) := by
    funext ξ
    rw [density,density,residual_scaled,norm_smul,Real.norm_of_nonneg hc.le,
      Real.mul_rpow hc.le (norm_nonneg _),← div_div,← mul_div_assoc,
      mul_div_cancel₀ _ (by positivity)]
  constructor
  · exact E.nn
  · rw [he]
    exact (E.int.comp_smul hc.ne').const_mul _
  rw [he,homogeneity _ _ hc]
  exact (mul_le_of_le_one_left (integral_nonneg (density_nn μ ν h))
    (Real.rpow_le_one hc.le hu (by positivity))).trans E.bound

lemma lift_dilation (γ : Measure (Space d × Space d)) [IsProbabilityMeasure γ]
    (hl : γ.fst = μ.map ((2:ℝ)⁻¹ • ·)) (hr : γ.snd = ν.map ((2:ℝ)⁻¹ • ·))
    (hi : Integrable (fun z => dist z.1 z.2 ^ p) γ)
    (he : (∫ z, dist z.1 z.2 ^ p ∂γ) ≤ K) :
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Integrable (fun z => dist z.1 z.2 ^ p) η ∧
      ∫ z, dist z.1 z.2 ^ p ∂η ≤ (2:ℝ)^p * K := by
  let f := fun z : Space d × Space d => ((2:ℝ) • z.1, (2:ℝ) • z.2)
  have hf : Measurable f := by unfold f; fun_prop
  have hd : Measurable (fun x : Space d => (2:ℝ) • x) := by fun_prop
  have hg : Measurable (fun z : Space d × Space d => dist z.1 z.2 ^ p) := by fun_prop
  refine ⟨γ.map f,⟨by rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,measure_univ]⟩,?_,?_,?_,?_⟩
  · rw [Measure.fst,Measure.map_map measurable_fst hf]
    change γ.map ((fun x => (2:ℝ) • x) ∘ Prod.fst) = μ
    rw [← Measure.map_map hd measurable_fst,← Measure.fst,hl,Measure.map_map hd (by fun_prop)]
    simp [Function.comp_def,smul_inv_smul₀]
  · rw [Measure.snd,Measure.map_map measurable_snd hf]
    change γ.map ((fun x => (2:ℝ) • x) ∘ Prod.snd) = ν
    rw [← Measure.map_map hd measurable_snd,← Measure.snd,hr,Measure.map_map hd (by fun_prop)]
    simp [Function.comp_def,smul_inv_smul₀]
  · rw [integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable]
    simpa [f,Function.comp_def,dist_smul₀,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) dist_nonneg]
      using hi.const_mul ((2:ℝ)^p)
  rw [integral_map hf.aemeasurable hg.aestronglyMeasurable]
  simp only [f,dist_smul₀,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) dist_nonneg,integral_const_mul]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end TruthMines.SobolevTransport
