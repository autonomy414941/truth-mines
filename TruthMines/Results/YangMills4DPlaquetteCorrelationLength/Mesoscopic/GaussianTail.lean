module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.GaussianMomentsAndWick
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian exponential control for a covariance row

The row norm is at most one. Thus a single standard normal integral
controls a coordinate, independently of the size of the underlying
noise space. No independence between different rows is needed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open ProbabilityTheory
open scoped ENNReal Real

/-- The one-dimensional integrable majorant. -/
def gaussMajorant (t : ℝ) := Real.exp (t ^ 2 / 4)

theorem majorant_continuous : Continuous gaussMajorant := by
  unfold gaussMajorant
  fun_prop

theorem majorant_integrable : Integrable gaussMajorant stdNormalMeasure := by
  rw [stdNormalMeasure, gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0),
    integrable_withDensity_iff (measurable_gaussianPDF _ _)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun x => gaussMajorant x * (gaussianPDF 0 1 x).toReal) =
      fun x => (Real.sqrt (2 * π))⁻¹ * Real.exp (-(1 / 4) * x ^ 2) := by
    funext x
    rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
    simp only [gaussMajorant, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  rw [he]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _

def majorantIntegral := ∫ x, gaussMajorant x ∂stdNormalMeasure

theorem majorant_nonneg : 0 ≤ majorantIntegral := integral_nonneg fun _ => (Real.exp_pos _).le

theorem coordinate_bound {ι : Type} [Fintype ι] {D : ℕ} (a : Fin D)
    {u : ι → ℝ} (hu : ∑ i, (u i) ^ 2 ≤ 1) :
    let P := stdNormalPi (ι × Fin D)
    let f := fun z => gaussMajorant (colorGaussianVec D u z a)
    Integrable f P ∧ (∫ z, f z ∂P) ≤ majorantIntegral := by
  intro P f
  let s := ∑ i, (u i) ^ 2
  let g := fun t : ℝ => Real.sqrt s * t
  let h := fun z => colorGaussianVec D u z a
  have hg : Continuous g := continuous_const.mul continuous_id
  have hh : Continuous h := by unfold h colorGaussianVec; fun_prop
  have hl : P.map h = stdNormalMeasure.map g := map_colorGaussian_coordinate D u a
  have hb (t : ℝ) : gaussMajorant (g t) ≤ gaussMajorant t := by
    apply Real.exp_le_exp.mpr
    unfold g
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) hu) (by norm_num)
  have hi : Integrable (gaussMajorant ∘ g) stdNormalMeasure :=
    majorant_integrable.mono' (majorant_continuous.comp hg).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Function.comp_apply, Real.norm_of_nonneg (show 0 ≤ gaussMajorant (g t) from (Real.exp_pos _).le)]
        exact hb t)
  have hm : Integrable gaussMajorant (P.map h) := by
    rw [hl, integrable_map_measure majorant_continuous.aestronglyMeasurable hg.aemeasurable]
    exact hi
  refine ⟨hm.comp_aemeasurable hh.aemeasurable, ?_⟩
  change (∫ z, gaussMajorant (h z) ∂P) ≤ _
  rw [← integral_map hh.aemeasurable majorant_continuous.aestronglyMeasurable, hl,
    integral_map hg.aemeasurable majorant_continuous.aestronglyMeasurable]
  exact integral_mono hi majorant_integrable hb

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
