-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RealCyclicHaar4

/-! # Full-measure centralizer chart on the native real general linear group -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "μ₄" => realMatrixMeasure 4
local notation "V4" => Fin 4 → ℝ

/-- The native product range is open, as witnessed through the actual
continuous group inversion on the invertible matrix locus. -/
theorem isOpen_centralizerProductRange4 (d : V4) : IsOpen (centralizerProductRange4 d) := by
  let S : Set RealGL4 := {g | (companionCentralizerLinear4 d (fun i => g⁻¹.val i 0)).det ≠ 0}
  have hcont : Continuous (fun g : RealGL4 => fun i => g⁻¹.val i 0) := by
    exact continuous_pi fun i => (continuous_apply 0).comp ((continuous_apply i).comp
      ((realGL_chart 4).continuous.comp continuous_inv))
  have hS : IsOpen S := isOpen_ne_fun
    ((companionCentralizerLinear4 d).toContinuousLinearMap.continuous.comp hcont).matrix_det continuous_const
  have hR : centralizerProductRange4 d = (fun g : RealGL4 => g.val) '' S := by
    ext g
    constructor
    · intro hg
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero g hg.1,?_ ,rfl⟩
      change (companionCentralizerLinear4 d (fun i =>
        (Matrix.GeneralLinearGroup.mkOfDetNeZero g hg.1)⁻¹.val i 0)).det ≠ 0
      rw [GeneralLinearGroup.coe_inv]
      exact hg.2
    · rintro ⟨g,hg,rfl⟩
      refine ⟨g.det_ne_zero,?_⟩
      simpa only [S,Set.mem_ofPred_eq,GeneralLinearGroup.coe_inv] using hg
  rw [hR]
  exact (realGL_chart 4).isOpenMap _ hS

theorem realGLWeighted_eq_smul_Haar4 : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
    realGLWeighted 4 = c • realGLHaar 4 := by
  obtain ⟨c,hfin,heq⟩ := exists_realGLHaar_eq_smul_matrixDensity 4
  let : IsHaarMeasure (realGLHaar 4) := realGLHaar_isHaar 4
  have hc : c ≠ 0 := by
    intro hz
    have h : realGLHaar 4 Set.univ = 0 := by rw [heq,hz,zero_smul]; simp
    exact (measure_pos_of_nonempty_interior (realGLHaar 4)
      (by simp : (interior (Set.univ : Set RealGL4)).Nonempty)).ne' h
  have h : realGLWeighted 4 = c⁻¹ • realGLHaar 4 := by
    rw [heq,smul_smul,ENNReal.inv_mul_cancel hc hfin,one_smul]
  exact ⟨c⁻¹,ENNReal.inv_ne_zero.mpr hfin,ENNReal.inv_ne_top.mpr hc,h⟩

theorem realGLWeighted_ac_Haar4 : realGLWeighted 4 ≪ realGLHaar 4 := by
  obtain ⟨c,_,_,h⟩ := realGLWeighted_eq_smul_Haar4
  rw [h]
  exact Measure.smul_absolutelyContinuous

/-- Left translation after inversion preserves the determinant-density measure. -/
theorem realGLWeighted_inv_left4 (S : RealGL4) :
    MeasurePreserving (fun g : RealGL4 => S*g⁻¹) (realGLWeighted 4) (realGLWeighted 4) := by
  let : IsHaarMeasure (realGLHaar 4) := realGLHaar_isHaar 4
  have hm : MeasurePreserving (fun g : RealGL4 => S*g⁻¹) (realGLHaar 4) (realGLHaar 4) :=
    (measurePreserving_mul_left (realGLHaar 4) S).comp (realGLHaar_inv_measurePreserving 4)
  obtain ⟨c,_,_,h⟩ := realGLWeighted_eq_smul_Haar4
  rw [h]
  exact ⟨hm.measurable,by rw [Measure.map_smul,hm.map_eq]; exact hm.measurable.aemeasurable⟩

/-- Almost everywhere in the determinant-density normalization itself,
not just in the compact-normalized Iwasawa Haar. -/
theorem ae_centralizerProductRange_weighted4 (d : V4) :
    ∀ᵐ g : RealGL4 ∂realGLWeighted 4, g.val ∈ centralizerProductRange4 d :=
  (ae_le_iff_absolutelyContinuous.mpr realGLWeighted_ac_Haar4) (ae_centralizerProductRange4 d)

/-- Nonnegative integration on the full native GL(4) unit group in the
cyclic-product coordinates. This includes the actual ambient Haar density
and is valid even before an integrability estimate has been established. -/
theorem centralizerProduct_weighted_lintegral4 (d : V4) (F : M4 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ g : RealGL4, F g.val ∂realGLWeighted 4) =
      ∫⁻ x in centralizerProductDomain4 d,
        ENNReal.ofReal (|(chartFrame4 x).det|⁻¹ ^ 3 *
          |(companionCentralizerLinear4 d (x 3)).det|⁻¹) * F (centralizerProductChart4 d x) ∂μ₄ := by
  let v : RealGL4 → M4 := fun g => g.val
  let S := centralizerProductRange4 d
  have hS : MeasurableSet S := (isOpen_centralizerProductRange4 d).measurableSet
  let D (A : M4) : ℝ≥0∞ := ENNReal.ofReal (|A.det|⁻¹ ^ 4)
  have hD : Measurable D := (continuous_id.matrix_det.abs.measurable.inv.pow_const 4).ennreal_ofReal
  have hE : ∀ g : RealGL4, realGLDensity g = D g.val := fun _ => rfl
  let G : M4 → ℝ≥0∞ := S.indicator (fun A => D A * F A)
  have hG : Measurable G := (hD.mul hF).indicator hS
  have h : (∫⁻ g : RealGL4, F g.val ∂realGLWeighted 4) =
      ∫⁻ A in S, D A * F A ∂μ₄ := by
    calc
      _ = ∫⁻ g : RealGL4, S.indicator F g.val ∂realGLWeighted 4 := by
        apply lintegral_congr_ae
        filter_upwards [ae_centralizerProductRange_weighted4 d] with g hg
        rw [Set.indicator_of_mem hg]
      _ = ∫⁻ g : RealGL4, G g.val ∂realGLAddMeasure 4 := by
        rw [realGLWeighted,lintegral_withDensity_eq_lintegral_mul]
        · apply lintegral_congr
          intro g
          change realGLDensity g * S.indicator F g.val = G g.val
          rw [hE]
          by_cases hg : g.val ∈ S
          · rw [Set.indicator_of_mem hg,show G g.val = D g.val * F g.val from Set.indicator_of_mem hg _]
          · rw [Set.indicator_of_notMem hg,show G g.val = 0 from Set.indicator_of_notMem hg _,mul_zero]
        · exact hD.comp (realGL_chart 4).continuous.measurable
        · exact (hF.indicator hS).comp (realGL_chart 4).continuous.measurable
      _ = ∫⁻ A in Set.range v, G A ∂μ₄ := by
        rw [← (realGL_chart 4).measurableEmbedding.lintegral_map,
          realGLAddMeasure,(realGL_chart 4).measurableEmbedding.map_comap]
      _ = ∫⁻ A in S, D A * F A ∂μ₄ := by
        change (∫⁻ A in Set.range v, S.indicator (fun A => D A * F A) A ∂μ₄) = _
        rw [lintegral_indicator hS,Measure.restrict_restrict hS,
          Set.inter_eq_left.mpr (show S ⊆ Set.range v from fun A hA =>
            ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A hA.1,rfl⟩)]
  rw [h]
  change (∫⁻ A in centralizerProductRange4 d, D A * F A ∂μ₄) = _
  rw [← centralizerProduct_image4]
  let N : NormedAddCommGroup M4 := Matrix.linftyOpNormedAddCommGroup
  let : @BorelSpace M4 N.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ :=
    inferInstanceAs (BorelSpace (Fin 4 → Fin 4 → ℝ))
  let : IsAddHaarMeasure (volume : Measure V4) := isAddHaarMeasure_volume_pi (Fin 4)
  let : @IsAddHaarMeasure M4 N.toAddCommGroup.toAddGroup
      N.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ μ₄ := by
    change IsAddHaarMeasure (Measure.pi (fun _ : Fin 4 => (volume : Measure V4)))
    infer_instance
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ₄
    (isOpen_centralizerProductDomain4 d).measurableSet
    (fun x hx => (centralizerProduct_hasFDerivAt4 d x hx).hasFDerivWithinAt)
    (centralizerProduct_injOn4 d)]
  apply setLIntegral_congr_fun (isOpen_centralizerProductDomain4 d).measurableSet
  intro x hx
  change ENNReal.ofReal |(centralizerProductDiff4 d x).det| *
    (D (centralizerProductChart4 d x) * F (centralizerProductChart4 d x)) = _
  rw [← mul_assoc,centralizerProduct_abs_det4 d x hx,show D (centralizerProductChart4 d x) =
    ENNReal.ofReal (|(chartFrame4 x).det * (companionCentralizerLinear4 d (x 3)).det|⁻¹ ^ 4) by
      dsimp only [D]
      rw [centralizerProductChart4,Matrix.det_mul],← ENNReal.ofReal_mul (by positivity),abs_mul]
  congr 2
  have hp := abs_ne_zero.mpr hx.1
  have ha := abs_ne_zero.mpr hx.2
  field_simp [hp,ha]

end TruthMines.Results.GL4BeyondEndoscopy
