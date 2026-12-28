-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CenterShell4
public import TruthMines.Results.GL4BeyondEndoscopy.RealOrbitalFrameFormula4

/-! # Integrable determinant-shell trace on entrywise real matrices

The genuine center quotient of an admissible smooth test is integrable
by compact support and finite mass on compacts. Its exact thick-shell
pullback is then integrable with the actual determinant density, which
transports to the ordinary matrix Lebesgue measure. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ

theorem admissibleArchTest4_continuous (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f) :
    Continuous f := by
  obtain ⟨F,hF,hfg⟩ := hf.smooth_ext
  rw [show f = F ∘ (fun g : RealGL4 => g.val) from funext hfg]
  exact hF.continuousOn.comp_continuous (realGL_chart 4).continuous (fun g => g.det_ne_zero)

theorem archCenterQuotient_finiteOnCompacts4 : IsFiniteMeasureOnCompacts archCenterQuotientMeasure4 := by
  let : LocallyCompactSpace M4 := inferInstanceAs (LocallyCompactSpace (Fin 4 → Fin 4 → ℝ))
  let : LocallyCompactSpace RealGL4 := (realGL_chart 4).locallyCompactSpace
  let : SecondCountableTopology RealGL4 := generalLinearGroup_secondCountable 4
  let hClosed := posCenterSubgroup4_isClosed
  let : IsClosed (posCenterSubgroup4 : Set RealGL4) := hClosed
  let : PolishSpace RealGL4 := polish_of_lcsc_group RealGL4
  let : BorelSpace (RealGL4 ⧸ posCenterSubgroup4) := CosetSpace.borelSpace
  let : LocallyCompactSpace posCenterSubgroup4 := hClosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : BorelSpace posCenterSubgroup4 := Subtype.borelSpace _
  let μ₀ : Measure posCenterSubgroup4 := Measure.haar
  let B : Set posCenterSubgroup4 := {z | z.val.val.det ∈ Icc (1:ℝ) (Real.exp 1)}
  let cz := Place.positiveOrOne (1*(μ₀.real B)⁻¹)
  let η : Measure posCenterSubgroup4 := ENNReal.ofReal cz • μ₀
  let : IsHaarMeasure η := Measure.IsHaarMeasure.smul μ₀
    (ENNReal.ofReal_pos.mpr (Place.positiveOrOne_pos _)).ne' ENNReal.ofReal_ne_top
  have hComm : ∀ x y : posCenterSubgroup4, x*y = y*x := by
    rintro ⟨_,a,_,rfl⟩ ⟨_,b,_,rfl⟩
    apply Subtype.ext
    simp only [Subgroup.coe_mul,← map_mul,mul_comm]
  let : IsMulRightInvariant η := ⟨fun g => by
    have hL : Measure.map (g * ·) η = η := map_mul_left_eq_self η g
    have hEq : (· * g : posCenterSubgroup4 → posCenterSubgroup4) = (g * ·) := funext fun x => hComm x g
    rwa [hEq]⟩
  let : IsHaarMeasure (realGLWeighted 4) := realGLWeighted4_isHaar
  change IsFiniteMeasureOnCompacts (TruthMines.Core.MeasureTheory.Weil.quotientMeasureLCSC
    posCenterSubgroup4 (realGLWeighted 4) η hClosed)
  exact TruthMines.Core.MeasureTheory.Weil.quotientMeasureLCSC_finiteOnCompacts
    posCenterSubgroup4 (realGLWeighted 4) η hClosed

def groupDetShell4 : Set RealGL4 := {g | |g.val.det| ∈ Icc (1:ℝ) (Real.exp 1)}
def matrixDetShell4 : Set M4 := {A | |A.det| ∈ Icc (1:ℝ) (Real.exp 1)}

theorem measurableSet_groupDetShell4 : MeasurableSet groupDetShell4 :=
  ((realGL_chart 4).continuous.matrix_det.abs.measurable) measurableSet_Icc

theorem measurableSet_matrixDetShell4 : MeasurableSet matrixDetShell4 :=
  continuous_id.matrix_det.abs.measurable measurableSet_Icc

theorem admissibleArchTest4_integrable_detShell (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f) :
    IntegrableOn f groupDetShell4 (realGLWeighted 4) := by
  let : LocallyCompactSpace M4 := inferInstanceAs (LocallyCompactSpace (Fin 4 → Fin 4 → ℝ))
  let : LocallyCompactSpace RealGL4 := (realGL_chart 4).locallyCompactSpace
  let : SecondCountableTopology RealGL4 := generalLinearGroup_secondCountable 4
  let : IsClosed (posCenterSubgroup4 : Set RealGL4) := posCenterSubgroup4_isClosed
  let : PolishSpace RealGL4 := polish_of_lcsc_group RealGL4
  let : BorelSpace (RealGL4 ⧸ posCenterSubgroup4) := CosetSpace.borelSpace
  let : IsFiniteMeasureOnCompacts archCenterQuotientMeasure4 := archCenterQuotient_finiteOnCompacts4
  let F := descend posCenterSubgroup4 f hf.center_inv
  have hC : Continuous F := Continuous.quotient_lift
    ((admissibleArchTest4_continuous f hf).comp continuous_inv) _
  have hI : Integrable F archCenterQuotientMeasure4 := hC.integrable_of_hasCompactSupport hf.compact_mod_center
  rw [archCenterQuotientMeasure4_eq_detShell] at hI
  have hm : AEMeasurable (inverseCoset posCenterSubgroup4) ((realGLWeighted 4).restrict groupDetShell4) :=
    (measurable_inverseCoset posCenterSubgroup4).aemeasurable
  have hI' := (integrable_map_measure hC.measurable.aestronglyMeasurable hm).mp hI
  change Integrable (F ∘ inverseCoset posCenterSubgroup4) ((realGLWeighted 4).restrict groupDetShell4) at hI'
  have he : F ∘ inverseCoset posCenterSubgroup4 = f := funext (descend_inverseCoset posCenterSubgroup4 f hf.center_inv)
  rwa [he] at hI'

/-- Real entry-density test on the genuine determinant shell, zero
off the shell. This agrees with the pullback of the actual test on GL₄. -/
def trivialTraceEntryIntegrand4 (f : RealGL4 → ℂ) (A : M4) : ℂ :=
  if A ∈ matrixDetShell4 then (|A.det|⁻¹ ^ 4 : ℝ) • f (unitsOfMatrix4 A) else 0

theorem measurable_trivialTraceEntryIntegrand4 (f : RealGL4 → ℂ) (hf : Measurable f) :
    Measurable (trivialTraceEntryIntegrand4 f) :=
  Measurable.ite measurableSet_matrixDetShell4
    ((continuous_id.matrix_det.abs.measurable.inv.pow_const 4).smul (hf.comp measurable_unitsOfMatrix4))
    measurable_const

theorem unitsOfMatrix4_group_val (g : RealGL4) : unitsOfMatrix4 g.val = g := by
  apply Units.ext
  exact unitsOfMatrix4_val _ g.det_ne_zero

theorem trivialTraceEntryIntegrand4_integrable (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f) :
    Integrable (trivialTraceEntryIntegrand4 f) (realMatrixMeasure 4) := by
  have hm : Measurable f := (admissibleArchTest4_continuous f hf).measurable
  have hI : Integrable (groupDetShell4.indicator f) (realGLWeighted 4) :=
    (integrable_indicator_iff measurableSet_groupDetShell4).mpr (admissibleArchTest4_integrable_detShell f hf)
  rw [realGLWeighted] at hI
  have hI' := (integrable_withDensity_iff_integrable_smul'
    (realGLDensity_measurable 4) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hI
  have hpt (g : RealGL4) : (realGLDensity g).toReal • groupDetShell4.indicator f g =
      trivialTraceEntryIntegrand4 f g.val := by
    by_cases hg : g ∈ groupDetShell4
    · rw [Set.indicator_of_mem hg,trivialTraceEntryIntegrand4,ite_eq_left
        (show g.val ∈ matrixDetShell4 from hg),unitsOfMatrix4_group_val,realGLDensity,
        ENNReal.toReal_ofReal (by positivity)]
    · rw [Set.indicator_of_notMem hg,smul_zero,trivialTraceEntryIntegrand4,
        ite_eq_right (show g.val ∉ matrixDetShell4 from hg)]
  have hIg : Integrable (fun g : RealGL4 => trivialTraceEntryIntegrand4 f g.val) (realGLAddMeasure 4) :=
    hI'.congr (Filter.Eventually.of_forall hpt)
  let v : RealGL4 → M4 := fun g => g.val
  have hmap : (realGLAddMeasure 4).map v = (realMatrixMeasure 4).restrict (Set.range v) :=
    (realGL_chart 4).measurableEmbedding.map_comap (realMatrixMeasure 4)
  have hM : IntegrableOn (trivialTraceEntryIntegrand4 f) (Set.range v) (realMatrixMeasure 4) := by
    rw [IntegrableOn,← hmap]
    exact (integrable_map_measure (measurable_trivialTraceEntryIntegrand4 f hm).aestronglyMeasurable
      (realGL_chart 4).measurableEmbedding.measurable.aemeasurable).mpr hIg
  have hInd : (Set.range v).indicator (trivialTraceEntryIntegrand4 f) = trivialTraceEntryIntegrand4 f := by
    funext A
    by_cases hA : A ∈ Set.range v
    · exact Set.indicator_of_mem hA _
    · rw [Set.indicator_of_notMem hA,trivialTraceEntryIntegrand4]
      symm
      apply ite_eq_right
      intro h
      have hdet : A.det ≠ 0 := abs_ne_zero.mp (ne_of_gt (zero_lt_one.trans_le h.1))
      exact hA ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet,rfl⟩
  rw [← hInd]
  exact (integrable_indicator_iff (realGL_chart 4).measurableEmbedding.measurableSet_range).mpr hM

theorem archTrivialTrace4_eq_entryShell (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f) :
    archTrivialTrace4 f = ∫ A, trivialTraceEntryIntegrand4 f A ∂realMatrixMeasure 4 := by
  rw [archTrivialTrace4_eq_detShell f hf]
  change (∫ g in groupDetShell4, f g ∂realGLWeighted 4) = _
  rw [← integral_indicator measurableSet_groupDetShell4]
  have he (g : RealGL4) : groupDetShell4.indicator f g =
      (|g.val.det|^4 : ℝ) • trivialTraceEntryIntegrand4 f g.val := by
    by_cases hg : g ∈ groupDetShell4
    · rw [Set.indicator_of_mem hg,trivialTraceEntryIntegrand4,ite_eq_left
        (show g.val ∈ matrixDetShell4 from hg),unitsOfMatrix4_group_val,smul_smul,inv_pow,
        mul_inv_cancel₀ (pow_ne_zero _ (abs_ne_zero.mpr g.det_ne_zero)),one_smul]
    · rw [Set.indicator_of_notMem hg,trivialTraceEntryIntegrand4,ite_eq_right
        (show g.val ∉ matrixDetShell4 from hg),smul_zero]
  rw [show groupDetShell4.indicator f = _ from funext he,realGLWeighted_integral_matrix]
  rw [← integral_indicator (realGL_chart 4).measurableEmbedding.measurableSet_range]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun A => by
    by_cases hA : A ∈ Set.range (fun g : RealGL4 => g.val)
    · exact Set.indicator_of_mem hA _
    · rw [Set.indicator_of_notMem hA,trivialTraceEntryIntegrand4]
      symm
      apply ite_eq_right
      intro h
      have hdet : A.det ≠ 0 := abs_ne_zero.mp (ne_of_gt (zero_lt_one.trans_le h.1))
      exact hA ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet,rfl⟩

end TruthMines.Results.GL4BeyondEndoscopy
