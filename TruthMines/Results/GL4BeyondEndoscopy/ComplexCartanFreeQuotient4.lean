-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.TwoBlockRadialHaar4
public import TruthMines.Results.GL4BeyondEndoscopy.CartanPositiveShells4
public import TruthMines.Results.GL4BeyondEndoscopy.CartanFrameMeasure4

/-! # True mixed and elliptic quotient measures in noncompact free coordinates -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Matrix Filter
open scoped Classical ENNReal Matrix BigOperators
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "G2" => TruthMines.Core.LinearAlgebra.GeneralLinear.Gn 2 ℝ
local notation "K2" => orthInGL 2
local notation "K4" => orthInGL 4
local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "P2" => positiveDiagonal 2
local notation "Yₛ" => ℝ×K2
local notation "Y𝚌" => PositiveScalar4×(ℝ×K2)
local notation "Z" => M2×K4

abbrev mixedFreeSpace4 := (Yₛ×Y𝚌)×Z
abbrev ellipticFreeSpace4 := (Y𝚌×Y𝚌)×Z

def mixedFreeMeasure4 : Measure mixedFreeSpace4 :=
  (splitBlockFreeMeasure4.prod complexBlockFreeMeasure4).prod blockCrossHaar4

def ellipticFreeMeasure4 : Measure ellipticFreeSpace4 :=
  (complexBlockFreeMeasure4.prod complexBlockFreeMeasure4).prod blockCrossHaar4

def mixedFreeGL4 (p : mixedFreeSpace4) : RealGL4 :=
  realBlockDiag4 (splitBlockFree4 p.1.1) (complexBlockFree4 p.1.2)*
    realCrossUnipotent4 p.2.1*p.2.2.val

def ellipticFreeGL4 (p : ellipticFreeSpace4) : RealGL4 :=
  realBlockDiag4 (complexBlockFree4 p.1.1) (complexBlockFree4 p.1.2)*
    realCrossUnipotent4 p.2.1*p.2.2.val

private theorem measurable_blockFree4 {Y₁ Y₂ : Type*}
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] (f : Y₁→G2) (g : Y₂→G2)
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun p : (Y₁×Y₂)×Z=>realBlockDiag4 (f p.1.1) (g p.1.2)*
      realCrossUnipotent4 p.2.1*p.2.2.val) := by
  let T : (Y₁×Y₂)×Z→(G2×G2)×Z := fun p=>((f p.1.1,g p.1.2),p.2)
  have hT₁ : Measurable (fun p : (Y₁×Y₂)×Z=>f p.1.1) := hf.comp (measurable_fst.comp measurable_fst)
  have hT₂ : Measurable (fun p : (Y₁×Y₂)×Z=>g p.1.2) := hg.comp (measurable_snd.comp measurable_fst)
  have hT : Measurable T := (hT₁.prodMk hT₂).prodMk measurable_snd
  change Measurable (twoBlockHaarMap4 ∘ T)
  exact measurable_twoBlockHaarMap4.comp hT

theorem measurable_mixedFreeGL4 : Measurable mixedFreeGL4 :=
  measurable_blockFree4 splitBlockFree4 complexBlockFree4 splitBlockFree4_continuous.measurable
    complexBlockFree4_continuous.measurable

theorem measurable_ellipticFreeGL4 : Measurable ellipticFreeGL4 :=
  measurable_blockFree4 complexBlockFree4 complexBlockFree4 complexBlockFree4_continuous.measurable
    complexBlockFree4_continuous.measurable

private theorem mixedWeighted_fac4 (F : RealGL4→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ g,F g ∂realGLWeighted 4)=(ENNReal.ofReal (2*Real.pi^4)*16)*
      ∫⁻ y,∫⁻ r,F ((mixedPositiveRadial4 r).val*mixedFreeGL4 y)
        ∂splitBlockRadialMeasure4.prod positiveScalarHaar4 ∂mixedFreeMeasure4 := by
  let : IsProbabilityMeasure (realCompactHaar 2) := realCompactHaar_isProbability 2
  let : SigmaFinite positiveScalarLebesgue4 := positiveScalarLebesgue4_sigmaFinite
  let : SigmaFinite positiveScalarHaar4 := positiveScalarHaar4_sigmaFinite
  let : SigmaFinite splitBlockRadialMeasure4 := splitBlockRadialMeasure4_sigmaFinite
  let : SigmaFinite splitBlockFreeMeasure4 := inferInstanceAs
    (SigmaFinite ((volume:Measure ℝ).prod (realCompactHaar 2)))
  let : SigmaFinite complexBlockFreeMeasure4 := inferInstanceAs
    (SigmaFinite (positiveScalarLebesgue4.prod splitBlockFreeMeasure4))
  simp_rw [mixedPositiveRadial4_val,mixedFreeGL4,mixedFreeMeasure4]
  exact realGLWeighted_blockRadial4 splitBlockRadialMeasure4 splitBlockFreeMeasure4
    positiveScalarHaar4 complexBlockFreeMeasure4
    positiveDiagonalGL splitBlockFree4 scalarBlockGL2_4 complexBlockFree4
    continuous_positiveDiagonalGL_ANK.measurable splitBlockFree4_continuous.measurable
    scalarBlockGL2_4_continuous.measurable complexBlockFree4_continuous.measurable
    realGLHaar_splitBlockMeasure4 realGLHaar_complexBlockMeasure4 F hF

private theorem ellipticWeighted_fac4 (F : RealGL4→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ g,F g ∂realGLWeighted 4)=(ENNReal.ofReal (2*Real.pi^4)*16)*
      ∫⁻ y,∫⁻ r,F ((ellipticPositiveRadial4 r).val*ellipticFreeGL4 y)
        ∂positiveScalarHaar4.prod positiveScalarHaar4 ∂ellipticFreeMeasure4 := by
  let : IsProbabilityMeasure (realCompactHaar 2) := realCompactHaar_isProbability 2
  let : SigmaFinite positiveScalarLebesgue4 := positiveScalarLebesgue4_sigmaFinite
  let : SigmaFinite positiveScalarHaar4 := positiveScalarHaar4_sigmaFinite
  let : SigmaFinite splitBlockFreeMeasure4 := inferInstanceAs
    (SigmaFinite ((volume:Measure ℝ).prod (realCompactHaar 2)))
  let : SigmaFinite complexBlockFreeMeasure4 := inferInstanceAs
    (SigmaFinite (positiveScalarLebesgue4.prod splitBlockFreeMeasure4))
  simp_rw [ellipticPositiveRadial4_val,ellipticFreeGL4,ellipticFreeMeasure4]
  exact realGLWeighted_blockRadial4 positiveScalarHaar4 complexBlockFreeMeasure4
    positiveScalarHaar4 complexBlockFreeMeasure4
    scalarBlockGL2_4 complexBlockFree4 scalarBlockGL2_4 complexBlockFree4
    scalarBlockGL2_4_continuous.measurable complexBlockFree4_continuous.measurable
    scalarBlockGL2_4_continuous.measurable complexBlockFree4_continuous.measurable
    realGLHaar_complexBlockMeasure4 realGLHaar_complexBlockMeasure4 F hF

/-- Quotient Haar at every genuinely regular mixed quartic. The shell
normalization leaves both compact groups and all free cross entries. -/
theorem mixedTorusQuotientMeasure4_eq_blockFree (u v : ℝˣ) (z : ℂˣ) (b : Fin 3→ℝ) (c : ℝ)
    (hD : quarticDiscPoly b c≠0)
    (ht : (mixedTorusHom4 (u,v,z)).val.charpoly=steinbergCharPoly 4 b c) :
    mixedTorusQuotientMeasure4 =
      ((ENNReal.ofReal (8*Real.pi))⁻¹*(ENNReal.ofReal (2*Real.pi^4)*16)*(2:ℝ≥0∞)⁻¹) •
        Measure.map (fun y=>inverseCoset mixedTorus4 (mixedFreeGL4 y)) mixedFreeMeasure4 := by
  let d := quarticCompanionCoeff4 b c
  let hd := mixedEvaluation_data4 (u:ℝ) (v:ℝ) (z:ℂ) b c ht hD
  let S := Matrix.GeneralLinearGroup.mkOfDetNeZero (mixedEvaluation4 (u:ℝ) (v:ℝ) (z:ℂ)) hd.1
  let t : mixedTorus4 := ⟨mixedTorusHom4 (u,v,z),⟨(u,v,z),rfl⟩⟩
  have hs : S.val*companionMatrix4 d=t.val.val*S.val := hd.2.1
  let hmem := mixedCartan_contains_conjugated4 u v z d S hs
  let hcomm := cartan_conjugated_commutes4 mixedTorus4 t d S mixedTorus_comm4 hs
  have hρ : (splitBlockRadialMeasure4.prod positiveScalarHaar4) univ≠0 := by
    have h := (mixedPositiveRadial4_shell (1:mixedTorus4)).2
    intro hz
    have hn : (splitBlockRadialMeasure4.prod positiveScalarHaar4) {p | mixedPositiveRadial4 p*(1:mixedTorus4)∈mixedShell4}=0 := measure_mono_null (subset_univ _) hz
    rw [h] at hn
    norm_num at hn
  apply Measure.ext_of_lintegral
  intro F hF
  change (∫⁻ q,F q ∂realQuotientMeasureAbelian4 mixedTorus4 isClosed_mixedTorus4 mixedTorus_comm4 mixedShell4 (8*Real.pi))=_
  have hm : Measurable (fun y=>inverseCoset mixedTorus4 (mixedFreeGL4 y)) :=
    (measurable_inverseCoset mixedTorus4).comp measurable_mixedFreeGL4
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hF hm]
  exact realCartan_radial_lintegral4 mixedTorus4 isClosed_mixedTorus4 mixedTorus_comm4
    mixedShell4 isCompact_mixedShell4 mixedShell4_interior_nonempty _ (by positivity)
    (cartanProductChartDomain4 d S) (isOpen_cartanProductChartDomain4 d S).measurableSet
    (ae_cartanProductChartDomain4 d S) (cartanProductChartDomain_stable4 mixedTorus4 d S hcomm)
    (cartanCentralizerCoordinate4 mixedTorus4 d S hmem)
    (measurable_cartanCentralizerCoordinate4 mixedTorus4 d S hmem)
    (cartanCentralizerCoordinate_mul4 mixedTorus4 d S hcomm hmem)
    mixedFreeGL4 measurable_mixedFreeGL4 mixedPositiveRadial4 mixedFreeMeasure4
    (splitBlockRadialMeasure4.prod positiveScalarHaar4) hρ _ _ (by positivity)
    mixedWeighted_fac4 mixedPositiveRadial4_shell F hF

/-- Quotient Haar at every genuinely regular elliptic quartic. -/
theorem ellipticTorusQuotientMeasure4_eq_blockFree (z w : ℂˣ) (b : Fin 3→ℝ) (c : ℝ)
    (hD : quarticDiscPoly b c≠0)
    (ht : (ellipticTorusHom4 (z,w)).val.charpoly=steinbergCharPoly 4 b c) :
    ellipticTorusQuotientMeasure4 =
      ((ENNReal.ofReal (4*Real.pi^2))⁻¹*(ENNReal.ofReal (2*Real.pi^4)*16)*(4:ℝ≥0∞)⁻¹) •
        Measure.map (fun y=>inverseCoset ellipticTorus4 (ellipticFreeGL4 y)) ellipticFreeMeasure4 := by
  let d := quarticCompanionCoeff4 b c
  let hd := ellipticEvaluation_data4 (z:ℂ) (w:ℂ) b c ht hD
  let S := Matrix.GeneralLinearGroup.mkOfDetNeZero (ellipticEvaluation4 (z:ℂ) (w:ℂ)) hd.1
  let t : ellipticTorus4 := ⟨ellipticTorusHom4 (z,w),⟨(z,w),rfl⟩⟩
  have hs : S.val*companionMatrix4 d=t.val.val*S.val := hd.2.1
  let hmem := ellipticCartan_contains_conjugated4 z w d S hs
  let hcomm := cartan_conjugated_commutes4 ellipticTorus4 t d S ellipticTorus_comm4 hs
  have hρ : (positiveScalarHaar4.prod positiveScalarHaar4) univ≠0 := by
    have h := (ellipticPositiveRadial4_shell (1:ellipticTorus4)).2
    intro hz
    have hn : (positiveScalarHaar4.prod positiveScalarHaar4) {p | ellipticPositiveRadial4 p*(1:ellipticTorus4)∈ellipticShell4}=0 := measure_mono_null (subset_univ _) hz
    rw [h] at hn
    norm_num at hn
  apply Measure.ext_of_lintegral
  intro F hF
  change (∫⁻ q,F q ∂realQuotientMeasureAbelian4 ellipticTorus4 isClosed_ellipticTorus4 ellipticTorus_comm4 ellipticShell4 (4*Real.pi^2))=_
  have hm : Measurable (fun y=>inverseCoset ellipticTorus4 (ellipticFreeGL4 y)) :=
    (measurable_inverseCoset ellipticTorus4).comp measurable_ellipticFreeGL4
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hF hm]
  exact realCartan_radial_lintegral4 ellipticTorus4 isClosed_ellipticTorus4 ellipticTorus_comm4
    ellipticShell4 isCompact_ellipticShell4 ellipticShell4_interior_nonempty _ (by positivity)
    (cartanProductChartDomain4 d S) (isOpen_cartanProductChartDomain4 d S).measurableSet
    (ae_cartanProductChartDomain4 d S) (cartanProductChartDomain_stable4 ellipticTorus4 d S hcomm)
    (cartanCentralizerCoordinate4 ellipticTorus4 d S hmem)
    (measurable_cartanCentralizerCoordinate4 ellipticTorus4 d S hmem)
    (cartanCentralizerCoordinate_mul4 ellipticTorus4 d S hcomm hmem)
    ellipticFreeGL4 measurable_ellipticFreeGL4 ellipticPositiveRadial4 ellipticFreeMeasure4
    (positiveScalarHaar4.prod positiveScalarHaar4) hρ _ _ (by positivity)
    ellipticWeighted_fac4 ellipticPositiveRadial4_shell F hF

end TruthMines.Results.GL4BeyondEndoscopy
