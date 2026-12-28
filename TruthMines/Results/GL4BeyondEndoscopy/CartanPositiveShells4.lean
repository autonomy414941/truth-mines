-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RankTwoRadialHaar4
public import TruthMines.Results.GL4BeyondEndoscopy.CartanShellTopology4

/-! # Exact positive radial shell masses for the mixed and elliptic Cartans -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Matrix
open scoped Classical ENNReal Matrix BigOperators
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.LinearAlgebra.GeneralLinear

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "P2" => positiveDiagonal 2

theorem splitBlockRadialMeasure4_map :
    Measure.map positivePairChart2 splitBlockRadialMeasure4=positiveScalarHaar4.prod positiveScalarHaar4 := by
  let : SigmaFinite positiveScalarLebesgue4 := positiveScalarLebesgue4_sigmaFinite
  let : SigmaFinite positiveScalarHaar4 := positiveScalarHaar4_sigmaFinite
  let : SigmaFinite (positiveDiagonalLebesgue 2) := positiveDiagonalLebesgue_sigmaFinite4 2
  let : SigmaFinite splitBlockRadialMeasure4 := splitBlockRadialMeasure4_sigmaFinite
  have hd : Measurable (fun r : PositiveScalar4=>ENNReal.ofReal r.val⁻¹) :=
    measurable_subtype_coe.inv.ennreal_ofReal
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF positivePairChart2_measurable,splitBlockRadialMeasure4,
    positiveScalarHaar4,prod_withDensity hd hd]
  change (∫⁻ a,(F ∘ positivePairChart2) a ∂(positiveDiagonalLebesgue 2).withDensity positiveTorusDensityANK)=_
  have hdd : Measurable (fun p : PositiveScalar4×PositiveScalar4=>
      ENNReal.ofReal p.1.val⁻¹*ENNReal.ofReal p.2.val⁻¹) := (hd.comp measurable_fst).mul (hd.comp measurable_snd)
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_positiveTorusDensityANK
    (hF.comp positivePairChart2_measurable),lintegral_withDensity_eq_lintegral_mul _ hdd hF]
  let G (p : PositiveScalar4×PositiveScalar4) :=
    ENNReal.ofReal p.1.val⁻¹*ENNReal.ofReal p.2.val⁻¹*F p
  have hG : Measurable G := ((hd.comp measurable_fst).mul (hd.comp measurable_snd)).mul hF
  change _=(∫⁻ p,G p ∂positiveScalarLebesgue4.prod positiveScalarLebesgue4)
  rw [←positivePairChart2_preserving.lintegral_comp hG]
  apply lintegral_congr
  intro a
  change positiveTorusDensityANK a*F (positivePairChart2 a)=G (positivePairChart2 a)
  dsimp [G,positivePairChart2,positiveTorusDensityANK]
  rw [Fin.prod_univ_two,ENNReal.ofReal_mul (inv_nonneg.mpr (a.property 0).le)]

theorem splitBlockRadialMeasure4_shell (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    splitBlockRadialMeasure4 {r : P2 | r.val 0*a∈Icc (1:ℝ) (Real.exp 1) ∧
          r.val 1*b∈Icc (1:ℝ) (Real.exp 1)}=1 := by
  let U := {r : PositiveScalar4 | r.val*a∈Icc (1:ℝ) (Real.exp 1)}
  let W := {r : PositiveScalar4 | r.val*b∈Icc (1:ℝ) (Real.exp 1)}
  have hU : MeasurableSet U := (measurable_subtype_coe.mul_const a) measurableSet_Icc
  have hW : MeasurableSet W := (measurable_subtype_coe.mul_const b) measurableSet_Icc
  change splitBlockRadialMeasure4 (positivePairChart2 ⁻¹' (U ×ˢ W))=_
  rw [←Measure.map_apply positivePairChart2_measurable (hU.prod hW),splitBlockRadialMeasure4_map]
  let : SigmaFinite positiveScalarHaar4 := positiveScalarHaar4_sigmaFinite
  rw [Measure.prod_prod,positiveScalarHaar4_scaledShell a ha,positiveScalarHaar4_scaledShell b hb,one_mul]

def positiveComplexUnit4 (r : PositiveScalar4) : ℂˣ :=
  Units.mk0 (r.val:ℂ) (Complex.ofReal_ne_zero.mpr r.property.ne')

def mixedPositiveRadial4 (p : P2×PositiveScalar4) : mixedTorus4 :=
  let w : ℝˣ × ℝˣ × ℂˣ :=
    (Units.mk0 (p.1.val 0) (p.1.property 0).ne',
      Units.mk0 (p.1.val 1) (p.1.property 1).ne',positiveComplexUnit4 p.2)
  ⟨mixedTorusHom4 w,⟨w,rfl⟩⟩

def ellipticPositiveRadial4 (p : PositiveScalar4×PositiveScalar4) : ellipticTorus4 :=
  let w := (positiveComplexUnit4 p.1,positiveComplexUnit4 p.2)
  ⟨ellipticTorusHom4 w,⟨w,rfl⟩⟩

theorem mixedPositiveRadial4_val (p : P2×PositiveScalar4) :
    (mixedPositiveRadial4 p).val=realBlockDiag4 (positiveDiagonalGL p.1) (scalarBlockGL2_4 p.2) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> try rfl
  change -((p.2.val:ℂ).im)=0
  simp

theorem ellipticPositiveRadial4_val (p : PositiveScalar4×PositiveScalar4) :
    (ellipticPositiveRadial4 p).val=realBlockDiag4 (scalarBlockGL2_4 p.1) (scalarBlockGL2_4 p.2) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> try rfl
  · change -((p.1.val:ℂ).im)=0
    simp
  · change -((p.2.val:ℂ).im)=0
    simp

theorem mixedPositiveRadial4_continuous : Continuous mixedPositiveRadial4 := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  change Continuous (fun p=>(mixedPositiveRadial4 p).val)
  simp_rw [mixedPositiveRadial4_val]
  exact realBlockDiag_continuous4.comp
    ((continuous_positiveDiagonalGL_ANK.comp continuous_fst).prodMk
      (scalarBlockGL2_4_continuous.comp continuous_snd))

theorem ellipticPositiveRadial4_continuous : Continuous ellipticPositiveRadial4 := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  change Continuous (fun p=>(ellipticPositiveRadial4 p).val)
  simp_rw [ellipticPositiveRadial4_val]
  exact realBlockDiag_continuous4.comp
    ((scalarBlockGL2_4_continuous.comp continuous_fst).prodMk
      (scalarBlockGL2_4_continuous.comp continuous_snd))

private theorem scalar_complex_normSquare4 (r : ℝ) (z : ℂ) :
    ((r:ℂ)*z).re^2+((r:ℂ)*z).im^2=r^2*‖z‖^2 := by
  calc
    _ = Complex.normSq ((r:ℂ)*z) := by rw [Complex.normSq_apply,pow_two,pow_two]
    _ = _ := by rw [←Complex.sq_norm,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

theorem mixedPositiveRadial4_shell (u : mixedTorus4) :
    MeasurableSet {p | mixedPositiveRadial4 p*u∈mixedShell4} ∧
      (splitBlockRadialMeasure4.prod positiveScalarHaar4) {p | mixedPositiveRadial4 p*u∈mixedShell4}=
        (2:ℝ≥0∞)⁻¹ := by
  let : SigmaFinite positiveScalarHaar4 := positiveScalarHaar4_sigmaFinite
  refine ⟨(mixedPositiveRadial4_continuous.mul continuous_const).measurable isCompact_mixedShell4.measurableSet,?_⟩
  rcases u with ⟨_,⟨a,b,z⟩,rfl⟩
  let A := {r : P2 | r.val 0*|(a:ℝ)|∈Icc (1:ℝ) (Real.exp 1) ∧
      r.val 1*|(b:ℝ)|∈Icc (1:ℝ) (Real.exp 1)}
  let Z := {r : PositiveScalar4 | r.val^2*‖(z:ℂ)‖^2∈Icc (1:ℝ) (Real.exp 1)}
  have hset : {p | mixedPositiveRadial4 p*⟨mixedTorusHom4 (a,b,z),⟨(a,b,z),rfl⟩⟩∈mixedShell4} =
      A ×ˢ Z := by
    ext p
    change (_ : Prop) ↔ p.1∈A ∧ p.2∈Z
    unfold mixedPositiveRadial4 mixedShell4
    simp only [mem_setOf_eq,Subgroup.coe_mul,←map_mul,Units.val_mul]
    change |p.1.val 0*(a:ℝ)|∈Icc (1:ℝ) (Real.exp 1) ∧
      |p.1.val 1*(b:ℝ)|∈Icc (1:ℝ) (Real.exp 1) ∧
        (((p.2.val:ℂ)*z.val).re)^2+(((p.2.val:ℂ)*z.val).im)^2∈Icc (1:ℝ) (Real.exp 1) ↔ _
    rw [abs_mul,abs_of_pos (p.1.property 0),abs_mul,abs_of_pos (p.1.property 1)]
    rw [scalar_complex_normSquare4]
    change (_ ∧ _ ∧ _)↔((_∧_)∧_)
    tauto
  rw [hset,Measure.prod_prod,show splitBlockRadialMeasure4 A=1 from
    splitBlockRadialMeasure4_shell _ _ (abs_pos.mpr a.ne_zero) (abs_pos.mpr b.ne_zero),
    show positiveScalarHaar4 Z=(2:ℝ≥0∞)⁻¹ from
      positiveScalarHaar4_squaredShell _ (pow_pos (norm_pos_iff.mpr z.ne_zero) _),one_mul]

theorem ellipticPositiveRadial4_shell (u : ellipticTorus4) :
    MeasurableSet {p | ellipticPositiveRadial4 p*u∈ellipticShell4} ∧
      (positiveScalarHaar4.prod positiveScalarHaar4) {p | ellipticPositiveRadial4 p*u∈ellipticShell4}=
        (4:ℝ≥0∞)⁻¹ := by
  let : SigmaFinite positiveScalarHaar4 := positiveScalarHaar4_sigmaFinite
  refine ⟨(ellipticPositiveRadial4_continuous.mul continuous_const).measurable isCompact_ellipticShell4.measurableSet,?_⟩
  rcases u with ⟨_,⟨z,w⟩,rfl⟩
  let Z := {r : PositiveScalar4 | r.val^2*‖(z:ℂ)‖^2∈Icc (1:ℝ) (Real.exp 1)}
  let W := {r : PositiveScalar4 | r.val^2*‖(w:ℂ)‖^2∈Icc (1:ℝ) (Real.exp 1)}
  have hset : {p | ellipticPositiveRadial4 p*⟨ellipticTorusHom4 (z,w),⟨(z,w),rfl⟩⟩∈ellipticShell4} =
      Z ×ˢ W := by
    ext p
    change (_ : Prop) ↔ p.1∈Z ∧ p.2∈W
    unfold ellipticPositiveRadial4 ellipticShell4
    simp only [mem_setOf_eq,Subgroup.coe_mul,←map_mul,Units.val_mul]
    change (((p.1.val:ℂ)*z.val).re)^2+(((p.1.val:ℂ)*z.val).im)^2∈Icc (1:ℝ) (Real.exp 1) ∧
        (((p.2.val:ℂ)*w.val).re)^2+(((p.2.val:ℂ)*w.val).im)^2∈Icc (1:ℝ) (Real.exp 1) ↔ _
    rw [scalar_complex_normSquare4,scalar_complex_normSquare4]
    rfl
  rw [hset,Measure.prod_prod,show positiveScalarHaar4 Z=(2:ℝ≥0∞)⁻¹ from
    positiveScalarHaar4_squaredShell _ (pow_pos (norm_pos_iff.mpr z.ne_zero) _),
    show positiveScalarHaar4 W=(2:ℝ≥0∞)⁻¹ from
      positiveScalarHaar4_squaredShell _ (pow_pos (norm_pos_iff.mpr w.ne_zero) _)]
  have h2 : (2:ℝ≥0∞)⁻¹=ENNReal.ofReal (1/2:ℝ) := by
    rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num
  have h4 : (4:ℝ≥0∞)⁻¹=ENNReal.ofReal (1/4:ℝ) := by
    rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<4)]
    norm_num
  rw [h2,h4,←ENNReal.ofReal_mul (by norm_num : 0≤(1/2:ℝ))]
  norm_num

end TruthMines.Results.GL4BeyondEndoscopy
