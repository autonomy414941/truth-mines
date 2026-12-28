-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.PositiveRadialMeasure4

/-! # Actual rank-two split and complex radial block disintegrations -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Matrix Filter
open scoped Classical ENNReal Matrix BigOperators
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.LinearAlgebra.GeneralLinear

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "G2" => Gn 2 ℝ
local notation "K2" => orthInGL 2
local notation "P2" => positiveDiagonal 2

def splitBlockRadialMeasure4 : Measure P2 :=
  (positiveDiagonalLebesgue 2).withDensity positiveTorusDensityANK

theorem splitBlockRadialMeasure4_sigmaFinite : SigmaFinite splitBlockRadialMeasure4 := by
  let : SigmaFinite (positiveDiagonalLebesgue 2) := positiveDiagonalLebesgue_sigmaFinite4 2
  exact SigmaFinite.withDensity_of_ne_top' fun _=>ENNReal.ofReal_ne_top

def splitBlockFreeMeasure4 : Measure (ℝ×K2) := (volume:Measure ℝ).prod (realCompactHaar 2)

def splitBlockFree4 (p : ℝ×K2) : G2 := realUpper2 p.1*p.2.val

theorem splitBlockFree4_continuous : Continuous splitBlockFree4 :=
  (realUpper2_continuous.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)

theorem realGLHaar_splitBlockMeasure4 :
    realGLHaar 2=(4:ℝ≥0∞) • Measure.map
      (fun p : P2×(ℝ×K2)=>positiveDiagonalGL p.1*splitBlockFree4 p.2)
      (splitBlockRadialMeasure4.prod splitBlockFreeMeasure4) := by
  let : IsProbabilityMeasure (realCompactHaar 2) := realCompactHaar_isProbability 2
  let : SigmaFinite (positiveDiagonalLebesgue 2) := positiveDiagonalLebesgue_sigmaFinite4 2
  let : SigmaFinite splitBlockRadialMeasure4 := splitBlockRadialMeasure4_sigmaFinite
  let : SigmaFinite splitBlockFreeMeasure4 := inferInstanceAs (SigmaFinite ((volume:Measure ℝ).prod (realCompactHaar 2)))
  have hG : Measurable (fun p : P2×(ℝ×K2)=>positiveDiagonalGL p.1*splitBlockFree4 p.2) :=
    ((continuous_positiveDiagonalGL_ANK.comp continuous_fst).mul
      (splitBlockFree4_continuous.comp continuous_snd)).measurable
  apply Measure.ext_of_lintegral
  intro F hF
  have hP : Measurable (fun p : P2×(ℝ×K2)=>F (positiveDiagonalGL p.1*splitBlockFree4 p.2)) := hF.comp hG
  rw [realGLHaar2_ANK_lintegral F hF,lintegral_smul_measure,smul_eq_mul,lintegral_map hF hG,
    lintegral_prod _ hP.aemeasurable,splitBlockRadialMeasure4,
    lintegral_withDensity_eq_lintegral_mul _ measurable_positiveTorusDensityANK hP.lintegral_prod_right']
  congr 1
  apply lintegral_congr
  intro a
  have hm : Measurable (fun p : ℝ×K2=>F (positiveDiagonalGL a*splitBlockFree4 p)) :=
    hF.comp (continuous_const.mul splitBlockFree4_continuous).measurable
  change _=positiveTorusDensityANK a*(∫⁻ p : ℝ×K2,F (positiveDiagonalGL a*splitBlockFree4 p) ∂splitBlockFreeMeasure4)
  rw [splitBlockFreeMeasure4,lintegral_prod _ hm.aemeasurable]
  simp only [splitBlockFree4,realANK2,mul_assoc]

def scalarBlockGL2_4 (r : PositiveScalar4) : G2 :=
  positiveDiagonalGL ⟨fun _=>r.val,fun _=>r.property⟩

theorem scalarBlockGL2_4_continuous : Continuous scalarBlockGL2_4 :=
  continuous_positiveDiagonalGL_ANK.comp
    ((continuous_pi fun _=>continuous_subtype_val).subtype_mk _)

def complexBlockFreeMeasure4 : Measure (PositiveScalar4×(ℝ×K2)) :=
  positiveScalarLebesgue4.prod splitBlockFreeMeasure4

def complexBlockFree4 (p : PositiveScalar4×(ℝ×K2)) : G2 :=
  p.2.2.val*blockRatioGL2_4 p.1.val p.1.property*realUpper2 p.2.1

theorem blockRatioGL2_4_continuous : Continuous (fun t : PositiveScalar4=>blockRatioGL2_4 t.val t.property) := by
  apply (realGL_chart 2).isEmbedding.isInducing.continuous_iff.mpr
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact continuous_subtype_val
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

theorem complexBlockFree4_continuous : Continuous complexBlockFree4 :=
  ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).mul
    (blockRatioGL2_4_continuous.comp continuous_fst)).mul
      (realUpper2_continuous.comp (continuous_fst.comp continuous_snd))

theorem scalarBlock_ratioKAN4 (q : P2) (x : ℝ) (k : K2) :
    realRatioKAN2 q x k=scalarBlockGL2_4 (positivePairChart2 q).1*
      complexBlockFree4 ((positivePairChart2 q).2,(x,k)) := by
  have hdiag : positiveDiagonalGL (ratioDiag2 q)=
      scalarBlockGL2_4 (positivePairChart2 q).1*
        blockRatioGL2_4 (q.val 1) (q.property 1) := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ratioDiag2,scalarBlockGL2_4,positivePairChart2,
      positiveDiagonalGL_eqANK,positiveDiagonalUnitsANK,Gn.val_diag,Matrix.mul_apply,Fin.sum_univ_two,
      blockRatioGL2_4]
  have hcomm : Commute k.val (scalarBlockGL2_4 (positivePairChart2 q).1) := by
    apply Units.ext
    change k.val.val*Matrix.diagonal (fun _=>q.val 0)=Matrix.diagonal (fun _=>q.val 0)*k.val.val
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    exact mul_comm _ _
  unfold realRatioKAN2 complexBlockFree4
  rw [hdiag,←mul_assoc,←mul_assoc,hcomm.eq]
  simp only [positivePairChart2,Prod.fst,Prod.snd,mul_assoc]

private def complexBlockPairAverage4 (F : G2→ℝ≥0∞) (p : PositiveScalar4×PositiveScalar4) : ℝ≥0∞ :=
  ∫⁻ x : ℝ,∫⁻ k : K2,F (scalarBlockGL2_4 p.1*complexBlockFree4 (p.2,(x,k))) ∂realCompactHaar 2

private theorem complexBlockPairAverage4_measurable (F : G2→ℝ≥0∞) (hF : Measurable F) :
    Measurable (complexBlockPairAverage4 F) := by
  let : IsProbabilityMeasure (realCompactHaar 2) := realCompactHaar_isProbability 2
  have hP : Measurable (fun p : PositiveScalar4×(PositiveScalar4×(ℝ×K2))=>
      F (scalarBlockGL2_4 p.1*complexBlockFree4 p.2)) :=
    hF.comp ((scalarBlockGL2_4_continuous.comp continuous_fst).mul
      (complexBlockFree4_continuous.comp continuous_snd)).measurable
  let T (p : ((PositiveScalar4×PositiveScalar4)×ℝ)×K2) :
      PositiveScalar4×(PositiveScalar4×(ℝ×K2)) :=
    (p.1.1.1,(p.1.1.2,(p.1.2,p.2)))
  have hm : Measurable T :=
    (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
      (((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  exact (hP.comp hm).lintegral_prod_right'.lintegral_prod_right'

private theorem complexBlockFree_lintegral4 (F : G2→ℝ≥0∞) (hF : Measurable F)
    (r : PositiveScalar4) :
    (∫⁻ y,F (scalarBlockGL2_4 r*complexBlockFree4 y) ∂complexBlockFreeMeasure4)=
      ∫⁻ t : PositiveScalar4,complexBlockPairAverage4 F (r,t) ∂positiveScalarLebesgue4 := by
  let : IsProbabilityMeasure (realCompactHaar 2) := realCompactHaar_isProbability 2
  let : SigmaFinite positiveScalarLebesgue4 := positiveScalarLebesgue4_sigmaFinite
  let : SigmaFinite splitBlockFreeMeasure4 := inferInstanceAs
    (SigmaFinite ((volume:Measure ℝ).prod (realCompactHaar 2)))
  have hP : Measurable (fun y : PositiveScalar4×(ℝ×K2)=>
      F (scalarBlockGL2_4 r*complexBlockFree4 y)) :=
    hF.comp (continuous_const.mul complexBlockFree4_continuous).measurable
  rw [complexBlockFreeMeasure4,lintegral_prod _ hP.aemeasurable]
  apply lintegral_congr
  intro t
  have hQ : Measurable (fun p : ℝ×K2=>F (scalarBlockGL2_4 r*complexBlockFree4 (t,p))) :=
    hP.comp (measurable_const.prodMk measurable_id)
  rw [splitBlockFreeMeasure4,lintegral_prod _ hQ.aemeasurable]
  rfl

private theorem complexBlockPairIntegral4 (F : G2→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q : P2,ENNReal.ofReal (q.val 0)⁻¹*
      (∫⁻ w : ℝ,∫⁻ k : K2,F (realRatioKAN2 q w k) ∂realCompactHaar 2) ∂positiveDiagonalLebesgue 2)=
      ∫⁻ r : PositiveScalar4,∫⁻ y,F (scalarBlockGL2_4 r*complexBlockFree4 y)
        ∂complexBlockFreeMeasure4 ∂positiveScalarHaar4 := by
  let : SigmaFinite positiveScalarLebesgue4 := positiveScalarLebesgue4_sigmaFinite
  let J (p : PositiveScalar4×PositiveScalar4) := ENNReal.ofReal p.1.val⁻¹*complexBlockPairAverage4 F p
  have hJ : Measurable J := ((measurable_subtype_coe.comp measurable_fst).inv.ennreal_ofReal).mul
    (complexBlockPairAverage4_measurable F hF)
  simp_rw [scalarBlock_ratioKAN4,complexBlockFree_lintegral4 F hF]
  change (∫⁻ q : P2,J (positivePairChart2 q) ∂positiveDiagonalLebesgue 2)=_
  rw [positivePairChart2_preserving.lintegral_comp hJ,lintegral_prod _ hJ.aemeasurable]
  have hP : Measurable (fun p : PositiveScalar4×PositiveScalar4=>complexBlockPairAverage4 F p) :=
    complexBlockPairAverage4_measurable F hF
  have hd : Measurable (fun r : PositiveScalar4=>ENNReal.ofReal r.val⁻¹) := measurable_subtype_coe.inv.ennreal_ofReal
  rw [positiveScalarHaar4,lintegral_withDensity_eq_lintegral_mul _ hd hP.lintegral_prod_right']
  apply lintegral_congr
  intro r
  change (∫⁻ t : PositiveScalar4,ENNReal.ofReal r.val⁻¹*complexBlockPairAverage4 F (r,t) ∂positiveScalarLebesgue4)=_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

theorem realGLHaar_complexBlockMeasure4 :
    realGLHaar 2=(4:ℝ≥0∞) • Measure.map
      (fun p : PositiveScalar4×(PositiveScalar4×(ℝ×K2))=>scalarBlockGL2_4 p.1*complexBlockFree4 p.2)
      (positiveScalarHaar4.prod complexBlockFreeMeasure4) := by
  let : IsProbabilityMeasure (realCompactHaar 2) := realCompactHaar_isProbability 2
  let : SigmaFinite positiveScalarLebesgue4 := positiveScalarLebesgue4_sigmaFinite
  let : SigmaFinite positiveScalarHaar4 := positiveScalarHaar4_sigmaFinite
  let : SigmaFinite splitBlockFreeMeasure4 := inferInstanceAs
    (SigmaFinite ((volume:Measure ℝ).prod (realCompactHaar 2)))
  let : SigmaFinite complexBlockFreeMeasure4 := inferInstanceAs
    (SigmaFinite (positiveScalarLebesgue4.prod splitBlockFreeMeasure4))
  have hG : Measurable (fun p : PositiveScalar4×(PositiveScalar4×(ℝ×K2))=>
      scalarBlockGL2_4 p.1*complexBlockFree4 p.2) :=
    ((scalarBlockGL2_4_continuous.comp continuous_fst).mul
      (complexBlockFree4_continuous.comp continuous_snd)).measurable
  apply Measure.ext_of_lintegral
  intro F hF
  have hP : Measurable (fun p : PositiveScalar4×(PositiveScalar4×(ℝ×K2))=>
      F (scalarBlockGL2_4 p.1*complexBlockFree4 p.2)) := hF.comp hG
  rw [realGLHaar_ratioKAN2_lintegral4 F hF,lintegral_smul_measure,smul_eq_mul,
    lintegral_map hF hG,lintegral_prod _ hP.aemeasurable]
  exact congrArg ((4:ℝ≥0∞)*·) (complexBlockPairIntegral4 F hF)

end TruthMines.Results.GL4BeyondEndoscopy
