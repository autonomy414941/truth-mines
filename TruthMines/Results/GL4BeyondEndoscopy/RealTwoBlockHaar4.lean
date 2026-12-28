-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.PositiveTwoBlockMeasure4

/-! # Exact parabolic (2,2)-Haar integration in the genuine real GL4

Full upper entries factor by the measure-preserving triangular shear.
The two internal orthogonal factors may be absorbed into the final
compact variable and the four cross entries, without any Jacobian.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Classical Matrix BigOperators ENNReal
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.LinearAlgebra.GeneralLinear

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "V2" => Fin 2→ℝ
local notation "G2" => Gn 2 ℝ
local notation "K2" => orthInGL 2
local notation "K4" => orthInGL 4
local notation "P2" => positiveDiagonal 2
local notation "P4" => positiveDiagonal 4

def realANK2 (a : P2) (x : ℝ) : G2 := positiveDiagonalGL a*realUpper2 x

theorem realANK2_continuous : Continuous (fun p : P2×ℝ=>realANK2 p.1 p.2) :=
  (continuous_positiveDiagonalGL_ANK.comp continuous_fst).mul (realUpper2_continuous.comp continuous_snd)

/-- Rank-two ANK in its one true upper coordinate. -/
theorem realGLHaar2_ANK_lintegral (F : G2→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ g,F g ∂realGLHaar 2)=4*(∫⁻ a : P2,positiveTorusDensityANK a*
      (∫⁻ x : ℝ,∫⁻ k : K2,F (realANK2 a x*k.val) ∂realCompactHaar 2) ∂positiveDiagonalLebesgue 2) := by
  let : Unique (Unitriangular.UpperIndex 2) := ⟨⟨(0,1),by decide⟩,by decide⟩
  let e := MeasurableEquiv.funUnique (Unitriangular.UpperIndex 2) ℝ
  have hE : MeasurePreserving e volume volume := volume_preserving_funUnique _ _
  let : IsProbabilityMeasure (realCompactHaar 2) := realCompactHaar_isProbability 2
  rw [realGLHaar_ANK_lintegral F hF]
  norm_num
  congr 1
  apply lintegral_congr
  intro a
  congr 1
  let Q (x : ℝ) := ∫⁻ k : K2,F (realANK2 a x*k.val) ∂realCompactHaar 2
  have hQ : Measurable Q := (hF.comp
    (((continuous_const.mul realUpper2_continuous).comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).measurable).lintegral_prod_right'
  rw [←hE.lintegral_comp hQ]
  apply lintegral_congr
  intro u
  apply lintegral_congr
  intro k
  unfold realANK2
  rw [realUpper2_rootChart]
  have he : (fun _ : Unitriangular.UpperIndex 2=>e u)=u := by funext i; rw [Unique.eq_default i]; rfl
  rw [he]

def twoBlockAverage4 (F : RealGL4→ℝ≥0∞) (g h : G2) : ℝ≥0∞ :=
  ∫⁻ X : M2,∫⁻ k : K4,F (realBlockDiag4 g h*realCrossUnipotent4 X*k.val) ∂realCompactHaar 4 ∂realMatrixMeasure 2

theorem measurable_twoBlockAverage4 (F : RealGL4→ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun p : G2×G2=>twoBlockAverage4 F p.1 p.2) := by
  let : BorelSpace G2 := inferInstance
  let : BorelSpace RealGL4 := inferInstance
  let : BorelSpace K4 := inferInstanceAs (BorelSpace {g : RealGL4 // g∈orthInGL 4})
  let : SecondCountableTopology RealGL4 := generalLinearGroup_secondCountable 4
  let : SecondCountableTopology G2 := generalLinearGroup_secondCountable 2
  let : SecondCountableTopology M2 := inferInstanceAs (SecondCountableTopology (Fin 2→Fin 2→ℝ))
  let : BorelSpace M2 := inferInstanceAs (BorelSpace (Fin 2→Fin 2→ℝ))
  let : SigmaFinite (realMatrixMeasure 2) := inferInstanceAs (SigmaFinite (volume : Measure (Fin 2→Fin 2→ℝ)))
  let : IsProbabilityMeasure (realCompactHaar 4) := realCompactHaar_isProbability 4
  have h : Continuous (fun p : ((G2×G2)×M2)×K4=>
      realBlockDiag4 p.1.1.1 p.1.1.2*realCrossUnipotent4 p.1.2*p.2.val) :=
    ((realBlockDiag_continuous4.comp (continuous_fst.comp continuous_fst)).mul
      (realCrossUnipotent_continuous4.comp (continuous_snd.comp continuous_fst))).mul
        (continuous_subtype_val.comp continuous_snd)
  exact ((hF.comp h.measurable).lintegral_prod_right').lintegral_prod_right'

/-- Adding internal right compact factors does not change the genuine
cross-root/ambient compact average. -/
theorem twoBlockAverage_rightCompact4 (F : RealGL4→ℝ≥0∞) (hF : Measurable F)
    (g h : G2) (k l : K2) :
    twoBlockAverage4 F (g*k.val) (h*l.val)=twoBlockAverage4 F g h := by
  let : SecondCountableTopology RealGL4 := generalLinearGroup_secondCountable 4
  let : SecondCountableTopology G2 := generalLinearGroup_secondCountable 2
  let : SecondCountableTopology M2 := inferInstanceAs (SecondCountableTopology (Fin 2→Fin 2→ℝ))
  let : BorelSpace M2 := inferInstanceAs (BorelSpace (Fin 2→Fin 2→ℝ))
  let : BorelSpace K4 := inferInstanceAs (BorelSpace {g : RealGL4 // g∈orthInGL 4})
  let : SigmaFinite (realMatrixMeasure 2) := inferInstanceAs (SigmaFinite (volume : Measure (Fin 2→Fin 2→ℝ)))
  let : IsProbabilityMeasure (realCompactHaar 4) := realCompactHaar_isProbability 4
  let : IsHaarMeasure (realCompactHaar 4) := realCompactHaar_isHaar 4
  let E := realBlockCompact4 k l
  let Q (X : M2) := ∫⁻ v : K4,F (realBlockDiag4 g h*realCrossUnipotent4 X*v.val) ∂realCompactHaar 4
  have hQ : Measurable Q := (hF.comp (((continuous_const.mul (realCrossUnipotent_continuous4.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd))).measurable).lintegral_prod_right'
  have he (X : M2) (v : K4) :
      realBlockDiag4 (g*k.val) (h*l.val)*realCrossUnipotent4 X*v.val=
        realBlockDiag4 g h*realCrossUnipotent4 (k.val.val*X*(l.val⁻¹).val)*(E*v).val := by
    rw [←realBlockDiag4_mul,←realBlockDiag_cross_conj4]
    change _=realBlockDiag4 g h*(realBlockDiag4 k.val l.val*realCrossUnipotent4 X*
      (realBlockDiag4 k.val l.val)⁻¹)*(realBlockDiag4 k.val l.val*v.val)
    group
  unfold twoBlockAverage4
  simp_rw [he]
  have hlin (X : M2) : (∫⁻ v : K4,F (realBlockDiag4 g h*
      realCrossUnipotent4 (k.val.val*X*(l.val⁻¹).val)*(E*v).val) ∂realCompactHaar 4)=
      Q (k.val.val*X*(l.val⁻¹).val) :=
    lintegral_mul_left_eq_self (fun v : K4=>F (realBlockDiag4 g h*
      realCrossUnipotent4 (k.val.val*X*(l.val⁻¹).val)*v.val)) E
  simp_rw [hlin]
  exact (blockOrthogonalCross_preserving4 k l).lintegral_comp hQ

private theorem rankTwoHaar_removeCompact4 (F : G2→ℝ≥0∞) (hF : Measurable F)
    (hK : ∀ (g : G2) (k : K2),F (g*k.val)=F g) :
    (∫⁻ g,F g ∂realGLHaar 2)=4*(∫⁻ a : P2,positiveTorusDensityANK a*
      (∫⁻ x : ℝ,F (realANK2 a x)) ∂positiveDiagonalLebesgue 2) := by
  let : IsProbabilityMeasure (realCompactHaar 2) := realCompactHaar_isProbability 2
  rw [realGLHaar2_ANK_lintegral F hF]
  simp [hK]

private theorem twoBlock_upperAverage4 (F : RealGL4→ℝ≥0∞) (hF : Measurable F) (a : P4) :
    (∫⁻ u : UpperCoordinates 4,∫⁻ k : K4,
        F (positiveDiagonalGL a*(rootChart 4 u).val*k.val) ∂realCompactHaar 4)=
      ∫⁻ x : ℝ,∫⁻ y : ℝ,
        twoBlockAverage4 F (realANK2 (positiveBlockChart4 a).1 x)
          (realANK2 (positiveBlockChart4 a).2 y) := by
  let : BorelSpace G2 := inferInstance
  let : BorelSpace RealGL4 := inferInstance
  let : BorelSpace K4 := inferInstanceAs (BorelSpace {g : RealGL4 // g∈orthInGL 4})
  let : SecondCountableTopology RealGL4 := generalLinearGroup_secondCountable 4
  let : SecondCountableTopology G2 := generalLinearGroup_secondCountable 2
  let : SecondCountableTopology M2 := inferInstanceAs (SecondCountableTopology (Fin 2→Fin 2→ℝ))
  let : BorelSpace M2 := inferInstanceAs (BorelSpace (Fin 2→Fin 2→ℝ))
  let : SigmaFinite (realMatrixMeasure 2) := inferInstanceAs (SigmaFinite (volume : Measure (Fin 2→Fin 2→ℝ)))
  let : IsProbabilityMeasure (realCompactHaar 4) := realCompactHaar_isProbability 4
  let G (g : RealGL4) := ∫⁻ k : K4,F (positiveDiagonalGL a*g*k.val) ∂realCompactHaar 4
  have hG : Measurable G := (hF.comp ((continuous_const.mul continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).measurable).lintegral_prod_right'
  have hA : Measurable (fun u : UpperCoordinates 4=>G (rootChart 4 u).val) :=
    hG.comp continuous_rootGL_ANK.measurable
  change (∫⁻ u : UpperCoordinates 4,G (rootChart 4 u).val)=_
  rw [←measurePreserving_rootLexChart4.lintegral_comp hA]
  simp_rw [←upperUnitriangularGL4_eq_rootChart4]
  rw [blockUnipotent_chart_formula4 G hG]
  let H (p : V2×M2) := G (realBlockDiag4 (realUpper2 (p.1 0)) (realUpper2 (p.1 1))*
    realCrossUnipotent4 p.2)
  have hH : Measurable H := hG.comp
    ((realBlockDiag_continuous4.comp
      ((realUpper2_continuous.comp ((continuous_apply _).comp continuous_fst)).prodMk
        (realUpper2_continuous.comp ((continuous_apply _).comp continuous_fst)))).mul
          (realCrossUnipotent_continuous4.comp continuous_snd)).measurable
  change (∫⁻ p : V2×M2,H p ∂((volume : Measure V2).prod (realMatrixMeasure 2)))=_
  rw [lintegral_prod _ hH.aemeasurable]
  let Q (xy : V2) := ∫⁻ X : M2,H (xy,X) ∂realMatrixMeasure 2
  have hQ : Measurable Q := hH.lintegral_prod_right'
  change (∫⁻ xy : V2,Q xy)=_
  rw [←(volume_preserving_finTwoArrow ℝ).symm.lintegral_comp hQ]
  change (∫⁻ a : ℝ×ℝ,Q ((MeasurableEquiv.finTwoArrow (α:=ℝ)).symm a) ∂((volume : Measure ℝ).prod volume))=_
  rw [lintegral_prod (fun p : ℝ×ℝ=>Q ((MeasurableEquiv.finTwoArrow (α:=ℝ)).symm p))
    (hQ.comp (MeasurableEquiv.finTwoArrow (α:=ℝ)).symm.measurable).aemeasurable]
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro X
  apply lintegral_congr
  intro k
  dsimp [Q,H,G,twoBlockAverage4,realANK2]
  rw [positiveBlockChart4_group,←realBlockDiag4_mul]
  change F (realBlockDiag4 _ _ * (realBlockDiag4 (realUpper2 x) (realUpper2 y)*_)*_) = _
  simp only [mul_assoc]

private theorem measurable_ANK4_mixed
    (Q : G2→G2→ℝ≥0∞) (hQ : Measurable (Function.uncurry Q)) :
    Measurable (fun p : ((P2×P2)×ℝ)×ℝ=>
      Q (realANK2 p.1.1.1 p.1.2) (realANK2 p.1.1.2 p.2)) := by
  have hANK : Measurable (Function.uncurry realANK2) := realANK2_continuous.measurable
  let A (p : ((P2×P2)×ℝ)×ℝ) : P2×ℝ := (p.1.1.1,p.1.2)
  let B (p : ((P2×P2)×ℝ)×ℝ) : P2×ℝ := (p.1.1.2,p.2)
  have hA : Measurable A :=
    ((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
      (measurable_snd.comp measurable_fst)
  have hB : Measurable B :=
    ((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk measurable_snd
  exact hQ.comp ((hANK.comp hA).prodMk (hANK.comp hB))

private theorem measurable_ANK4_one
    (Q : G2→G2→ℝ≥0∞) (hQ : Measurable (Function.uncurry Q)) (a : P2) :
    Measurable (fun p : (ℝ×P2)×ℝ=>
      Q (realANK2 a p.1.1) (realANK2 p.1.2 p.2)) := by
  have hANK : Measurable (Function.uncurry realANK2) := realANK2_continuous.measurable
  exact hQ.comp ((hANK.comp (measurable_const.prodMk (measurable_fst.comp measurable_fst))).prodMk
    (hANK.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

private theorem weighted_ANK_swap4 (Q : G2→G2→ℝ≥0∞)
    (hQ : Measurable (Function.uncurry Q)) (a : P2) :
    (∫⁻ b : P2,positiveTorusDensityANK a*positiveTorusDensityANK b*
      (∫⁻ x : ℝ,∫⁻ y : ℝ,Q (realANK2 a x) (realANK2 b y)) ∂positiveDiagonalLebesgue 2)=
    positiveTorusDensityANK a*(∫⁻ x : ℝ,∫⁻ b : P2,positiveTorusDensityANK b*
      (∫⁻ y : ℝ,Q (realANK2 a x) (realANK2 b y)) ∂positiveDiagonalLebesgue 2) := by
  let : SigmaFinite (positiveDiagonalLebesgue 2) := positiveDiagonalLebesgue_sigmaFinite4 2
  let S (x : ℝ) (b : P2) := positiveTorusDensityANK b*
    (∫⁻ y : ℝ,Q (realANK2 a x) (realANK2 b y))
  have hS : Measurable (Function.uncurry S) :=
    (measurable_positiveTorusDensityANK.comp measurable_snd).mul
      (measurable_ANK4_one Q hQ a).lintegral_prod_right'
  have hswap := lintegral_lintegral_swap (μ:=(volume:Measure ℝ)) (ν:=positiveDiagonalLebesgue 2) hS.aemeasurable
  have hfin (a : P2) : positiveTorusDensityANK a≠⊤ := ENNReal.ofReal_ne_top
  change _=positiveTorusDensityANK a*(∫⁻ x : ℝ,∫⁻ b : P2,S x b ∂positiveDiagonalLebesgue 2)
  rw [hswap,←lintegral_const_mul' _ _ (hfin a)]
  apply lintegral_congr
  intro b
  unfold S
  rw [lintegral_const_mul' _ _ (hfin b),mul_assoc]

private theorem rankTwoHaar_product4 (Q : G2→G2→ℝ≥0∞)
    (hQ : Measurable (Function.uncurry Q))
    (hright : ∀ (g h : G2) (k : K2), Q (g*k.val) h=Q g h)
    (hleft : ∀ (g h : G2) (k : K2), Q g (h*k.val)=Q g h) :
    (∫⁻ g : G2,∫⁻ h : G2,Q g h ∂realGLHaar 2 ∂realGLHaar 2)=
      16*(∫⁻ a : P2,∫⁻ b : P2,positiveTorusDensityANK a*positiveTorusDensityANK b*
        (∫⁻ x : ℝ,∫⁻ y : ℝ,Q (realANK2 a x) (realANK2 b y)) ∂positiveDiagonalLebesgue 2
        ∂positiveDiagonalLebesgue 2) := by
  let : SigmaFinite (positiveDiagonalLebesgue 2) := positiveDiagonalLebesgue_sigmaFinite4 2
  let : LocallyCompactSpace M2 := inferInstanceAs (LocallyCompactSpace (Fin 2→Fin 2→ℝ))
  let : LocallyCompactSpace G2 := (realGL_chart 2).locallyCompactSpace
  let : SecondCountableTopology G2 := generalLinearGroup_secondCountable 2
  let : IsHaarMeasure (realGLHaar 2) := realGLHaar_isHaar 2
  let : SigmaFinite (realGLHaar 2) := inferInstance
  have hQ' : Measurable (fun g : G2=>∫⁻ h : G2,Q g h ∂realGLHaar 2) := hQ.lintegral_prod_right'
  have hK' (g : G2) (k : K2) : (∫⁻ h : G2,Q (g*k.val) h ∂realGLHaar 2)=
      ∫⁻ h : G2,Q g h ∂realGLHaar 2 := by simp_rw [hright]
  rw [rankTwoHaar_removeCompact4 _ hQ' hK']
  have hMeas (g : G2) : Measurable (Q g) := hQ.comp (measurable_const.prodMk measurable_id)
  have hinner (g : G2) := rankTwoHaar_removeCompact4 (Q g) (hMeas g) (hleft g)
  simp_rw [hinner,lintegral_const_mul' _ _ (by norm_num : (4:ℝ≥0∞)≠⊤)]
  simp_rw [mul_left_comm (positiveTorusDensityANK _) (4:ℝ≥0∞)]
  rw [lintegral_const_mul' _ _ (by norm_num : (4:ℝ≥0∞)≠⊤),←mul_assoc]
  norm_num
  congr 1
  apply lintegral_congr
  intro a
  exact (weighted_ANK_swap4 Q hQ a).symm

private theorem realGLHaar_ANK_twoBlock4 (F : RealGL4→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ g,F g ∂realGLHaar 4)=16*(∫⁻ a : P2,∫⁻ b : P2,
      positiveTorusDensityANK a*positiveTorusDensityANK b*(∫⁻ x : ℝ,∫⁻ y : ℝ,
        twoBlockAverage4 F (realANK2 a x) (realANK2 b y)) ∂positiveDiagonalLebesgue 2
      ∂positiveDiagonalLebesgue 2) := by
  let Q := twoBlockAverage4 F
  let V (a b : P2) := ∫⁻ x : ℝ,∫⁻ y : ℝ,Q (realANK2 a x) (realANK2 b y)
  have hV : Measurable (fun p : P2×P2=>V p.1 p.2) :=
    (measurable_ANK4_mixed Q (measurable_twoBlockAverage4 F hF)).lintegral_prod_right'.lintegral_prod_right'
  rw [realGLHaar_ANK_lintegral F hF]
  norm_num
  simp_rw [twoBlock_upperAverage4 F hF]
  exact congrArg ((16:ℝ≥0∞)*·) (positiveBlock_lintegral4 (fun p=>V p.1 p.2) hV)

/-- Exact real parabolic Haar formula, using the original rank-four and
rank-two Haar normalizations and ordinary free cross entries. -/
theorem realGLHaar_twoBlock_lintegral4 (F : RealGL4→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ g,F g ∂realGLHaar 4)=∫⁻ g : G2,∫⁻ h : G2,twoBlockAverage4 F g h ∂realGLHaar 2 ∂realGLHaar 2 := by
  have hright (g h : G2) (k : K2) : twoBlockAverage4 F (g*k.val) h=twoBlockAverage4 F g h := by
    simpa using twoBlockAverage_rightCompact4 F hF g h k 1
  have hleft (g h : G2) (k : K2) : twoBlockAverage4 F g (h*k.val)=twoBlockAverage4 F g h := by
    simpa using twoBlockAverage_rightCompact4 F hF g h 1 k
  exact (realGLHaar_ANK_twoBlock4 F hF).trans
    (rankTwoHaar_product4 (twoBlockAverage4 F) (measurable_twoBlockAverage4 F hF) hright hleft).symm

end TruthMines.Results.GL4BeyondEndoscopy
