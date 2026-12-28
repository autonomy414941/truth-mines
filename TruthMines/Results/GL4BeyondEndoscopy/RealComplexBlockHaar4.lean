-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.PositiveRatioCoordinates4

/-! # Real rank-two K–radial–ratio–N Haar coordinates

Inverting the genuine NAK formula and using the exact two-dimensional
Jacobian leaves dr/r, ordinary ratio and upper-entry measures, and the
normalized full orthogonal compact factor.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Classical ENNReal Matrix BigOperators
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.LinearAlgebra.GeneralLinear

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V2" => Fin 2→ℝ
local notation "P2" => positiveDiagonal 2
local notation "G2" => Gn 2 ℝ
local notation "K2" => orthInGL 2

def inversePositiveDiag2 (a : P2) : P2 :=
  ⟨fun i=>(a.val i)⁻¹,fun i=>inv_pos.mpr (a.property i)⟩

theorem positiveDiagonalGL_inv2 (a : P2) :
    (positiveDiagonalGL a)⁻¹=positiveDiagonalGL (inversePositiveDiag2 a) := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  change Matrix.diagonal a.val*Matrix.diagonal (inversePositiveDiag2 a).val=1
  rw [Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
  congr 1
  funext i
  exact mul_inv_cancel₀ (a.property i).ne'

theorem realUpper2_inv (x : ℝ) : (realUpper2 x)⁻¹=realUpper2 (-x) := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [realUpper2,Matrix.mul_apply,Fin.sum_univ_two]

def ratioDiag2 (q : P2) : P2 :=
  ⟨![q.val 0*q.val 1,q.val 0],by
    intro i
    fin_cases i
    · exact mul_pos (q.property 0) (q.property 1)
    · exact q.property 0⟩

theorem inverseRatioDiag2 (q : P2) :
    inversePositiveDiag2 ⟨inverseRatioMap4 q.val,inverseRatioMap4_mem q.val q.property⟩=ratioDiag2 q := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [inversePositiveDiag2,inverseRatioMap4,ratioDiag2]

def realRatioKAN2 (q : P2) (w : ℝ) (k : K2) : G2 :=
  k.val*positiveDiagonalGL (ratioDiag2 q)*realUpper2 w

private theorem realIwasawaDensity2_eq4 (a : P2) :
    realIwasawaDensity a=4*ENNReal.ofReal ((a.val 0^2)⁻¹) := by
  let : Unique (Unitriangular.UpperIndex 2) := ⟨⟨(0,1),by decide⟩,by decide⟩
  unfold realIwasawaDensity
  rw [Fin.prod_univ_two,Fintype.prod_unique]
  rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num : 0≤(4:ℝ))]
  congr 1
  change (2/a.val 0)*(2/a.val 1)*(a.val 1/a.val 0)=4*(a.val 0^2)⁻¹
  field_simp [(a.property 0).ne',(a.property 1).ne']
  ring

private theorem inverseANK2_measure4 (F : G2→ℝ≥0∞) (hF : Measurable F) (a : P2) :
    (∫⁻ u : UpperCoordinates 2,∫⁻ k : K2,F (((rootChart 2 u).val*positiveDiagonalGL a*k.val)⁻¹)
      ∂realCompactHaar 2)=
      ∫⁻ w : ℝ,∫⁻ k : K2,F (k.val*positiveDiagonalGL (inversePositiveDiag2 a)*realUpper2 w) ∂realCompactHaar 2 := by
  let : IsInvInvariant (realCompactHaar 2) := realCompactHaar_invInvariant 2
  let : IsProbabilityMeasure (realCompactHaar 2) := realCompactHaar_isProbability 2
  let : Unique (Unitriangular.UpperIndex 2) := ⟨⟨(0,1),by decide⟩,by decide⟩
  let e := MeasurableEquiv.funUnique (Unitriangular.UpperIndex 2) ℝ
  have hE : MeasurePreserving e volume volume := volume_preserving_funUnique _ _
  let Q (w : ℝ) := ∫⁻ k : K2,F (k.val*positiveDiagonalGL (inversePositiveDiag2 a)*realUpper2 w) ∂realCompactHaar 2
  have hQ : Measurable Q := (hF.comp (((continuous_subtype_val.comp continuous_snd).mul continuous_const).mul
    (realUpper2_continuous.comp continuous_fst)).measurable).lintegral_prod_right'
  change _=∫⁻ w : ℝ,Q w
  have heq (u : UpperCoordinates 2) :
      (∫⁻ k : K2,F (((rootChart 2 u).val*positiveDiagonalGL a*k.val)⁻¹) ∂realCompactHaar 2)=Q (-(e u)) := by
    simp_rw [_root_.mul_inv_rev,positiveDiagonalGL_inv2]
    have he : (fun _ : Unitriangular.UpperIndex 2=>e u)=u := by funext i; rw [Unique.eq_default i]; rfl
    have hh : ((rootChart 2 u).val)⁻¹=realUpper2 (-(e u)) := by
      rw [←realUpper2_inv,realUpper2_rootChart,he]
    simp_rw [hh,←Subgroup.coe_inv]
    simpa only [Q,mul_assoc] using lintegral_inv_eq_self (μ:=realCompactHaar 2) (fun k : K2=>F (k.val*positiveDiagonalGL (inversePositiveDiag2 a)*realUpper2 (-(e u))))
  simp_rw [heq]
  rw [←(measurePreserving_neg (volume : Measure ℝ)).lintegral_comp hQ]
  exact hE.lintegral_comp (hQ.comp measurable_neg)

/-- The native rank-two coordinate density in actual radial/ratio variables. -/
theorem realGLHaar_ratioKAN2_lintegral4 (F : G2→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ g,F g ∂realGLHaar 2)=
      4*(∫⁻ q : P2,ENNReal.ofReal (q.val 0)⁻¹*
        (∫⁻ w : ℝ,∫⁻ k : K2,F (realRatioKAN2 q w k) ∂realCompactHaar 2) ∂positiveDiagonalLebesgue 2) := by
  rw [←(realGLHaar_inv_measurePreserving 2).lintegral_comp hF]
  change (∫⁻ g : G2,(F ∘ Inv.inv) g ∂realGLHaar 2)=_
  rw [realGLHaar_iwasawa_lintegral 2 (F ∘ Inv.inv) (hF.comp continuous_inv.measurable)]
  simp_rw [Function.comp_apply,inverseANK2_measure4 F hF,realIwasawaDensity2_eq4,mul_assoc]
  rw [lintegral_const_mul' _ _ (by norm_num : (4:ℝ≥0∞)≠⊤)]
  congr 1
  let H (a : V2) := if ha : a∈P2 then
    ∫⁻ w : ℝ,∫⁻ k : K2,F (k.val*positiveDiagonalGL (inversePositiveDiag2 ⟨a,ha⟩)*realUpper2 w)
      ∂realCompactHaar 2 else 0
  let G (q : V2) := if hq : q∈P2 then
    ∫⁻ w : ℝ,∫⁻ k : K2,F (realRatioKAN2 ⟨q,hq⟩ w k) ∂realCompactHaar 2 else 0
  have hE := (isOpen_positiveDiagonal 2).isOpenEmbedding_subtypeVal.measurableEmbedding
  have hchange (J : V2→ℝ≥0∞) :
      (∫⁻ a : P2,J a.val ∂positiveDiagonalLebesgue 2)=∫⁻ a in P2,J a := by
    rw [←hE.lintegral_map,positiveDiagonalLebesgue,hE.map_comap,Subtype.range_coe]
  calc
    _ = ∫⁻ a : P2,ENNReal.ofReal ((a.val 0^2)⁻¹)*H a.val ∂positiveDiagonalLebesgue 2 := by
      apply lintegral_congr
      intro a
      simp [H,a.property,mul_assoc]
    _ = ∫⁻ a in P2,ENNReal.ofReal ((a 0^2)⁻¹)*H a  := hchange (fun a=>ENNReal.ofReal ((a 0^2)⁻¹)*H a)
    _ = ∫⁻ q in P2,ENNReal.ofReal (q 0)⁻¹*H (inverseRatioMap4 q) := inverseRatio_density_lintegral4 H
    _ = ∫⁻ q in P2,ENNReal.ofReal (q 0)⁻¹*G q := by
      apply setLIntegral_congr_fun (isOpen_positiveDiagonal 2).measurableSet
      intro q hq
      change ENNReal.ofReal (q 0)⁻¹*H (inverseRatioMap4 q)=ENNReal.ofReal (q 0)⁻¹*G q
      rw [show H (inverseRatioMap4 q)=G q by simp [H,G,hq,inverseRatioMap4_mem q hq,
        inverseRatioDiag2 ⟨q,hq⟩,realRatioKAN2]]
    _ = _ := by
      rw [←hchange]
      apply lintegral_congr
      intro q
      simp [G,q.property]

end TruthMines.Results.GL4BeyondEndoscopy
