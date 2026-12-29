-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.FullQuarticRootCoverage4
public import TruthMines.Results.GL4BeyondEndoscopy.TrivialTraceDeterminantSlice4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticAFEPointwise4

/-! # Transport of genuine quartic discriminant integrability to either fixed determinant sign -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Matrix Filter
open scoped Classical ENNReal Matrix BigOperators

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V4" => Fin 4→ℝ
local notation "V3" => Fin 3→ℝ

theorem continuous_fullDisc4 : Continuous fullDisc4 := by
  unfold fullDisc4 quarticDiscPoly
  fun_prop

def fullDiscBoxCutoff4 (R w : ℝ) (x : V4) : ℝ :=
  if x∈quarticRootBox4 R ∧ x 3≠0 then regularRpow4 (fullDisc4 x) w else 0

theorem fullDiscBoxCutoff4_measurable (R w : ℝ) : Measurable (fullDiscBoxCutoff4 R w) :=
  Measurable.ite (measurableSet_Icc.inter (((measurable_pi_apply 3) (measurableSet_singleton 0)).compl))
    ((measurable_regularRpow4 w).comp continuous_fullDisc4.measurable) measurable_const

theorem fullDiscBoxCutoff4_nonneg (R w : ℝ) (x : V4) : 0≤fullDiscBoxCutoff4 R w x := by
  unfold fullDiscBoxCutoff4
  split_ifs
  · exact regularRpow4_nonneg _ _
  · exact le_rfl

theorem fullDiscBoxCutoff4_integrable (R w : ℝ) (hR : 0≤R) (hw : -(3:ℝ)/4<w) :
    Integrable (fullDiscBoxCutoff4 R w) volume := by
  let B := ⋃ j : Fin 5,quarticChamberVieta4 j '' quarticRootChamber4 j (1+R)
  have hB : MeasurableSet B := MeasurableSet.iUnion fun j=>
    ((isCompact_quarticRootChamber4 j (1+R)).image (quarticChamberVieta_continuous4 j)).measurableSet
  let G (x : V4) := regularRpow4 (fullDisc4 x) w
  have hG : Measurable G := (measurable_regularRpow4 w).comp continuous_fullDisc4.measurable
  have hI : IntegrableOn G B := integrableOn_finite_iUnion.mpr fun j=>by
    refine ⟨hG.aestronglyMeasurable,?_⟩
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x=>regularRpow4_nonneg _ _)).mpr
      (quarticChamberMoment_finite4 j (1+R) w (by positivity) hw)
  apply ((integrable_indicator_iff hB).mpr hI).mono'
    (fullDiscBoxCutoff4_measurable R w).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (fullDiscBoxCutoff4_nonneg _ _ _)]
  by_cases h : x∈quarticRootBox4 R ∧ x 3≠0
  · unfold fullDiscBoxCutoff4
    rw [ite_eq_left h]
    by_cases hz : fullDisc4 x=0
    · change regularRpow4 (fullDisc4 x) w≤_
      rw [regularRpow4,ite_eq_left hz]
      exact indicator_nonneg (fun x _=>regularRpow4_nonneg _ _) _
    · obtain ⟨j,hj⟩ := fullQuarticRootCoverage4 x R hR h.1 hz h.2
      rw [indicator_of_mem (mem_iUnion.mpr ⟨j,hj⟩ : x∈B)]
  · rw [fullDiscBoxCutoff4,ite_eq_right h]
    exact indicator_nonneg (fun x _=>regularRpow4_nonneg _ _) _

def lastCoeffSlice4 : ℝ×V3 ≃ᵐ V4 :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4=>ℝ) (3:Fin 4)).symm

theorem lastCoeffSlice4_preserving : MeasurePreserving lastCoeffSlice4
    ((volume:Measure ℝ).prod (volume:Measure V3)) volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 4=>ℝ) (3:Fin 4)).symm

theorem lastCoeffSlice4_last (c : ℝ) (b : V3) : lastCoeffSlice4 (c,b) 3=c := by
  simp [lastCoeffSlice4]

theorem lastCoeffSlice4_first (c : ℝ) (b : V3) (i : Fin 3) :
    lastCoeffSlice4 (c,b) i.castSucc=b i := by
  fin_cases i <;> rfl

theorem lastCoeffSlice4_disc (c : ℝ) (b : V3) :
    fullDisc4 (lastCoeffSlice4 (c,b))=quarticDiscPoly b c := by
  unfold fullDisc4
  rw [lastCoeffSlice4_last,show (fun i : Fin 3=>lastCoeffSlice4 (c,b) i.castSucc)=b from
    funext (lastCoeffSlice4_first c b)]

theorem regularRpow4_scale (x w t : ℝ) (ht : 0<t) :
    regularRpow4 (t*x) w=t^w*regularRpow4 x w := by
  by_cases hx : x=0
  · simp [regularRpow4,hx]
  · rw [regularRpow4,ite_eq_right (mul_ne_zero ht.ne' hx),regularRpow4,ite_eq_right hx,
      abs_mul,abs_of_pos ht,Real.mul_rpow ht.le (abs_nonneg _)]

/-- The full compact coefficient integral gives an integrable determinant
slice of either sign; actual positive-root homogeneity transports that
slice to the prescribed determinant ±1 without an exceptional-sign gap. -/
theorem quarticDisc_fixedSign_integrableBox4 (ε R w : ℝ) (hε : |ε| =1) (hR : 0≤R)
    (hw : -(3:ℝ)/4<w) :
    IntegrableOn (fun b : V3=>regularRpow4 (quarticDiscPoly b ε) w)
      (Icc (fun _=> -R) (fun _=>R)) := by
  let U := max (8*R) 2
  have hU : 0≤U := (by norm_num : (0:ℝ)≤2).trans (le_max_right _ _)
  let F := fullDiscBoxCutoff4 U w
  have hI : Integrable (F ∘ lastCoeffSlice4) ((volume:Measure ℝ).prod (volume:Measure V3)) :=
    lastCoeffSlice4_preserving.integrable_comp_of_integrable (fullDiscBoxCutoff4_integrable U w hU hw)
  let I := if ε>0 then Ioo (1:ℝ) 2 else Ioo (-2:ℝ) (-1)
  have hIpos : (volume:Measure ℝ) I≠0 := by
    unfold I
    split_ifs <;> rw [Real.volume_Ioo] <;> norm_num
  -- The real coefficient is the outer variable, and each fibre is the
  -- genuine three-dimensional Lebesgue integral.
  have hslice : ∀ᵐ c : ℝ ∂volume,Integrable (fun b : V3=>F (lastCoeffSlice4 (c,b))) volume := by
    exact hI.prod_right_ae
  obtain ⟨c,hc,hcI⟩ := exists_mem_of_measure_ne_zero_of_ae hIpos
    (hslice.filter_mono (ae_mono Measure.restrict_le_self))
  have hc0 : c≠0 := by
    unfold I at hc
    split_ifs at hc
    · exact ne_of_gt (zero_lt_one.trans hc.1)
    · exact ne_of_lt (hc.2.trans (by norm_num))
  have hcabs : |c| ≤2 := by
    unfold I at hc
    split_ifs at hc
    · change 1<c ∧ c<2 at hc
      exact abs_le.mpr ⟨by linarith [hc.1],hc.2.le⟩
    · change -2<c ∧ c< -1 at hc
      exact abs_le.mpr ⟨hc.1.le,by linarith [hc.2]⟩
  let r := Real.sqrt (Real.sqrt |c|)
  obtain ⟨hr,hr4⟩ := real_fourthRoot4 c hc0
  have hr' : 0<r := hr
  have hpow : r^4=|c| := hr4
  have hrle : r≤2 := by
    by_contra! hh
    have hh' : (2:ℝ)^4<r^4 := pow_lt_pow_left₀ hh zero_le_two (by decide)
    nlinarith [hcabs]
  have hcEq : r^4*ε=c := by
    rw [hpow]
    by_cases h : 0<ε
    · rw [abs_of_pos h] at hε
      rw [hε,mul_one,abs_of_pos]
      unfold I at hc
      rw [ite_eq_left h] at hc
      exact zero_lt_one.trans hc.1
    · rw [abs_of_nonpos (le_of_not_gt h)] at hε
      unfold I at hc
      rw [ite_eq_right h] at hc
      have hcneg : c<0 := hc.2.trans (by norm_num : (-1:ℝ)<0)
      rw [show ε= -1 by linarith,mul_neg_one,abs_of_neg hcneg,neg_neg]
  let L := quarticCoefficientScaleLinear4 r
  let G (b : V3) := F (lastCoeffSlice4 (c,b))
  have hL : Measurable L := L.continuous_on_pi.measurable
  have hIG : Integrable G (Measure.map L volume) := by
    rw [quarticCoefficientScaleLinear4_map r hr']
    exact hcI.smul_measure ENNReal.ofReal_ne_top
  have hi : Integrable (G ∘ L) := hIG.comp_aemeasurable hL.aemeasurable
  let k := (r^12)^w
  have hk : 0<k := Real.rpow_pos_of_pos (pow_pos hr' _) _
  have hS : IntegrableOn (fun b=>k⁻¹*G (L b))
      (Icc (fun _=> -R) (fun _=>R) : Set V3) := (hi.const_mul k⁻¹).integrableOn
  have hmeas : Measurable (fun b : V3=>regularRpow4 (quarticDiscPoly b ε) w) :=
    (measurable_regularRpow4 w).comp (continuous_quarticDiscriminant4 ε).measurable
  apply hS.mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with b hb
  have hLbox (i : Fin 3) : |L b i| ≤U := by
    rw [quarticCoefficientScaleLinear4_apply,scaledQuarticCoefficients4,abs_mul,
      abs_of_nonneg (pow_nonneg hr'.le _)]
    have hbi : |b i| ≤R := abs_le.mpr ⟨hb.1 i,hb.2 i⟩
    have hrp : r^(i.val+1)≤8 := by
      fin_cases i
      all_goals exact (pow_le_pow_left₀ hr'.le hrle _).trans (by norm_num)
    exact (mul_le_mul hrp hbi (abs_nonneg _) (by norm_num)).trans (le_max_left _ _)
  have hbox : lastCoeffSlice4 (c,L b)∈quarticRootBox4 U := by
    apply rootBox_of_bounds4
    intro i
    fin_cases i
    · exact hLbox 0
    · exact hLbox 1
    · exact hLbox 2
    · change |lastCoeffSlice4 (c,L b) 3| ≤U
      rw [lastCoeffSlice4_last]
      exact hcabs.trans (le_max_right _ _)
  have hgEq : G (L b)=k*regularRpow4 (quarticDiscPoly b ε) w := by
    unfold G F fullDiscBoxCutoff4
    rw [ite_eq_left ⟨hbox,by rw [lastCoeffSlice4_last]; exact hc0⟩,
      lastCoeffSlice4_disc,quarticCoefficientScaleLinear4_apply,←hcEq,quarticDiscPoly_dilate4,
      regularRpow4_scale _ _ _ (pow_pos hr' _)]
  rw [Real.norm_eq_abs,abs_of_nonneg (regularRpow4_nonneg _ _),hgEq,←mul_assoc,inv_mul_cancel₀ hk.ne',one_mul]

end TruthMines.Results.GL4BeyondEndoscopy
