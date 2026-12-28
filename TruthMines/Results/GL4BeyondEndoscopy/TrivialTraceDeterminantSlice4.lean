-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.TrivialTraceCyclicFubini4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticArchRescale4

/-! # Determinant slicing of the genuine GL4 trivial trace

The coefficient/frame integral first uses independent determinant and
characteristic coefficient coordinates. Positive-center homogeneity then
reduces every nonzero determinant shell fibre to determinant ±1. The
remaining radial Haar integral on [1,e] is exactly 1. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology Module
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Results.HigherRankBeyondEndoscopy

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V4" => Fin 4 → ℝ
local notation "U4" => Fin 3 → V4

private def quarticCoefficientPermutation4 : M4 :=
  !![-1,0,0,0; 0,0,0,1; 0,0,-1,0; 0,1,0,0]

private theorem quarticCoefficientPermutation4_det : quarticCoefficientPermutation4.det = -1 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [quarticCoefficientPermutation4,Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove]

private def signedCoefficientVector4 : V4 → V4 := Matrix.toLin' quarticCoefficientPermutation4

private theorem signedCoefficientVector4_apply (p : V4) :
    signedCoefficientVector4 p = quarticCompanionCoeff4 (fun i : Fin 3 => p i.succ) (p 0) := by
  funext i
  fin_cases i <;> simp [signedCoefficientVector4,Matrix.toLin'_apply',Matrix.mulVec,dotProduct,
    quarticCoefficientPermutation4,Fin.sum_univ_four,quarticCompanionCoeff4]

private theorem signedCoefficientVector4_preserving : MeasurePreserving signedCoefficientVector4 volume volume := by
  refine ⟨(Matrix.toLin' quarticCoefficientPermutation4).continuous_on_pi.measurable,?_⟩
  change Measure.map (Matrix.toLin' quarticCoefficientPermutation4) volume = volume
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi
      (show quarticCoefficientPermutation4.det ≠ 0 by rw [quarticCoefficientPermutation4_det]; norm_num),
    quarticCoefficientPermutation4_det]
  norm_num

private def coefficientSliceEquiv4 : V4 ≃ᵐ ℝ × (Fin 3 → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0

private theorem coefficientSliceEquiv4_preserving :
    MeasurePreserving coefficientSliceEquiv4 (volume : Measure V4) volume :=
  volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0

private theorem quarticCompanionCoeff4_slice_preserving :
    MeasurePreserving (fun p : ℝ × (Fin 3 → ℝ) => quarticCompanionCoeff4 p.2 p.1)
      volume (volume : Measure V4) := by
  have h := signedCoefficientVector4_preserving.comp coefficientSliceEquiv4_preserving.symm
  convert h using 1
  funext p
  change quarticCompanionCoeff4 p.2 p.1 = signedCoefficientVector4 (coefficientSliceEquiv4.symm p)
  rw [signedCoefficientVector4_apply]
  rfl

def quarticSliceIntegrand4 (f : RealGL4 → ℂ) (c : ℝ) (b : Fin 3 → ℝ) : ℂ :=
  if h : |c| ∈ Icc (1:ℝ) (Real.exp 1) then
    (|c|⁻¹ ^ 4 : ℝ) • companionFrameIntegral4 f b c
      (abs_ne_zero.mp (ne_of_gt (zero_lt_one.trans_le h.1))) else 0

private theorem companionInner_slice4 (f : RealGL4 → ℂ) (c : ℝ) (b : Fin 3 → ℝ) :
    (∫ u : U4, thickFrameIntegrand4 f (quarticCompanionCoeff4 b c,u)) =
      quarticSliceIntegrand4 f c b := by
  rw [thickFrameIntegrand4_integral]
  have hb : companionCoefficientsToQuartic4 (quarticCompanionCoeff4 b c) = b := by
    funext i
    fin_cases i <;> simp [companionCoefficientsToQuartic4,quarticCompanionCoeff4]
  have hc : (quarticCompanionCoeff4 b c) 0 = -c := rfl
  simp only [hb,hc,abs_neg,neg_neg,quarticSliceIntegrand4]

/-- Integrability and exact Fubini in independent determinant/three
characteristic coefficient coordinates. -/
theorem archTrivialTrace4_eq_quarticSlices (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f) :
    Integrable (fun p : ℝ × (Fin 3 → ℝ) => quarticSliceIntegrand4 f p.1 p.2) volume ∧
      archTrivialTrace4 f = ∫ c : ℝ, ∫ b : Fin 3 → ℝ, quarticSliceIntegrand4 f c b := by
  obtain ⟨hI,htrace⟩ := archTrivialTrace4_eq_thickFrames f hf
  let G (d : V4) := ∫ u : U4, thickFrameIntegrand4 f (d,u)
  have hG : Integrable G := hI.integral_prod_left
  let h := quarticCompanionCoeff4_slice_preserving
  have hP := h.integrable_comp_of_integrable hG
  have he : G ∘ (fun p : ℝ × (Fin 3 → ℝ) => quarticCompanionCoeff4 p.2 p.1) =
      (fun p => quarticSliceIntegrand4 f p.1 p.2) := by
    funext p
    exact companionInner_slice4 f p.1 p.2
  rw [he] at hP
  refine ⟨hP,?_⟩
  have hgm : AEStronglyMeasurable G (Measure.map (fun p : ℝ × (Fin 3 → ℝ) =>
      quarticCompanionCoeff4 p.2 p.1) volume) := by
    rw [h.map_eq]
    exact hG.aestronglyMeasurable
  have hchange : (∫ p : ℝ × (Fin 3 → ℝ), G (quarticCompanionCoeff4 p.2 p.1)) = ∫ d,G d := by
    rw [← integral_map h.measurable.aemeasurable hgm,h.map_eq]
  calc
    archTrivialTrace4 f = ∫ d,G d := htrace
    _ = ∫ p : ℝ × (Fin 3 → ℝ), G (quarticCompanionCoeff4 p.2 p.1) := hchange.symm
    _ = ∫ p : ℝ × (Fin 3 → ℝ), quarticSliceIntegrand4 f p.1 p.2 := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun p => congrFun he p)
    _ = _ := integral_prod _ hP

/-- Fixed nonzero determinant: the genuine frame integral is a measurable
function of the three real characteristic coefficients. -/
theorem measurable_companionFrameIntegral4 (f : RealGL4 → ℂ) (hf : Measurable f)
    (c : ℝ) (hc : c ≠ 0) : Measurable (fun b => companionFrameIntegral4 f b c hc) := by
  let : SigmaFinite frameHaarMeasure4 := by
    unfold frameHaarMeasure4
    exact SigmaFinite.withDensity_of_ne_top' fun u => (frameHaarDensity4_lt_top u).ne
  let P (p : (Fin 3 → ℝ) × U4) := unitsOfMatrix4 (freeFrame4 p.2)
  let C (p : (Fin 3 → ℝ) × U4) := unitsOfMatrix4
    (companionMatrix4 (quarticCompanionCoeff4 p.1 c))
  let : SecondCountableTopology RealGL4 := generalLinearGroup_secondCountable 4
  let : MeasurableMul₂ RealGL4 := ⟨continuous_mul.measurable⟩
  have hP : Measurable P := measurable_unitsOfMatrix4.comp
    (continuous_freeFrame4.measurable.comp measurable_snd)
  have hCoeff : Continuous (fun b : Fin 3 → ℝ => quarticCompanionCoeff4 b c) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_apply 2
    · exact (continuous_apply 1).neg
    · exact continuous_apply 0
  have hCmat : Continuous (fun b : Fin 3 → ℝ => companionMatrix4 (quarticCompanionCoeff4 b c)) := by
    apply continuous_matrix
    intro i j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · change Continuous (fun b : Fin 3 → ℝ => companionMatrix4 (quarticCompanionCoeff4 b c) i 3)
      simp only [companionMatrix4_col_last]
      exact (continuous_apply i).comp hCoeff
    · simp only [companionMatrix4_col_succ]
      exact continuous_const
  have hC : Measurable C := measurable_unitsOfMatrix4.comp (hCmat.measurable.comp measurable_fst)
  have he (p : (Fin 3 → ℝ) × U4) : C p = quarticCompanionGL4 p.1 c hc := by
    apply Units.ext
    change (unitsOfMatrix4 (companionMatrix4 (quarticCompanionCoeff4 p.1 c))).val = _
    rw [unitsOfMatrix4_val _ (by rw [companionMatrix4_det]; change -(-c) ≠ 0; simpa using hc)]
    rfl
  have h : Measurable (fun p : (Fin 3 → ℝ) × U4 => f (companionFrameOrbit4 p.1 c hc p.2)) := by
    have heq : (fun p : (Fin 3 → ℝ) × U4 => f (companionFrameOrbit4 p.1 c hc p.2)) =
      fun p => f (P p*C p*(P p)⁻¹) := by
      funext p
      rw [he]
      rfl
    rw [heq]
    exact hf.comp ((hP.mul hC).mul hP.inv)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

def quarticCoefficientScaleLinear4 (r : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  Matrix.toLin' (Matrix.diagonal (fun i : Fin 3 => r^(i.val+1)))

theorem quarticCoefficientScaleLinear4_apply (r : ℝ) (b : Fin 3 → ℝ) :
    quarticCoefficientScaleLinear4 r b = scaledQuarticCoefficients4 r b := by
  funext i
  simp [quarticCoefficientScaleLinear4,Matrix.toLin'_apply',Matrix.mulVec_diagonal,
    scaledQuarticCoefficients4]

theorem quarticCoefficientScaleLinear4_map (r : ℝ) (hr : 0 < r) :
    Measure.map (quarticCoefficientScaleLinear4 r) volume =
      ENNReal.ofReal (r^6)⁻¹ • (volume : Measure (Fin 3 → ℝ)) := by
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (fun i => r^(i.val+1))
  have hdet : D.det = r^6 := by
    change (Matrix.diagonal (fun i : Fin 3 => r^(i.val+1))).det = r^6
    rw [Matrix.det_diagonal,Fin.prod_univ_three]
    norm_num
    ring
  change Measure.map (Matrix.toLin' D) volume = _
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (show D.det ≠ 0 by rw [hdet]; exact pow_ne_zero _ hr.ne'),
    hdet,abs_of_nonneg (by positivity)]

private theorem companionIntegral_coeffDilation4 (f : RealGL4 → ℂ) (hf : Measurable f)
    (hcent : ∀ (z : posCenterSubgroup4) (g : RealGL4), f (z.val*g) = f g)
    (r : ℝ) (hr : 0 < r) (c : ℝ) (hc : c ≠ 0) :
    (∫ b, companionFrameIntegral4 f b (r^4*c) (mul_ne_zero (pow_ne_zero _ hr.ne') hc)) =
      (r^12 : ℝ) • (∫ b, companionFrameIntegral4 f b c hc) := by
  let hc' := mul_ne_zero (pow_ne_zero 4 hr.ne') hc
  let A := quarticCoefficientScaleLinear4 r
  let F (b : Fin 3 → ℝ) := companionFrameIntegral4 f b (r^4*c) hc'
  have hF := measurable_companionFrameIntegral4 f hf (r^4*c) hc'
  have hm : Measurable A := A.continuous_on_pi.measurable
  have hchange : (∫ b, F (A b)) = (r^6)⁻¹ • ∫ b, F b := by
    rw [← integral_map hm.aemeasurable hF.aestronglyMeasurable,quarticCoefficientScaleLinear4_map r hr,
      integral_smul_measure,ENNReal.toReal_ofReal (by positivity)]
  have he : (fun b => F (A b)) = fun b => r^6 • companionFrameIntegral4 f b c hc := by
    funext b
    change companionFrameIntegral4 f (quarticCoefficientScaleLinear4 r b) (r^4*c) hc' = _
    rw [quarticCoefficientScaleLinear4_apply]
    exact companionFrameIntegral4_dilate f hf hcent r hr b c hc
  rw [he,integral_smul] at hchange
  have hh := congrArg (fun z : ℂ => (r^6 : ℝ) • z) hchange
  rw [smul_smul,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),one_smul,← pow_add] at hh
  exact hh.symm

theorem real_fourthRoot4 (c : ℝ) (hc : c ≠ 0) :
    let r := Real.sqrt (Real.sqrt |c|)
    0 < r ∧ r^4 = |c| := by
  let r := Real.sqrt (Real.sqrt |c|)
  have h : 0 < Real.sqrt |c| := Real.sqrt_pos.mpr (abs_pos.mpr hc)
  refine ⟨Real.sqrt_pos.mpr h,?_⟩
  rw [show r^4 = (r^2)^2 by ring,Real.sq_sqrt h.le,Real.sq_sqrt (abs_nonneg _)]

private theorem quarticSliceIntegral4 (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f) (c : ℝ) :
    (∫ b, quarticSliceIntegrand4 f c b) =
      (realShellDensity4 c).toReal •
        (if 0 < c then ∫ b, companionFrameIntegral4 f b 1 one_ne_zero
         else ∫ b, companionFrameIntegral4 f b (-1) (neg_ne_zero.mpr one_ne_zero)) := by
  have hfm := (admissibleArchTest4_continuous f hf).measurable
  by_cases h : |c| ∈ Icc (1:ℝ) (Real.exp 1)
  · let hc : c ≠ 0 := abs_ne_zero.mp (ne_of_gt (zero_lt_one.trans_le h.1))
    let r := Real.sqrt (Real.sqrt |c|)
    obtain ⟨hr,hr4⟩ := real_fourthRoot4 c hc
    change 0 < r at hr
    change r^4 = |c| at hr4
    have he : (fun b => quarticSliceIntegrand4 f c b) =
        fun b => (|c|⁻¹ ^ 4 : ℝ) • companionFrameIntegral4 f b c hc := by
      funext b
      rw [quarticSliceIntegrand4,dite_eq_left h]
    rw [he,integral_smul,realShellDensity4,ite_eq_left h,ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _))]
    by_cases hp : 0 < c
    · have hcp : r^4*1 = c := by rw [mul_one,hr4,abs_of_pos hp]
      have hI := companionIntegral_coeffDilation4 f hfm hf.center_inv r hr 1 one_ne_zero
      have hI' : (∫ b, companionFrameIntegral4 f b c hc) =
          (r^12 : ℝ) • ∫ b, companionFrameIntegral4 f b 1 one_ne_zero := by
        simpa only [hcp] using hI
      rw [hI',ite_eq_left hp,smul_smul,← hr4]
      congr 1
      field_simp [hr.ne']
    · have hcn : r^4*(-1) = c := by rw [hr4,abs_of_neg (lt_of_le_of_ne (le_of_not_gt hp) hc),mul_neg_one,neg_neg]
      have hI := companionIntegral_coeffDilation4 f hfm hf.center_inv r hr (-1) (neg_ne_zero.mpr one_ne_zero)
      have hI' : (∫ b, companionFrameIntegral4 f b c hc) =
          (r^12 : ℝ) • ∫ b, companionFrameIntegral4 f b (-1) (neg_ne_zero.mpr one_ne_zero) := by
        simpa only [hcn] using hI
      rw [hI',ite_eq_right hp,smul_smul,← hr4]
      congr 1
      field_simp [hr.ne']
  · have he : (fun b => quarticSliceIntegrand4 f c b) = 0 := by
      funext b; rw [quarticSliceIntegrand4,dite_eq_right h]; rfl
    rw [he,realShellDensity4,ite_eq_right h,ENNReal.toReal_zero,zero_smul]
    exact integral_zero _ _

/-- The radial mass on each sign is one. -/
private theorem oneSidedUnitShellMass4 (sgn : Bool) :
    (∫ c : ℝ, (realShellDensity4 c).toReal *
      (if (if sgn then 0 < c else c ≤ 0) then 1 else 0)) = 1 := by
  let e := Real.exp 1
  have he : 1 ≤ e := by
    simpa only [e,Real.exp_zero] using (Real.exp_le_exp.mpr (show (0:ℝ)≤1 by norm_num))
  cases sgn
  · have hfun : (fun c : ℝ => (realShellDensity4 c).toReal * (if c ≤ 0 then 1 else 0)) =
        (Icc (-e) (-1)).indicator (fun c => |c|⁻¹) := by
      funext c
      by_cases hc : |c| ∈ Icc (1:ℝ) (Real.exp 1)
      · by_cases hn : c ≤ 0
        · have hn' : c < 0 := lt_of_le_of_ne hn (abs_ne_zero.mp (ne_of_gt (zero_lt_one.trans_le hc.1)))
          have hi : c ∈ Icc (-e) (-1) := by
            rw [abs_of_neg hn'] at hc
            exact ⟨by linarith [hc.2],by linarith [hc.1]⟩
          rw [realShellDensity4,ite_eq_left hc,ite_eq_left hn,mul_one,ENNReal.toReal_ofReal (by positivity),
            Set.indicator_of_mem hi]
        · rw [ite_eq_right hn,mul_zero,Set.indicator_of_notMem (show c ∉ Icc (-e) (-1) from
            fun hi => hn (hi.2.trans (by norm_num)))]
      · rw [realShellDensity4,ite_eq_right hc,ENNReal.toReal_zero,zero_mul,Set.indicator_of_notMem]
        intro hi
        apply hc
        rw [abs_of_neg (hi.2.trans_lt (by norm_num))]
        exact ⟨by linarith [hi.2],by linarith [hi.1]⟩
    change (∫ c : ℝ, (realShellDensity4 c).toReal * (if c ≤ 0 then 1 else 0)) = 1
    rw [hfun,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (neg_le_neg he)]
    have hh := intervalIntegral.integral_comp_neg (a := (1:ℝ)) (b := e) (fun x : ℝ => |x|⁻¹)
    calc
      _ = ∫ x in 1..e, |x|⁻¹ := by simpa using hh.symm
      _ = ∫ x in 1..e, x⁻¹ := intervalIntegral.integral_congr (fun x hx => by
        rw [uIcc_of_le he] at hx; rw [abs_of_nonneg (zero_le_one.trans hx.1)])
      _ = 1 := by rw [integral_inv (by rw [uIcc_of_le he]; simp),div_one]; exact Real.log_exp 1
  · have hfun : (fun c : ℝ => (realShellDensity4 c).toReal * (if 0 < c then 1 else 0)) =
        (Icc 1 e).indicator (fun c => c⁻¹) := by
      funext c
      by_cases hc : |c| ∈ Icc (1:ℝ) (Real.exp 1)
      · by_cases hp : 0 < c
        · have hi : c ∈ Icc 1 e := by rwa [abs_of_pos hp] at hc
          rw [realShellDensity4,ite_eq_left hc,ite_eq_left hp,mul_one,ENNReal.toReal_ofReal (by positivity),
            Set.indicator_of_mem hi,abs_of_pos hp]
        · rw [ite_eq_right hp,mul_zero,Set.indicator_of_notMem (show c ∉ Icc 1 e from
            fun hi => hp (zero_lt_one.trans_le hi.1))]
      · rw [realShellDensity4,ite_eq_right hc,ENNReal.toReal_zero,zero_mul,Set.indicator_of_notMem]
        intro hi
        exact hc (by rwa [abs_of_pos (zero_lt_one.trans_le hi.1)])
    change (∫ c : ℝ, (realShellDensity4 c).toReal * (if 0 < c then 1 else 0)) = 1
    rw [hfun,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le he,
      integral_inv (by rw [uIcc_of_le he]; simp),div_one]
    exact Real.log_exp 1

/-- Polynomial exceptional locus is null in each nonzero determinant slice. -/
theorem ae_quarticDiscriminant_nonzero4 (c : ℝ) (hc : c ≠ 0) :
    ∀ᵐ b : Fin 3 → ℝ ∂volume, quarticDiscPoly b c ≠ 0 := by
  let p : MvPolynomial (Fin 3) ℝ := quarticDiscPoly (fun i => MvPolynomial.X i) (MvPolynomial.C c)
  have heval (b : Fin 3 → ℝ) : MvPolynomial.eval b p = quarticDiscPoly b c := by
    change MvPolynomial.eval b (quarticDiscPoly (fun i => MvPolynomial.X i) (MvPolynomial.C c)) = _
    rw [map_quarticDiscPoly]
    simp
  have hp : p ≠ 0 := by
    intro h
    have hzero := heval (fun _ => 0)
    rw [h,map_zero] at hzero
    have h' : (256:ℝ)*c^3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hc)
    exact h' (by simpa [quarticDiscPoly] using hzero.symm)
  have h := TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.measure_zero_mvPolynomial_base
    (F := ℝ) (E := ℝ) volume (by simpa using continuous_id) 3 p hp
  rw [ae_iff]
  change (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))) {b | ¬quarticDiscPoly b c ≠ 0} = 0
  simpa [heval] using h


/-- Exact trivial trace identity in the frozen statement, at Mellin
parameter zero. The singular locus has genuinely zero entry measure. -/
theorem archTrivialTrace4_eq_discMoment_zero (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f) :
    archTrivialTrace4 f = archDiscMomentTotal4 f 0 := by
  let P := ∫ b, companionFrameIntegral4 f b 1 one_ne_zero
  let N := ∫ b, companionFrameIntegral4 f b (-1) (neg_ne_zero.mpr one_ne_zero)
  let a (c : ℝ) := (realShellDensity4 c).toReal * (if 0 < c then 1 else 0)
  let b (c : ℝ) := (realShellDensity4 c).toReal * (if c ≤ 0 then 1 else 0)
  have ha : (∫ c, a c) = 1 := oneSidedUnitShellMass4 true
  have hb : (∫ c, b c) = 1 := oneSidedUnitShellMass4 false
  have hIa : Integrable a := by
    by_contra h
    rw [integral_undef h] at ha
    norm_num at ha
  have hIb : Integrable b := by
    by_contra h
    rw [integral_undef h] at hb
    norm_num at hb
  have hpt (c : ℝ) : (∫ x, quarticSliceIntegrand4 f c x) = a c • P + b c • N := by
    rw [quarticSliceIntegral4 f hf]
    by_cases hc : 0 < c
    · simp [a,b,ite_eq_left hc,not_le_of_gt hc,P,N]
    · simp [a,b,ite_eq_right hc,le_of_not_gt hc,P,N]
  have htrace := (archTrivialTrace4_eq_quarticSlices f hf).2
  rw [htrace,show (fun c => ∫ x, quarticSliceIntegrand4 f c x) = _ from funext hpt,
    integral_add (hIa.smul_const P) (hIb.smul_const N),integral_smul_const,integral_smul_const,
    ha,hb,one_smul,one_smul]
  have hMoment (ε : ℝ) (hε : ε ≠ 0) :
      (∫ x : Fin 3 → ℝ, if quarticDiscPoly x ε ≠ 0 then
        archNormalizedOrbital4 f ε x * (((|quarticDiscPoly x ε| : ℝ) : ℂ)^ (0:ℂ))
        else 0) = ∫ x, companionFrameIntegral4 f x ε hε := by
    apply integral_congr_ae
    filter_upwards [ae_quarticDiscriminant_nonzero4 ε hε] with x hx
    rw [ite_eq_left hx,Complex.cpow_zero,mul_one,
      archNormalizedOrbital4_eq_frameIntegral f (admissibleArchTest4_continuous f hf).measurable x ε hε hx]
  unfold archDiscMomentTotal4
  rw [Finset.sum_insert (by norm_num),Finset.sum_singleton,hMoment 1 one_ne_zero,
    hMoment (-1) (neg_ne_zero.mpr one_ne_zero)]

/-- Absolute integrability on each determinant-sign slice follows from
the actual group Haar integral and positive-center dilation, not from a
falsely assumed global pointwise regularity at the discriminant. -/
theorem companionFrameIntegral4_integrable_sign (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f)
    (ε : ℝ) (hε : |ε|=1) :
    Integrable (fun b => companionFrameIntegral4 f b ε (by intro h; rw [h,abs_zero] at hε; norm_num at hε)) := by
  have he0 : ε≠0 := by intro h; rw [h,abs_zero] at hε; norm_num at hε
  have hF := (archTrivialTrace4_eq_quarticSlices f hf).1.prod_right_ae
  have hExp : (1:ℝ)<Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  obtain ⟨c,hc,hs,hI⟩ : ∃ c : ℝ, |c|∈Icc 1 (Real.exp 1) ∧ c = |c| * ε ∧
      Integrable (quarticSliceIntegrand4 f c) := by
    rcases eq_or_ne ε 1 with rfl|he
    · let S := Ioo (1:ℝ) (Real.exp 1)
      have hS : volume S≠0 := by
        rw [show S=Ioo (1:ℝ) (Real.exp 1) from rfl,Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hExp)).ne'
      obtain ⟨c,hc,hI⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hS
        (ae_restrict_of_ae hF)
      exact ⟨c,by rw [abs_of_pos (zero_lt_one.trans hc.1)]; exact ⟨hc.1.le,hc.2.le⟩,
        by rw [abs_of_pos (zero_lt_one.trans hc.1),mul_one],hI⟩
    · have hε' : ε= -1 := (abs_eq_abs.mp (hε.trans (abs_one.symm))).resolve_left he
      let S := Ioo (-(Real.exp 1)) (-1:ℝ)
      have hS : volume S≠0 := by
        rw [show S=Ioo (-(Real.exp 1)) (-1:ℝ) from rfl,Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (neg_lt_neg hExp))).ne'
      obtain ⟨c,hc,hI⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hS
        (ae_restrict_of_ae hF)
      exact ⟨c,by rw [abs_of_neg (hc.2.trans (by norm_num))]; exact ⟨by linarith [hc.2],by linarith [hc.1]⟩,
        by rw [hε',abs_of_neg (hc.2.trans (by norm_num)),mul_neg_one,neg_neg],hI⟩
  have hc0 : c≠0 := abs_ne_zero.mp (ne_of_gt (zero_lt_one.trans_le hc.1))
  have hpoint : quarticSliceIntegrand4 f c = fun b => (|c|⁻¹^4:ℝ) • companionFrameIntegral4 f b c hc0 := by
    funext b
    exact dite_eq_left hc
  rw [hpoint] at hI
  have hJ : Integrable (fun b=>companionFrameIntegral4 f b c hc0) :=
    (integrable_smul_iff (pow_ne_zero _ (inv_ne_zero (abs_ne_zero.mpr hc0))) _).mp hI
  let r := Real.sqrt (Real.sqrt |c|)
  obtain ⟨hr,hr4⟩ := real_fourthRoot4 c hc0
  change 0<r at hr
  change r^4=|c| at hr4
  have hrc : r^4*ε=c := by rw [hr4,←hs]
  let A := quarticCoefficientScaleLinear4 r
  have hAmeas : Measurable A := A.continuous_on_pi.measurable
  have hJmap : Integrable (fun b=>companionFrameIntegral4 f b c hc0) (Measure.map A volume) := by
    rw [quarticCoefficientScaleLinear4_map r hr]
    exact hJ.smul_measure ENNReal.ofReal_ne_top
  have hcomp := hJmap.comp_aemeasurable hAmeas.aemeasurable
  have he : (fun b=>companionFrameIntegral4 f b c hc0) ∘ A =
      fun b=> (r^6:ℝ) • companionFrameIntegral4 f b ε he0 := by
    funext b
    change companionFrameIntegral4 f (A b) c hc0=_
    rw [quarticCoefficientScaleLinear4_apply]
    simpa only [hrc] using companionFrameIntegral4_dilate f
      (admissibleArchTest4_continuous f hf).measurable hf.center_inv r hr b ε he0
  rw [he] at hcomp
  exact (integrable_smul_iff (pow_ne_zero _ hr.ne') _).mp hcomp

theorem normalizedOrbital_measurable4 (f : RealGL4 → ℂ) (hf : Measurable f)
    (ε : ℝ) (hε : ε≠0) : Measurable (archNormalizedOrbital4 f ε) := by
  have he : archNormalizedOrbital4 f ε = fun b =>
      if quarticDiscPoly b ε≠0 then companionFrameIntegral4 f b ε hε else 0 := by
    funext b
    by_cases h : quarticDiscPoly b ε≠0
    · rw [ite_eq_left h,archNormalizedOrbital4_eq_frameIntegral f hf b ε hε h]
    · simp [archNormalizedOrbital4,h]
  rw [he]
  have hD : Continuous (fun b : Fin 3→ℝ=>quarticDiscPoly b ε) := by
    unfold quarticDiscPoly
    fun_prop
  exact (measurable_companionFrameIntegral4 f hf ε hε).ite (hD.measurable (measurableSet_singleton (0:ℝ))).compl measurable_const

theorem normalizedOrbital_integrable4 (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f)
    (ε : ℝ) (hε : |ε|=1) : Integrable (archNormalizedOrbital4 f ε) := by
  have he0 : ε≠0 := by intro h; rw [h,abs_zero] at hε; norm_num at hε
  apply (companionFrameIntegral4_integrable_sign f hf ε hε).congr
  filter_upwards [ae_quarticDiscriminant_nonzero4 ε he0] with b hb
  exact (archNormalizedOrbital4_eq_frameIntegral f (admissibleArchTest4_continuous f hf).measurable b ε he0 hb).symm

theorem measurable_rescaleQuarticCoeff4 (p k : ℕ) (hp : p.Prime) :
    Measurable (rescaleQuarticCoeff4 p k) := by
  have he : rescaleQuarticCoeff4 p k=quarticCoefficientScaleLinear4 ((p:ℝ)^(-(k:ℝ)/4)) := by
    funext b
    rw [rescaleQuarticCoeff4_eq_dilation p k hp,quarticCoefficientScaleLinear4_apply]
  rw [he]
  exact (quarticCoefficientScaleLinear4 _).continuous_on_pi.measurable

theorem normalizedOrbital_rescale_integrable4 (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (ε : ℝ) (hε : |ε|=1) (p k : ℕ) (hp : p.Prime) :
    Integrable (fun x=>archNormalizedOrbital4 f ε (rescaleQuarticCoeff4 p k x)) := by
  let r := (p:ℝ)^(-(k:ℝ)/4)
  have hr : 0<r := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  let A := quarticCoefficientScaleLinear4 r
  have h := normalizedOrbital_integrable4 f hf ε hε
  have hI : Integrable (archNormalizedOrbital4 f ε) (Measure.map A volume) := by
    rw [quarticCoefficientScaleLinear4_map r hr]
    exact h.smul_measure ENNReal.ofReal_ne_top
  have ha := hI.comp_aemeasurable A.continuous_on_pi.measurable.aemeasurable
  apply ha.congr
  filter_upwards with b
  change archNormalizedOrbital4 f ε (A b)=_
  rw [quarticCoefficientScaleLinear4_apply, rescaleQuarticCoeff4_eq_dilation p k hp]

end TruthMines.Results.GL4BeyondEndoscopy
