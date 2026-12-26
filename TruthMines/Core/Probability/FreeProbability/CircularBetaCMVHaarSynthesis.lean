/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.CircularBetaCMVReduction
public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.OrbitalLaw

/-! # Haar synthesis by the first column and the stabilizer
An independent smaller Haar unitary fills the unused block, without
assuming any conditional distribution. The compact Haar averaging
identity is proved on actual unitary groups.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Matrix Complex Real Finset MeasureTheory
open scoped Matrix ENNReal
namespace TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
open TruthMines.Core.MeasureTheory.GaugeTheory

def leadingParameter {n : ℕ} (U : UN (n+2)) : ℂ := star (U.val 0 0)

@[fun_prop] theorem continuous_leadingParameter (n : ℕ) :
    Continuous (leadingParameter (n:=n)) := by
  unfold leadingParameter
  have hv : Continuous (fun U : UN (n+2)=>U.val) := continuous_subtype_val
  exact continuous_star.comp ((continuous_apply (0 : Fin (n+2))).comp ((continuous_apply (0 : Fin (n+2))).comp hv))

def tailDirection {n : ℕ} (U : UN (n+2)) : Fin (n+1)→ℂ :=
  fun i=>U.val i.succ 0/(Real.sqrt (1-Complex.normSq (leadingParameter U)):ℂ)

@[fun_prop] theorem measurable_tailDirection (n : ℕ) :
    Measurable (tailDirection (n:=n)) := by
  unfold tailDirection
  apply Measurable.of_eval
  intro i
  have hv : Measurable (fun U : UN (n+2)=>U.val) := continuous_subtype_val.measurable
  exact (hv.eval_matrix (i:=i.succ) (j:=0)).div (by fun_prop)

theorem tailDirection_unit {n : ℕ} (U : UN (n+2))
    (ha : Complex.normSq (leadingParameter U)<1) :
    star (tailDirection U) ⬝ᵥ tailDirection U=1 := by
  have hu : U.valᴴ*U.val=1 := Matrix.mem_unitaryGroup_iff'.mp U.prop
  have H := congrArg (fun A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ=>A 0 0) hu
  rw [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply_eq] at H
  simp only [Matrix.conjTranspose_apply] at H
  let r := Real.sqrt (1-Complex.normSq (leadingParameter U))
  have hr : 0<r := Real.sqrt_pos.2 (sub_pos.2 ha)
  have hr0 : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  have hr2 : (r:ℂ)*(r:ℂ)=1-(Complex.normSq (leadingParameter U):ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr ha.le)
  have h0 : star (U.val 0 0)*U.val 0 0=(Complex.normSq (leadingParameter U):ℂ) := by
    rw [leadingParameter,Complex.star_def,Complex.normSq_conj,mul_comm,Complex.mul_conj]
  rw [h0] at H
  unfold dotProduct
  change (∑ i : Fin (n+1),star (U.val i.succ 0/(r:ℂ))*(U.val i.succ 0/(r:ℂ)))=1
  have he (i : Fin (n+1)) :
      star (U.val i.succ 0/(r:ℂ))*(U.val i.succ 0/(r:ℂ))=
        (star (U.val i.succ 0)*U.val i.succ 0)/((r:ℂ)*(r:ℂ)) := by
    rw [star_div₀,Complex.star_def,Complex.conj_ofReal]
    ring
  simp_rw [he]
  rw [← Finset.sum_div,hr2,show (∑ i : Fin (n+1),star (U.val i.succ 0)*U.val i.succ 0)=
    1-(Complex.normSq (leadingParameter U):ℂ) by linear_combination H]
  exact div_self (by rw [← hr2];exact mul_ne_zero hr0 hr0)

def tailSectionU {n : ℕ} (U : UN (n+2)) (ha : Complex.normSq (leadingParameter U)<1) :
    UN (n+1) :=
  ⟨firstColumnSection (tailDirection U),firstColumnSection_unitary _ (tailDirection_unit U ha)⟩

def thetaU {n : ℕ} (U : UN (n+2)) (ha : Complex.normSq (leadingParameter U)<1) :
    UN (n+2) :=
  ⟨headTheta n (leadingParameter U),headTheta_unitary _ _ ha⟩

def columnSynthesisSection {n : ℕ} (U : UN (n+2)) (ha : Complex.normSq (leadingParameter U)<1) :
    UN (n+2) :=
  headExtendU (tailSectionU U ha)*thetaU U ha

private theorem section_column {n : ℕ} (U : UN (n+2)) (ha : Complex.normSq (leadingParameter U)<1)
    (i : Fin (n+2)) :
    (columnSynthesisSection U ha).val i 0=U.val i 0 := by
  let Q := tailSectionU U ha
  let a := leadingParameter U
  let r := Real.sqrt (1-Complex.normSq a)
  change (headExtend Q.val * headTheta n a) i 0=_
  refine Fin.cases ?_ (fun i=>?_) i
  · simp [Matrix.mul_apply,Fin.sum_univ_succ,a,leadingParameter]
  · have hq := congrFun (firstColumnSection_first (tailDirection U) (tailDirection_unit U ha)) i
    have he : Q.val i 0=U.val i.succ 0/(r:ℂ) := by
      change (firstColumnSection (tailDirection U)) i 0=_
      simpa [Matrix.mulVec_single_one,Matrix.col_apply,tailDirection,r,a] using hq
    rw [Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [headExtend_succ_zero,headExtend_succ_succ,headTheta_zero_zero,headTheta_one_zero,
      headTheta_tail_zero,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,zero_add]
    rw [he]
    exact div_mul_cancel₀ _ (by exact_mod_cast (Real.sqrt_pos.2 (sub_pos.2 ha)).ne')

private theorem section_tail_exists {n : ℕ} (U : UN (n+2)) (ha : Complex.normSq (leadingParameter U)<1) :
    ∃ R : UN (n+1),U=columnSynthesisSection U ha*headExtendU R := by
  let S := columnSynthesisSection U ha
  have hS : S.valᴴ*S.val=1 := Matrix.mem_unitaryGroup_iff'.mp S.prop
  let B := S⁻¹*U
  have he (i : Fin (n+2)) : B.val i 0=(1:Matrix (Fin (n+2)) (Fin (n+2)) ℂ) i 0 := by
    rw [← hS]
    change (S.valᴴ*U.val) i 0=(S.valᴴ*S.val) i 0
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [section_column U ha j]
  obtain ⟨R,hR⟩ := headExtend_of_first_column B
    (by simpa using he 0) (fun i=>by simpa [Matrix.one_apply] using he i.succ)
  refine ⟨R,?_⟩
  rw [hR]
  simp [B,S]

/-- Actual Haar synthesis on the nondegenerate first-column locus.
The complement uses the original unitary; in the Haar application the
complement has measure zero. -/
def synthesizeHaarMatrix {n : ℕ} (U : UN (n+2)) (V : UN (n+1)) :
    Matrix (Fin (n+2)) (Fin (n+2)) ℂ :=
  if Complex.normSq (leadingParameter U)<1 then
    headExtend (firstColumnSection (tailDirection U))*headTheta n (leadingParameter U)*
      headExtend V.val*(headExtend (firstColumnSection (tailDirection U)))ᴴ
  else U.val

theorem synthesizeHaarMatrix_unitary {n : ℕ} (U : UN (n+2)) (V : UN (n+1)) :
    synthesizeHaarMatrix U V∈Matrix.unitaryGroup (Fin (n+2)) ℂ := by
  by_cases ha : Complex.normSq (leadingParameter U)<1
  · rw [synthesizeHaarMatrix,if_pos ha]
    exact (columnSynthesisSection U ha*headExtendU V*(headExtendU (tailSectionU U ha))⁻¹).prop
  · rw [synthesizeHaarMatrix,if_neg ha]
    exact U.prop

def synthesizeHaar {n : ℕ} (p : UN (n+2)×UN (n+1)) : UN (n+2) :=
  ⟨synthesizeHaarMatrix p.1 p.2,synthesizeHaarMatrix_unitary p.1 p.2⟩

@[fun_prop] theorem measurable_synthesizeHaar (n : ℕ) : Measurable (synthesizeHaar (n:=n)) := by
  apply Measurable.subtype_mk
  change Measurable (fun p : UN (n+2)×UN (n+1)=>synthesizeHaarMatrix p.1 p.2)
  unfold synthesizeHaarMatrix
  apply Measurable.ite
  · exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
  · fun_prop
  · fun_prop

theorem synthesizeHaar_formula {n : ℕ} (U : UN (n+2)) (ha : Complex.normSq (leadingParameter U)<1)
    (V : UN (n+1)) :
    synthesizeHaar (U,V)=columnSynthesisSection U ha*headExtendU V*(headExtendU (tailSectionU U ha))⁻¹ := by
  apply Subtype.ext
  change synthesizeHaarMatrix U V=_
  rw [synthesizeHaarMatrix,if_pos ha]
  rfl

theorem headExtendU_inv {n : ℕ} (U : UN n) : headExtendU U⁻¹=(headExtendU U)⁻¹ :=
  Subtype.ext (headExtend_adjoint _).symm

/-- Stabilizer averaging proves the genuine Haar law of the assembled
random unitary. This lemma is applied below with Haar-almost-every
first-column interior proved from its exact marginal law. -/
theorem synthesizeHaar_law (n : ℕ)
    (hgood : ∀ᵐ U ∂unHaar (n+2),Complex.normSq (leadingParameter U)<1) :
    Measure.map (synthesizeHaar (n:=n)) ((unHaar (n+2)).prod (unHaar (n+1)))=
      unHaar (n+2) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_synthesizeHaar n)]
  change (∫⁻ p,f (synthesizeHaar p) ∂((unHaar (n+2)).prod (unHaar (n+1))))=_
  have hm0 : Measurable (fun p : UN (n+2)×UN (n+1)=>f (synthesizeHaar p)) :=
    hf.comp (measurable_synthesizeHaar n)
  rw [lintegral_prod (fun p : UN (n+2)×UN (n+1)=>f (synthesizeHaar p)) hm0.aemeasurable]
  have hpoint : ∀ᵐ U ∂unHaar (n+2), (∫⁻ V,f (synthesizeHaar (U,V)) ∂unHaar (n+1))=
      ∫⁻ V,f (U*headExtendU V) ∂unHaar (n+1) := by
    filter_upwards [hgood] with U ha
    obtain ⟨R,hR⟩ := section_tail_exists U ha
    let Q := tailSectionU U ha
    have he (V : UN (n+1)) :
        synthesizeHaar (U,V)=U*headExtendU (R⁻¹*V*Q⁻¹) := by
      rw [synthesizeHaar_formula U ha,headExtendU_mul,headExtendU_mul,headExtendU_inv,headExtendU_inv]
      symm
      calc
        _=(columnSynthesisSection U ha * headExtendU R) *
            ((headExtendU R)⁻¹ * headExtendU V * (headExtendU Q)⁻¹) :=
          congrArg (fun X : UN (n+2)=>X*((headExtendU R)⁻¹*headExtendU V*(headExtendU Q)⁻¹)) hR
        _=_ := by simp [Q,mul_assoc]
    simp_rw [he,mul_assoc]
    rw [lintegral_mul_right_eq_self (fun V : UN (n+1)=>f (U*headExtendU (R⁻¹*V))) Q⁻¹,
      lintegral_mul_left_eq_self (fun V : UN (n+1)=>f (U*headExtendU V)) R⁻¹]
  rw [lintegral_congr_ae hpoint]
  have hm : Measurable (fun p : UN (n+2)×UN (n+1)=>f (p.1*headExtendU p.2)) := by fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [lintegral_mul_right_eq_self f]
  rw [lintegral_const,measure_univ,mul_one]

end TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
