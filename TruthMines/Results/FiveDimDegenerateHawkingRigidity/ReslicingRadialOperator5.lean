/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingHorizonOperator5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingBoundedShell5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

local instance : NormedAddCommGroup Grad4 := inferInstanceAs (NormedAddCommGroup (Vec4→L[ℝ] ℝ))
local instance : NormedSpace ℝ Grad4 := inferInstanceAs (NormedSpace ℝ (Vec4→L[ℝ] ℝ))
local instance : NormedAddCommGroup Hess4 := inferInstanceAs (NormedAddCommGroup (Vec4→L[ℝ] Vec4→L[ℝ] ℝ))
local instance : NormedSpace ℝ Hess4 := inferInstanceAs (NormedSpace ℝ (Vec4→L[ℝ] Vec4→L[ℝ] ℝ))

lemma connectionGradientHess_add (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (q : Vec4) (u v : Grad4) :
    connectionGradientHess S g q (u+v)=connectionGradientHess S g q u+connectionGradientHess S g q v := by
  apply hess_ext
  intro i j
  simp only [connectionGradientHess,hessOfEntries_eval,_root_.add_apply]
  unfold connectionGradientEntries
  simp only [_root_.add_apply,Fin.sum_univ_four]
  ring

lemma connectionGradientHess_smul (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (q : Vec4) (c : ℝ) (u : Grad4) :
    connectionGradientHess S g q (c • u)=c • connectionGradientHess S g q u := by
  apply hess_ext
  intro i j
  simp only [connectionGradientHess,hessOfEntries_eval,_root_.smul_apply,smul_eq_mul]
  unfold connectionGradientEntries
  simp only [_root_.smul_apply,smul_eq_mul,Fin.sum_univ_four]
  ring

/-- Exact gradient coefficient after expressing the intrinsic Hessian
equation through the genuine smooth retraction of the compact section. -/
def radialGradientCorrection (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (x : Vec4) (v : Grad4) : Hess4 :=
  pullHess (fderiv ℝ (retractSection S) x)
    (connectionGradientHess S g (retractSection S x) v)+
    (ContinuousLinearMap.compL ℝ Vec4 Vec4 ℝ v).comp (fderiv ℝ (fderiv ℝ (retractSection S)) x)

lemma radialGradientCorrection_add (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (x : Vec4) (u v : Grad4) :
    radialGradientCorrection S g x (u+v)=radialGradientCorrection S g x u+radialGradientCorrection S g x v := by
  ext a b
  change radialGradientCorrection S g x (u+v) a b=_
  unfold radialGradientCorrection
  simp only [_root_.add_apply,pullHess_apply,connectionGradientHess_add,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply]
  ring

lemma radialGradientCorrection_smul (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (x : Vec4) (c : ℝ) (u : Grad4) :
    radialGradientCorrection S g x (c • u)=c • radialGradientCorrection S g x u := by
  ext a b
  change radialGradientCorrection S g x (c • u) a b=_
  unfold radialGradientCorrection
  simp only [_root_.add_apply,pullHess_apply,connectionGradientHess_smul,_root_.smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.compL_apply]
  ring

def radialGradientCorrectionLM (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (x : Vec4) : Grad4→ₗ[ℝ] Hess4 where
  toFun := radialGradientCorrection S g x
  map_add' := radialGradientCorrection_add S g x
  map_smul' := radialGradientCorrection_smul S g x

lemma radialGradientCorrection_expand (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (x : Vec4) (v : Grad4) :
    radialGradientCorrection S g x v=
      ∑ i : Fin 4, v (basisVec4 i) • radialGradientCorrection S g x (proj4CLM i) := by
  have hv : v=∑ i : Fin 4, v (basisVec4 i) • proj4CLM i := by
    ext w
    change v w=_
    conv_lhs => rw [chart4_frame w,map_sum]
    simp [mul_comm]
  change radialGradientCorrectionLM S g x v=
      ∑ i : Fin 4, v (basisVec4 i) • radialGradientCorrectionLM S g x (proj4CLM i)
  conv_lhs => rw [hv,map_sum]
  simp only [map_smul]

lemma radialGradientCorrection_norm_bound (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (x : Vec4) (v : Grad4) :
    ‖radialGradientCorrection S g x v‖≤
      (∑ i : Fin 4, ‖basisVec4 i‖*‖radialGradientCorrection S g x (proj4CLM i)‖)*‖v‖ := by
  rw [radialGradientCorrection_expand]
  calc
    ‖∑ i : Fin 4, v (basisVec4 i) • radialGradientCorrection S g x (proj4CLM i)‖≤
        ∑ i : Fin 4, ‖v (basisVec4 i) • radialGradientCorrection S g x (proj4CLM i)‖ :=
      norm_sum_le _ _
    _≤∑ i : Fin 4, (‖v‖*‖basisVec4 i‖)*‖radialGradientCorrection S g x (proj4CLM i)‖ := by
      apply sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (v.le_opNorm _) (norm_nonneg _)
    _=_ := by rw [sum_mul]; exact sum_congr rfl fun i _ => by ring

def radialGradientCorrectionCLM (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (x : Vec4) : Grad4→L[ℝ] Hess4 :=
  (radialGradientCorrectionLM S g x).mkContinuous
    (∑ i : Fin 4, ‖basisVec4 i‖*‖radialGradientCorrection S g x (proj4CLM i)‖)
    (radialGradientCorrection_norm_bound S g x)

@[simp] lemma radialGradientCorrectionCLM_apply (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (x : Vec4) (v : Grad4) :
    radialGradientCorrectionCLM S g x v=radialGradientCorrection S g x v := rfl

lemma radialGradientCorrection_joint_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec4×Grad4 => radialGradientCorrectionCLM S g p.1 p.2)
      (S.U_shell×ˢ univ) := by
  let U := S.U_shell×ˢ (univ : Set Grad4)
  let r := retractSection S
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ r) S.U_shell :=
    (retractSection_smooth S).fderiv_of_isOpen S.isOpen_shell (by simp)
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ r)) S.U_shell := h1.fderiv_of_isOpen S.isOpen_shell (by simp)
  have hDr : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec4×Grad4 => fderiv ℝ r p.1) U :=
    h1.comp contDiffOn_fst (fun _ hp => hp.1)
  have hD2r : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec4×Grad4 => fderiv ℝ (fderiv ℝ r) p.1) U :=
    h2.comp contDiffOn_fst (fun _ hp => hp.1)
  have hC0 := connectionGradientHess_smooth D.vacuum
  have hrV : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec4×Grad4 => (r p.1,p.2)) U :=
    ((retractSection_smooth S).comp contDiffOn_fst (fun _ hp => hp.1)).prodMk contDiffOn_snd
  have hm : MapsTo (fun p : Vec4×Grad4 => (r p.1,p.2)) U ((regularSectionShell S g)×ˢ (Set.univ : Set Grad4)) :=
    fun p hp => ⟨section_mem_regular D (retractSection_mem S hp.1),mem_univ _⟩
  have hC : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec4×Grad4 => connectionGradientHess S g (r p.1) p.2) U := by
    change ContDiffOn ℝ (⊤ : ℕ∞) ((fun p : Vec4×Grad4 => connectionGradientHess S g p.1 p.2) ∘
      (fun p : Vec4×Grad4 => (r p.1,p.2))) U
    exact hC0.comp hrV hm
  have hP := pullHess_smooth hDr hC
  rw [contDiffOn_clm_apply]
  intro a
  rw [contDiffOn_clm_apply]
  intro b
  simp only [radialGradientCorrectionCLM_apply,radialGradientCorrection,_root_.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.compL_apply]
  have hA := (hP.clm_apply (contDiffOn_const (c:=a))).clm_apply (contDiffOn_const (c:=b))
  have hB := (hD2r.clm_apply (contDiffOn_const (c:=a))).clm_apply (contDiffOn_const (c:=b))
  exact hA.add (contDiffOn_snd.clm_apply hB)

lemma radialGradientCorrection_bounded {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    ∃ C≥0, ∀ q∈smallerNativeShell S, ∀ v : Grad4, ‖radialGradientCorrectionCLM S g q v‖≤C*‖v‖ := by
  have hb (i : Fin 4) : ContinuousOn (fun q => radialGradientCorrectionCLM S g q (proj4CLM i)) S.U_shell := by
    have hm : MapsTo (fun q : Vec4 => (q,proj4CLM i)) S.U_shell (S.U_shell×ˢ (Set.univ : Set Grad4)) :=
      fun _ hq => ⟨hq,mem_univ _⟩
    have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec4×Grad4 => radialGradientCorrectionCLM S g p.1 p.2)
        (S.U_shell×ˢ (Set.univ : Set Grad4)) := radialGradientCorrection_joint_smooth D
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec4 => (q,proj4CLM i)) S.U_shell :=
      contDiffOn_id.prodMk contDiffOn_const
    change ContinuousOn ((fun p : Vec4×Grad4 => radialGradientCorrectionCLM S g p.1 p.2) ∘
      (fun q : Vec4 => (q,proj4CLM i))) S.U_shell
    exact (hs.comp hc hm).continuousOn
  have hb' (i : Fin 4) := (compactNativeShell_compact S).exists_bound_of_continuousOn
    ((hb i).mono (compactNativeShell_subset S))
  choose c hc using hb'
  refine ⟨∑ i : Fin 4, ‖basisVec4 i‖*|c i|,by positivity,?_⟩
  intro q hq v
  rw [radialGradientCorrectionCLM_apply]
  refine (radialGradientCorrection_norm_bound S g q v).trans
    (mul_le_mul_of_nonneg_right (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((hc i q (smallerNativeShell_subset_compact S hq)).trans (le_abs_self _)) (norm_nonneg _)) (norm_nonneg _))

lemma horizonP_radialEquation {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {f : Vec4→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.U_shell)
    (hr : ∀ q∈S.U_shell, f (retractSection S q)=f q)
    {x : Vec4} (hx : x∈S.U_shell) :
    fderiv ℝ (fderiv ℝ f) x=
      radialGradientCorrectionCLM S g x (fderiv ℝ f (retractSection S x))+
      pullHess (fderiv ℝ (retractSection S) x) (horizonP S g f (retractSection S x)) := by
  ext u v
  rw [hessian_radial_comp_eval S.isOpen_shell (fun _ hq => hq.1)
    (fun _ hq => retractSection_mem S hq) (retractSection_smooth S) hf hr hx]
  simp only [radialGradientCorrectionCLM_apply,radialGradientCorrection,_root_.add_apply,pullHess_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.compL_apply,horizonP,_root_.sub_apply]
  rw [retractSection_deriv_tangent S hx u,retractSection_deriv_tangent S hx v]
  ring

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
