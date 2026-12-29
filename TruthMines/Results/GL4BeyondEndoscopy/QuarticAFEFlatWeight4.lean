-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.FlatLogKernel4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticAFEWeights4
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # The genuine primary and dual AFE weights are infinitely flat at discriminant zero -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Classical Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

def gaussianLogComplex4 (x : ℝ) : ℂ := (gaussianCutoffF (Real.exp x):ℂ)

theorem gaussianLogComplex4_contDiff : ContDiff ℝ (⊤:ℕ∞) gaussianLogComplex4 :=
  Complex.ofRealCLM.contDiff.comp contDiff_gaussianLogCutoff4

private theorem rapidLog_extendHalfline4 (G : ℝ→ℂ) (hG : ContDiff ℝ (⊤:ℕ∞) G)
    (hD : ∀ n N : ℕ,∃ C : ℝ,0<C ∧ ∀ x : ℝ,0≤x→‖iteratedDeriv n G x‖≤C*Real.exp (-(N:ℝ)*x)) :
    RapidLogDerivatives4 G := by
  intro n N a
  obtain ⟨C,hC,hCb⟩ := hD n N
  have hcont := hG.continuous_iteratedDeriv n (by exact_mod_cast (le_top : (n:ℕ∞)≤⊤))
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=a) (b:=0)).bddAbove_image hcont.norm.continuousOn
  refine ⟨C+max 0 B,by positivity,fun x hx=>?_⟩
  rcases le_total 0 x with h|h
  · exact (hCb x h).trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left (0:ℝ) B]) (Real.exp_nonneg _))
  · have hN : 0≤ -(N:ℝ)*x := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg _)) h
    have hE := Real.one_le_exp_iff.mpr hN
    exact (hB ⟨x,⟨hx,h⟩,rfl⟩).trans ((le_max_right _ _).trans
      (by nlinarith [mul_nonneg (show 0≤max 0 B from le_max_left _ _) (sub_nonneg.mpr hE),Real.exp_pos (-(N:ℝ)*x)]))

theorem gaussianLogComplex4_rapid : RapidLogDerivatives4 gaussianLogComplex4 := by
  apply rapidLog_extendHalfline4 _ gaussianLogComplex4_contDiff
  intro n N
  obtain ⟨C,hC,hCb⟩ := exists_iteratedDeriv_gaussianLogCutoff4_decay n N
  refine ⟨C,hC,fun x hx=>?_⟩
  have h := Complex.ofRealLI.norm_iteratedFDeriv_comp_left contDiff_gaussianLogCutoff4.contDiffAt
    (x:=x) (i:=n) (by exact_mod_cast (le_top : (n:ℕ∞)≤⊤))
  change ‖iteratedFDeriv ℝ n gaussianLogComplex4 x‖=‖iteratedFDeriv ℝ n (fun x : ℝ=>gaussianCutoffF (Real.exp x)) x‖ at h
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  rw [h,Real.norm_eq_abs]
  exact hCb x hx

def dualLogComplex4 (r : ℕ) (x : ℝ) : ℂ := dualArchKernel4 r (Real.exp x)

theorem dualLogComplex4_contDiff (r : ℕ) (hr : r≤3) : ContDiff ℝ (⊤:ℕ∞) (dualLogComplex4 r) :=
  contDiff_dualArchLogKernel4 r hr

theorem dualLogComplex4_rapid (r : ℕ) (hr : r≤3) : RapidLogDerivatives4 (dualLogComplex4 r) := by
  intro n N a
  obtain ⟨C,hC,hCb⟩ := exists_iteratedDeriv_dualArchLogKernel4_decay r hr (σ:=(N:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) N]) n
  refine ⟨C*Real.exp (-a),by positivity,fun x hx=>?_⟩
  apply (hCb x).trans
  rw [mul_assoc,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC.le

def positiveFlatAFEWeight4 (r : ℕ) (m α s : ℝ) : ℂ :=
  flatLogJet4 0 α gaussianLogComplex4 m 0 s+
    m • flatLogJet4 (-1/2) (1-α) (dualLogComplex4 r) m 0 s

def signedFlatAFEWeight4 (r : ℕ) (m α s : ℝ) : ℂ :=
  positiveFlatAFEWeight4 r m α s+positiveFlatAFEWeight4 r m α (-s)

theorem positiveFlatAFEWeight4_eq (r : ℕ) (m α s : ℝ) (hm : 0<m) (hs : 0<s) :
    positiveFlatAFEWeight4 r m α s=quarticAFEWeight4 r m s α := by
  have hExp (θ : ℝ) : Real.exp (Real.log m-θ*Real.log s)=m/s^θ := by
    rw [Real.exp_sub,Real.exp_log hm,Real.rpow_def_of_pos hs]
    congr 2
    ring
  unfold positiveFlatAFEWeight4 flatLogJet4 weightedLogJet4 quarticAFEWeight4 gaussianLogComplex4 dualLogComplex4
  simp only [hs,ite_true,Nat.cast_zero,sub_zero,Real.rpow_zero,one_smul,hExp]
  rw [smul_smul,Complex.real_smul]
  rw [show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg hs.le,←Real.sqrt_eq_rpow]
  simp only [div_eq_mul_inv]

theorem signedFlatAFEWeight4_eq (r : ℕ) (m α s : ℝ) (hm : 0<m) (hs : s≠0) :
    signedFlatAFEWeight4 r m α s=quarticAFEWeight4 r m |s| α := by
  rcases lt_or_gt_of_ne hs with h|h
  · have h0 : positiveFlatAFEWeight4 r m α s=0 := by simp [positiveFlatAFEWeight4,flatLogJet4,not_lt.mpr h.le]
    rw [signedFlatAFEWeight4,h0,zero_add,abs_of_neg h,positiveFlatAFEWeight4_eq r m α (-s) hm (by linarith)]
  · have h0 : positiveFlatAFEWeight4 r m α (-s)=0 := by simp [positiveFlatAFEWeight4,flatLogJet4,show ¬0< -s from by linarith]
    rw [signedFlatAFEWeight4,h0,add_zero,abs_of_pos h,positiveFlatAFEWeight4_eq r m α s hm h]

theorem positiveFlatAFEWeight4_contDiff (r : ℕ) (hr : r≤3) (m α : ℝ) (hm : 1≤m) (hα : 0<α) (hα' : α<1) :
    ContDiff ℝ (⊤:ℕ∞) (positiveFlatAFEWeight4 r m α) :=
  (flatLogJet4_contDiff 0 α hα _ gaussianLogComplex4_contDiff gaussianLogComplex4_rapid m hm).add
    ((flatLogJet4_contDiff (-1/2) (1-α) (sub_pos.mpr hα') _ (dualLogComplex4_contDiff r hr) (dualLogComplex4_rapid r hr) m hm).const_smul m)

theorem signedFlatAFEWeight4_contDiff (r : ℕ) (hr : r≤3) (m α : ℝ) (hm : 1≤m) (hα : 0<α) (hα' : α<1) :
    ContDiff ℝ (⊤:ℕ∞) (signedFlatAFEWeight4 r m α) := by
  have h := positiveFlatAFEWeight4_contDiff r hr m α hm hα hα'
  exact h.add (h.comp contDiff_id.neg)

theorem positiveFlatAFEWeight4_iteratedDeriv (r : ℕ) (hr : r≤3) (m α : ℝ) (hm : 1≤m)
    (hα : 0<α) (hα' : α<1) (n : ℕ) (s : ℝ) :
    iteratedDeriv n (positiveFlatAFEWeight4 r m α) s=
      flatLogJet4 0 α gaussianLogComplex4 m n s+
      m • flatLogJet4 (-1/2) (1-α) (dualLogComplex4 r) m n s := by
  let F := flatLogJet4 0 α gaussianLogComplex4 m 0
  let G := flatLogJet4 (-1/2) (1-α) (dualLogComplex4 r) m 0
  have hF : ContDiffAt ℝ n F s := (flatLogJet4_contDiff 0 α hα _ gaussianLogComplex4_contDiff gaussianLogComplex4_rapid m hm).contDiffAt.of_le
    (by exact_mod_cast (le_top : (n:ℕ∞)≤⊤))
  have hG : ContDiffAt ℝ n G s :=
    (flatLogJet4_contDiff (-1/2) (1-α) (sub_pos.mpr hα') _ (dualLogComplex4_contDiff r hr) (dualLogComplex4_rapid r hr) m hm).contDiffAt.of_le
      (by exact_mod_cast (le_top : (n:ℕ∞)≤⊤))
  change iteratedDeriv n (fun x=>F x+m • G x) s=_
  rw [iteratedDeriv_fun_add hF (hG.const_smul _),iteratedDeriv_fun_const_smul hG]
  unfold F G
  rw [flatLogJet4_iteratedDeriv 0 α hα _ gaussianLogComplex4_contDiff gaussianLogComplex4_rapid m hm,
    flatLogJet4_iteratedDeriv (-1/2) (1-α) (sub_pos.mpr hα') _ (dualLogComplex4_contDiff r hr) (dualLogComplex4_rapid r hr) m hm]

theorem positiveFlatAFEWeight4_jetBound (r : ℕ) (hr : r≤3) (α : ℝ) (hα : 0<α) (hα' : α<1)
    (n N P : ℕ) (R : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ m : ℝ,1≤m→∀ s : ℝ,s≤R→
      ‖iteratedDeriv n (positiveFlatAFEWeight4 r m α) s‖≤C*m^(-(N:ℝ))*|s|^(P:ℝ) := by
  obtain ⟨A,hA,hAb⟩ := flatLogJet4_bound 0 α hα _ gaussianLogComplex4_contDiff gaussianLogComplex4_rapid n N P R
  obtain ⟨B,hB,hBb⟩ := flatLogJet4_bound (-1/2) (1-α) (sub_pos.mpr hα') _ (dualLogComplex4_contDiff r hr)
    (dualLogComplex4_rapid r hr) n (N+1) P R
  refine ⟨A+B,add_pos hA hB,fun m hm s hs=>?_⟩
  rw [positiveFlatAFEWeight4_iteratedDeriv r hr m α hm hα hα' n s]
  by_cases hp : 0<s
  · apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hm),abs_of_pos hp]
    apply (add_le_add (hAb m hm s hp hs) (mul_le_mul_of_nonneg_left (hBb m hm s hp hs) (zero_le_one.trans hm))).trans_eq
    have he : m*m^(-((N+1:ℕ):ℝ))=m^(-(N:ℝ)) := by
      nth_rewrite 1 [←Real.rpow_one m]
      rw [←Real.rpow_add (zero_lt_one.trans_le hm)]
      congr 1
      push_cast
      ring
    rw [←mul_assoc, mul_left_comm m B,he]
    ring
  · simp [flatLogJet4,hp]
    positivity

theorem signedFlatAFEWeight4_jetBound (r : ℕ) (hr : r≤3) (α : ℝ) (hα : 0<α) (hα' : α<1)
    (n N P : ℕ) (R : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ m : ℝ,1≤m→∀ s : ℝ,|s|≤R→
      ‖iteratedFDeriv ℝ n (signedFlatAFEWeight4 r m α) s‖≤C*m^(-(N:ℝ))*|s|^(P:ℝ) := by
  obtain ⟨C,hC,hCb⟩ := positiveFlatAFEWeight4_jetBound r hr α hα hα' n N P R
  refine ⟨2*C,by positivity,fun m hm s hs=>?_⟩
  let F := positiveFlatAFEWeight4 r m α
  have hF : ContDiff ℝ n F := (positiveFlatAFEWeight4_contDiff r hr m α hm hα hα').of_le
    (by exact_mod_cast (le_top : (n:ℕ∞)≤⊤))
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hEq : signedFlatAFEWeight4 r m α=F+F ∘ ((-1:ℝ) • (id : ℝ→ℝ)) := by
    funext s
    simp [signedFlatAFEWeight4,F,smul_eq_mul,Function.comp_apply]
  have hComp : ContDiff ℝ n (F ∘ ((-1:ℝ) • (id : ℝ→ℝ))) := hF.comp (contDiff_id.const_smul (-1:ℝ))
  rw [hEq,iteratedDeriv_add hF.contDiffAt hComp.contDiffAt,
    show F ∘ ((-1:ℝ) • (id : ℝ→ℝ))=(fun x : ℝ=>F (-1*x)) from rfl,
    iteratedDeriv_comp_const_smul hF (-1)]
  simp only [Pi.smul_apply,neg_one_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have h₁ := hCb m hm s ((le_abs_self _).trans hs)
  have h₂ := hCb m hm (-s) ((neg_le_abs _).trans hs)
  rw [abs_neg] at h₂
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end TruthMines.Results.GL4BeyondEndoscopy
