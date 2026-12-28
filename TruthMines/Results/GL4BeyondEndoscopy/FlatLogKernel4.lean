-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.MellinKernelDerivatives4
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Rapidly decreasing logarithmic kernels extend flatly through the origin

A closed differential recurrence in the logarithmic variable controls
all derivatives of the genuine real-radius kernels, including the dual
factor of inverse square-root of the discriminant. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Asymptotics
open scoped Classical Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

/-- Uniform rapid decay on every half-line, for every actual derivative. -/
def RapidLogDerivatives4 (G : ℝ→ℂ) : Prop :=
  ∀ n N : ℕ,∀ a : ℝ,∃ C : ℝ,0<C ∧ ∀ x : ℝ,a≤x→
    ‖iteratedDeriv n G x‖≤C*Real.exp (-(N:ℝ)*x)

def weightedLogJet4 (ρ κ : ℝ) (G : ℝ→ℂ) : ℕ→ℝ→ℂ
  | 0 => G
  | n+1 => fun x=>(ρ-(n:ℝ)) • weightedLogJet4 ρ κ G n x -
      κ • deriv (weightedLogJet4 ρ κ G n) x

theorem weightedLogJet4_contDiff (ρ κ : ℝ) (G : ℝ→ℂ) (hG : ContDiff ℝ (⊤:ℕ∞) G) (n : ℕ) :
    ContDiff ℝ (⊤:ℕ∞) (weightedLogJet4 ρ κ G n) := by
  induction n with
  | zero => exact hG
  | succ n ih =>
    have hD : ContDiff ℝ (⊤:ℕ∞) (deriv (weightedLogJet4 ρ κ G n)) := (contDiff_infty_iff_deriv.mp ih).2
    exact (ih.const_smul _).sub (hD.const_smul _)

theorem weightedLogJet4_rapid (ρ κ : ℝ) (G : ℝ→ℂ) (hG : ContDiff ℝ (⊤:ℕ∞) G)
    (hR : RapidLogDerivatives4 G) (n : ℕ) : RapidLogDerivatives4 (weightedLogJet4 ρ κ G n) := by
  induction n with
  | zero => exact hR
  | succ n ih =>
    intro j N a
    obtain ⟨C,hC,hCb⟩ := ih j N a
    obtain ⟨B,hB,hBb⟩ := ih (j+1) N a
    let F := weightedLogJet4 ρ κ G n
    have hF := weightedLogJet4_contDiff ρ κ G hG n
    have hD : ContDiff ℝ (⊤:ℕ∞) (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
    refine ⟨1+|ρ-(n:ℝ)| * C+|κ| * B,by positivity,fun x hx=>?_⟩
    have hF' : ContDiffAt ℝ j F x := hF.contDiffAt.of_le (by exact_mod_cast (le_top : (j:ℕ∞)≤⊤))
    have hD' : ContDiffAt ℝ j (deriv F) x := hD.contDiffAt.of_le (by exact_mod_cast (le_top : (j:ℕ∞)≤⊤))
    change ‖iteratedDeriv j (fun x=> (ρ-(n:ℝ)) • F x-κ • deriv F x) x‖≤_
    rw [iteratedDeriv_fun_sub (hF'.const_smul _) (hD'.const_smul _)]
    rw [show (fun x=> (ρ-(n:ℝ)) • F x)=(ρ-(n:ℝ)) • F from rfl,
      show (fun x=>κ • deriv F x)=κ • deriv F from rfl,
      iteratedDeriv_const_smul hF',iteratedDeriv_const_smul hD',←iteratedDeriv_succ']
    apply (norm_sub_le _ _).trans
    simp only [norm_smul,Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hCb x hx) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hBb x hx) (abs_nonneg _))).trans (by nlinarith [Real.exp_pos (-(N:ℝ)*x)])

def flatLogJet4 (ρ κ : ℝ) (G : ℝ→ℂ) (m : ℝ) (n : ℕ) (s : ℝ) : ℂ :=
  if 0<s then (s^(ρ-(n:ℝ)) : ℝ) • weightedLogJet4 ρ κ G n (Real.log m - κ*Real.log s) else 0

theorem flatLogJet4_bound (ρ κ : ℝ) (hκ : 0<κ) (G : ℝ→ℂ) (hG : ContDiff ℝ (⊤:ℕ∞) G)
    (hR : RapidLogDerivatives4 G) (n N P : ℕ) (R : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ m : ℝ,1≤m→∀ s : ℝ,0<s→s≤R→
      ‖flatLogJet4 ρ κ G m n s‖≤C*m^(-(N:ℝ))*s^(P:ℝ) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (max (N:ℝ) (((P:ℝ)-ρ+n)/κ))
  have hLN : (N:ℝ)≤L := (le_max_left _ _).trans hL.le
  have hLP : (P:ℝ)≤ρ-(n:ℝ)+κ*(L:ℝ) := by
    have h := (div_lt_iff₀ hκ).mp ((le_max_right _ _).trans_lt hL)
    linarith
  let B := max 1 R
  have hB : 0<B := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨C,hC,hCb⟩ := weightedLogJet4_rapid ρ κ G hG hR n 0 L (-κ*Real.log B)
  let e := ρ-(n:ℝ)+κ*(L:ℝ)-(P:ℝ)
  have he : 0≤e := by unfold e; linarith
  refine ⟨C*B^e,mul_pos hC (Real.rpow_pos_of_pos hB _),fun m hm s hs hsR=>?_⟩
  have hm0 : 0<m := zero_lt_one.trans_le hm
  have hlog : -κ*Real.log B≤Real.log m-κ*Real.log s := by
    have h := Real.log_le_log hs (show s≤B from hsR.trans (le_max_right _ _))
    have hm' := Real.log_nonneg hm
    nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr h)]
  rw [flatLogJet4,ite_eq_left hs,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hs.le _)]
  have hjet := hCb _ hlog
  rw [iteratedDeriv_zero] at hjet
  apply (mul_le_mul_of_nonneg_left hjet (Real.rpow_nonneg hs.le _)).trans
  have hpow : Real.exp (-(L:ℝ)*(Real.log m-κ*Real.log s))=m^(-(L:ℝ))*s^(κ*(L:ℝ)) := by
    rw [Real.rpow_def_of_pos hm0,Real.rpow_def_of_pos hs,←Real.exp_add]
    congr 1
    ring
  rw [hpow]
  calc
    _ = C*m^(-(L:ℝ))*(s^(ρ-(n:ℝ))*s^(κ*(L:ℝ))) := by ring
    _ = C*m^(-(L:ℝ))*(s^(P:ℝ)*s^e) := by
      have heq : s^(ρ-(n:ℝ))*s^(κ*(L:ℝ))=s^(P:ℝ)*s^e := by
        rw [←Real.rpow_add hs,←Real.rpow_add hs]
        congr 1
        unfold e
        ring
      rw [heq]
    _ ≤ C*m^(-(N:ℝ))*(s^(P:ℝ)*B^e) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm (by linarith)) hC.le
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le (show s≤B from hsR.trans (le_max_right _ _)) he) (Real.rpow_nonneg hs.le _)
      · positivity
      · positivity
    _ = _ := by ring

theorem flatLogJet4_hasDerivAt_pos (ρ κ : ℝ) (G : ℝ→ℂ) (hG : ContDiff ℝ (⊤:ℕ∞) G)
    (m : ℝ) (n : ℕ) (s : ℝ) (hs : 0<s) :
    HasDerivAt (flatLogJet4 ρ κ G m n) (flatLogJet4 ρ κ G m (n+1) s) s := by
  let F := weightedLogJet4 ρ κ G n
  let y := Real.log m-κ*Real.log s
  have hF := weightedLogJet4_contDiff ρ κ G hG n
  have hD : HasDerivAt F (deriv F y) y := (hF.differentiable (by simp) y).hasDerivAt
  have hY : HasDerivAt (fun s : ℝ=>Real.log m-κ*Real.log s) (-(κ*s⁻¹)) s :=
    (hasDerivAt_const s _).sub ((Real.hasDerivAt_log hs.ne').const_mul κ) |>.congr_deriv (by ring)
  have hp := Real.hasDerivAt_rpow_const (p:=ρ-(n:ℝ)) (Or.inl hs.ne')
  have h := hp.smul (hD.scomp_of_eq s hY rfl)
  apply (h.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    change 0<x at hx
    simp [flatLogJet4,hx,F,Function.comp_apply])).congr_deriv
  rw [flatLogJet4,ite_eq_left hs,weightedLogJet4]
  push_cast
  have he : s^(ρ-(n:ℝ))*s⁻¹=s^(ρ-(n:ℝ)-1) := by
    rw [←Real.rpow_neg_one,←Real.rpow_add hs]
    simp only [sub_eq_add_neg]
  simp only [y,F,smul_sub,smul_smul]
  rw [show ρ-((n:ℝ)+1)=ρ-(n:ℝ)-1 by ring]
  rw [show s^(ρ-(n:ℝ))* (-(κ*s⁻¹))= -κ*s^(ρ-(n:ℝ)-1) by rw [←he]; ring]
  simp only [Function.comp_apply]
  rw [show -κ*s^(ρ-(n:ℝ)-1)= -(s^(ρ-(n:ℝ)-1)*κ) by ring,
    neg_smul,show (ρ-(n:ℝ))*s^(ρ-(n:ℝ)-1)=s^(ρ-(n:ℝ)-1)*(ρ-(n:ℝ)) by ring]
  abel

theorem flatLogJet4_hasDerivAt (ρ κ : ℝ) (hκ : 0<κ) (G : ℝ→ℂ) (hG : ContDiff ℝ (⊤:ℕ∞) G)
    (hR : RapidLogDerivatives4 G) (m : ℝ) (hm : 1≤m) (n : ℕ) (s : ℝ) :
    HasDerivAt (flatLogJet4 ρ κ G m n) (flatLogJet4 ρ κ G m (n+1) s) s := by
  rcases lt_trichotomy s 0 with h|rfl|h
  · have hEq : flatLogJet4 ρ κ G m n =ᶠ[𝓝 s] (fun _=>0) := by
      filter_upwards [Iio_mem_nhds h] with x hx
      simp [flatLogJet4,not_lt.mpr hx.le]
    rw [flatLogJet4,ite_eq_right (not_lt.mpr h.le)]
    exact (hasDerivAt_const s (0:ℂ)).congr_of_eventuallyEq hEq
  · obtain ⟨C,hC,hB⟩ := flatLogJet4_bound ρ κ hκ G hG hR n 0 2 1
    have hzero (k : ℕ) : flatLogJet4 ρ κ G m k 0=0 := by simp [flatLogJet4]
    rw [hzero,hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add,hzero,smul_zero,sub_zero]
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (lt_min zero_lt_one (div_pos hε hC))] with s hs
    have hs' : |s|<min 1 (ε/C) := by simpa [Metric.mem_ball,Real.dist_eq] using hs
    by_cases hp : 0<s
    · have h := hB m hm s hp ((abs_lt.mp (hs'.trans_le (min_le_left _ _))).2.le)
      simp only [Nat.cast_zero,neg_zero,Real.rpow_zero,mul_one,show ((2:ℕ):ℝ)=2 by rfl,Real.rpow_two] at h
      apply h.trans
      rw [Real.norm_eq_abs,abs_of_pos hp]
      have hc : s≤ε/C := (abs_lt.mp (hs'.trans_le (min_le_right _ _))).2.le
      have hco := (le_div_iff₀ hC).mp hc
      nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hco)]
    · simp [flatLogJet4,hp,mul_nonneg hε.le]
  · exact flatLogJet4_hasDerivAt_pos ρ κ G hG m n s h

theorem flatLogJet4_iteratedDeriv (ρ κ : ℝ) (hκ : 0<κ) (G : ℝ→ℂ) (hG : ContDiff ℝ (⊤:ℕ∞) G)
    (hR : RapidLogDerivatives4 G) (m : ℝ) (hm : 1≤m) (n : ℕ) :
    iteratedDeriv n (flatLogJet4 ρ κ G m 0)=flatLogJet4 ρ κ G m n := by
  induction n with
  | zero => rw [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext s
    exact (flatLogJet4_hasDerivAt ρ κ hκ G hG hR m hm n s).deriv

theorem flatLogJet4_contDiff (ρ κ : ℝ) (hκ : 0<κ) (G : ℝ→ℂ) (hG : ContDiff ℝ (⊤:ℕ∞) G)
    (hR : RapidLogDerivatives4 G) (m : ℝ) (hm : 1≤m) :
    ContDiff ℝ (⊤:ℕ∞) (flatLogJet4 ρ κ G m 0) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [flatLogJet4_iteratedDeriv ρ κ hκ G hG hR m hm n]
  exact fun s=>(flatLogJet4_hasDerivAt ρ κ hκ G hG hR m hm n s).differentiableAt

end TruthMines.Results.GL4BeyondEndoscopy
