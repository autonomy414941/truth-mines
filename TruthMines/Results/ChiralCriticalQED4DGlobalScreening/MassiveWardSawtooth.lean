/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MassiveHessianSchur
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.GaugeLinearDecomposition
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Actual massive lattice Ward identity and half-period cut

Gauge invariance is differentiated twice on the real link-coordinate
space; the genuine periodic sawtooth has exactly one wrap cut.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix Filter
open scoped BigOperators Matrix Topology
open TruthMines.Core.MeasureTheory.GaugeTheory

section Ward

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem wilsonEffectiveAction_gauge (κ : ℝ) (Nf : ℕ) (θ : NoncompactGaugeConfig L)
    (χ : Site4D L→ℝ) :
    wilsonEffectiveAction κ Nf (θ+gaugeGradient χ) = wilsonEffectiveAction κ Nf θ := by
  unfold wilsonEffectiveAction
  rw [show θ+gaugeGradient χ = (fun e => θ e+fwdDiff e.2 χ e.1) from rfl,
    wilsonDiracMatrix_det_gauge]

theorem staggeredEffectiveAction_gauge (m : ℝ) (Nf : ℕ) (θ : NoncompactGaugeConfig L)
    (χ : Site4D L→ℝ) :
    staggeredEffectiveAction m Nf (θ+gaugeGradient χ) = staggeredEffectiveAction m Nf θ := by
  unfold staggeredEffectiveAction
  rw [show θ+gaugeGradient χ = (fun e => θ e+fwdDiff e.2 χ e.1) from rfl,
    staggeredDiracMatrix_det_gauge]

private theorem gauge_direction_zero (Γ : NoncompactGaugeConfig L→ℝ)
    (hΓ : ContDiff ℝ 2 Γ)
    (hgauge : ∀ θ χ, Γ (θ+gaugeGradient χ)=Γ θ)
    (θ : NoncompactGaugeConfig L) (χ : Site4D L→ℝ) :
    fderiv ℝ Γ θ (gaugeGradient χ) = 0 := by
  have he : (fun t : ℝ => Γ (θ+t • gaugeGradient χ)) = fun _ => Γ θ := by
    funext t
    have hh := (gaugeGradientLinear L).map_smul t χ
    change gaugeGradient (t • χ)=t • gaugeGradient χ at hh
    rw [← hh]
    exact hgauge θ (t • χ)
  have hp : HasDerivAt (fun t : ℝ => θ+t • gaugeGradient χ) (gaugeGradient χ) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (gaugeGradient χ)).const_add θ
  have hf : HasFDerivAt Γ (fderiv ℝ Γ θ) (θ+(0:ℝ) • gaugeGradient χ) := by
    simpa using (hΓ.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
  have h := hf.comp_hasDerivAt 0 hp
  change HasDerivAt (fun t : ℝ => Γ (θ+t • gaugeGradient χ)) (fderiv ℝ Γ θ (gaugeGradient χ)) 0 at h
  rw [he] at h
  exact h.unique (hasDerivAt_const 0 (Γ θ))

private theorem hessian_apply_eq (Γ : NoncompactGaugeConfig L→ℝ)
    (hΓ : ContDiff ℝ 2 Γ) (θ v w : NoncompactGaugeConfig L) :
    fderiv ℝ (fun t => fderiv ℝ Γ t v) θ w =
      (fderiv ℝ (fderiv ℝ Γ) θ w) v := by
  have hc : ContDiff ℝ 1 (fderiv ℝ Γ) := hΓ.fderiv_right (by norm_num)
  rw [fderiv_clm_apply (hc.contDiffAt.differentiableAt (by norm_num)) (differentiableAt_const v)]
  simp

private theorem singleLinkDirection_sum (v : NoncompactGaugeConfig L) :
    (∑ q : Link4D L, v q • singleLinkDirection q) = v := by
  classical
  funext q
  simp [Finset.sum_apply,singleLinkDirection,Pi.smul_apply,Pi.single_apply,smul_eq_mul]

private theorem ward_hessian (Γ : NoncompactGaugeConfig L→ℝ)
    (hΓ : ContDiff ℝ 2 Γ)
    (hgauge : ∀ θ χ, Γ (θ+gaugeGradient χ)=Γ θ)
    (θ : NoncompactGaugeConfig L) (p : Link4D L) (χ : Site4D L→ℝ) :
    (∑ q : Link4D L,
      fderiv ℝ (fun t => fderiv ℝ Γ t (singleLinkDirection q)) θ (singleLinkDirection p) *
        gaugeGradient χ q) = 0 := by
  let A := fderiv ℝ (fderiv ℝ Γ) θ (singleLinkDirection p)
  have hzero : (fun t : NoncompactGaugeConfig L => fderiv ℝ Γ t (gaugeGradient χ)) =
      fun _ => 0 := funext fun t => gauge_direction_zero Γ hΓ hgauge t χ
  have hz : A (gaugeGradient χ)=0 := by
    rw [show A (gaugeGradient χ)=
      fderiv ℝ (fun t => fderiv ℝ Γ t (gaugeGradient χ)) θ (singleLinkDirection p) from
      (hessian_apply_eq Γ hΓ θ (gaugeGradient χ) (singleLinkDirection p)).symm,
      hzero]
    simp
  calc
    _ = ∑ q : Link4D L, gaugeGradient χ q * A (singleLinkDirection q) := by
      apply Finset.sum_congr rfl; intro q _
      rw [hessian_apply_eq Γ hΓ]
      exact mul_comm _ _
    _ = A (∑ q : Link4D L, gaugeGradient χ q • singleLinkDirection q) := by
      simp only [map_sum,map_smul,smul_eq_mul]
    _ = _ := by rw [singleLinkDirection_sum,hz]

/-- Genuine real gauge-gradient null direction of the massive Wilson Hessian. -/
theorem wilsonLinkHessian_ward (κ : ℝ) (hκ : |κ|<1/8) (Nf : ℕ)
    (θ : NoncompactGaugeConfig L) (p : Link4D L) (χ : Site4D L→ℝ) :
    (∑ q : Link4D L, wilsonLinkHessian κ Nf θ p q*gaugeGradient χ q) = 0 :=
  ward_hessian _ (wilsonEffectiveAction_contDiff κ hκ Nf)
    (wilsonEffectiveAction_gauge κ Nf) θ p χ

theorem staggeredLinkHessian_ward (hEven : ∀ μ,2∣L μ) (m : ℝ) (hm : 0<m)
    (Nf : ℕ) (θ : NoncompactGaugeConfig L) (p : Link4D L) (χ : Site4D L→ℝ) :
    (∑ q : Link4D L, staggeredLinkHessian m Nf θ p q*gaugeGradient χ q) = 0 :=
  ward_hessian _ (staggeredEffectiveAction_contDiff hEven m hm Nf)
    (staggeredEffectiveAction_gauge m Nf) θ p χ

end Ward

section Sawtooth

private theorem cyclic_val_step {N : ℕ} [NeZero N] (hN : 4≤N) (a : ZMod N) :
    ((a+1).val:ℝ)-(a.val:ℝ) = if a.val+1=N then 1-(N:ℝ) else 1 := by
  have h1 : (1:ZMod N).val=1 := by
    simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (show 1<N by omega)
  rw [ZMod.val_add,h1]
  by_cases he : a.val+1=N
  · rw [he,Nat.mod_self,ite_eq_left rfl]
    have hr : (a.val:ℝ)+1=N := by exact_mod_cast he
    simp only [Nat.cast_zero,zero_sub]
    linarith
  · have hl : a.val+1<N := by have h := ZMod.val_lt a; omega
    rw [Nat.mod_eq_of_lt hl,ite_eq_right he]
    push_cast
    ring

private theorem cyclic_wrap_iff {N : ℕ} [NeZero N] (hN : 4≤N) (b : ZMod N) :
    ((b-((N/2+1:ℕ):ZMod N)).val+1=N) ↔ b.val=N/2 := by
  let a := b-((N/2+1:ℕ):ZMod N)
  have h1 : (1:ZMod N).val=1 := by
    simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (show 1<N by omega)
  have hw : a.val+1=N ↔ a+1=0 := by
    rw [← ZMod.val_eq_zero (a+1),ZMod.val_add,h1]
    have ha := ZMod.val_lt a
    constructor
    · intro h; rw [h,Nat.mod_self]
    · intro h
      by_contra! hn
      have hl : a.val+1<N := by omega
      rw [Nat.mod_eq_of_lt hl] at h
      omega
  change a.val+1=N ↔ _
  rw [hw,show a+1=b-((N/2:ℕ):ZMod N) by unfold a; push_cast; ring,sub_eq_zero]
  have hh : (((N/2:ℕ):ZMod N)).val=N/2 := ZMod.val_natCast_of_lt (by omega)
  constructor
  · intro h; rw [h,hh]
  · intro h
    apply ZMod.val_injective N
    rw [h,hh]

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The sawtooth based at x has its one wrap at relative coordinate Lν/2. -/
def relativeHalfSawtooth (x : Site4D L) (ν : Fin 4) (u : Site4D L) : ℝ :=
  ((u ν-x ν-((L ν/2+1:ℕ):ZMod (L ν))).val:ℝ)

theorem relativeHalfSawtooth_gradient (hL : ∀ μ,4≤L μ) (x u : Site4D L) (ν μ : Fin 4) :
    gaugeGradient (relativeHalfSawtooth x ν) (u,μ) =
      if μ=ν then 1-(L ν:ℝ)*(if (u ν-x ν).val=L ν/2 then 1 else 0) else 0 := by
  by_cases h : μ=ν
  · subst μ
    unfold gaugeGradient fwdDiff relativeHalfSawtooth
    simp only [shiftSite,Function.update_self]
    rw [show u ν+1-x ν-((L ν/2+1:ℕ):ZMod (L ν)) =
      (u ν-x ν-((L ν/2+1:ℕ):ZMod (L ν)))+1 by ring,
      cyclic_val_step (hL ν)]
    simp only [cyclic_wrap_iff (hL ν),ite_true]
    split <;> ring
  · simp [gaugeGradient,fwdDiff,relativeHalfSawtooth,shiftSite,Function.update_of_ne (Ne.symm h),h]

private theorem ward_row_cut (H : Link4D L→Link4D L→ℝ)
    (hWard : ∀ p χ, ∑ q : Link4D L, H p q*gaugeGradient χ q=0)
    (hL : ∀ μ,4≤L μ) (x : Site4D L) (μ ν : Fin 4) :
    (∑ z : Site4D L, H (x,μ) (x+z,ν)) =
      (L ν:ℝ)*∑ z : Site4D L, if (z ν).val=L ν/2 then H (x,μ) (x+z,ν) else 0 := by
  have hz : (∑ u : Site4D L, H (x,μ) (u,ν)*
      (1-(L ν:ℝ)*(if (u ν-x ν).val=L ν/2 then 1 else 0)))=0 := by
    calc
      _ = ∑ u : Site4D L, ∑ α : Fin 4,
          H (x,μ) (u,α)*gaugeGradient (relativeHalfSawtooth x ν) (u,α) := by
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_eq_single ν]
        · rw [relativeHalfSawtooth_gradient hL,ite_eq_left rfl]
        · intro α _ ha
          rw [relativeHalfSawtooth_gradient hL,ite_eq_right ha,mul_zero]
        · simp
      _ = _ := by simpa only [Fintype.sum_prod_type] using hWard (x,μ) (relativeHalfSawtooth x ν)
  have he : (∑ u : Site4D L, H (x,μ) (u,ν)*
      (1-(L ν:ℝ)*(if (u ν-x ν).val=L ν/2 then 1 else 0))) =
      (∑ u : Site4D L, H (x,μ) (u,ν)) -
        (L ν:ℝ)*∑ u : Site4D L, if (u ν-x ν).val=L ν/2 then H (x,μ) (u,ν) else 0 := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    split <;> ring
  rw [he] at hz
  have hh := sub_eq_zero.mp hz
  have hleft := Equiv.sum_comp (Equiv.addLeft x) (fun u : Site4D L => H (x,μ) (u,ν))
  have hright := Equiv.sum_comp (Equiv.addLeft x) (fun u : Site4D L =>
    if (u ν-x ν).val=L ν/2 then H (x,μ) (u,ν) else 0)
  rw [← hleft,← hright] at hh
  change (∑ z : Site4D L, H (x,μ) (x+z,ν)) = (L ν:ℝ)*∑ z : Site4D L, if ((x+z) ν-x ν).val=L ν/2 then H (x,μ) (x+z,ν) else 0 at hh
  simpa only [Pi.add_apply,add_sub_cancel_left] using hh

private theorem averagedWard_row_cut (H : Link4D L→Link4D L→ℝ)
    (hWard : ∀ p χ, ∑ q : Link4D L, H p q*gaugeGradient χ q=0)
    (hL : ∀ μ,4≤L μ) (μ ν : Fin 4) :
    (∑ z : Site4D L, averagedLinkKernel H μ ν z) =
      (L ν:ℝ)*((∑ x : Site4D L, ∑ z : Site4D L,
        if (z ν).val=L ν/2 then H (x,μ) (x+z,ν) else 0)/(Fintype.card (Site4D L):ℝ)) := by
  unfold averagedLinkKernel
  rw [← Finset.sum_div,Finset.sum_comm]
  simp_rw [ward_row_cut H hWard hL]
  rw [← Finset.mul_sum,mul_div_assoc]

theorem wilsonAveragedHessian_rowSum_cut (κ : ℝ) (hκ : |κ|<1/8) (Nf : ℕ)
    (θ : NoncompactGaugeConfig L) (hL : ∀ μ,4≤L μ) (μ ν : Fin 4) :
    (∑ z : Site4D L, averagedLinkKernel (wilsonLinkHessian κ Nf θ) μ ν z) =
      (L ν:ℝ)*((∑ x : Site4D L, ∑ z : Site4D L,
        if (z ν).val=L ν/2 then wilsonLinkHessian κ Nf θ (x,μ) (x+z,ν) else 0)/
      (Fintype.card (Site4D L):ℝ)) :=
  averagedWard_row_cut _ (wilsonLinkHessian_ward κ hκ Nf θ) hL μ ν

theorem staggeredAveragedHessian_rowSum_cut (hEven : ∀ μ,2∣L μ) (m : ℝ) (hm : 0<m)
    (Nf : ℕ) (θ : NoncompactGaugeConfig L) (hL : ∀ μ,4≤L μ) (μ ν : Fin 4) :
    (∑ z : Site4D L, averagedLinkKernel (staggeredLinkHessian m Nf θ) μ ν z) =
      (L ν:ℝ)*((∑ x : Site4D L, ∑ z : Site4D L,
        if (z ν).val=L ν/2 then staggeredLinkHessian m Nf θ (x,μ) (x+z,ν) else 0)/
      (Fintype.card (Site4D L):ℝ)) :=
  averagedWard_row_cut _ (staggeredLinkHessian_ward hEven m hm Nf θ) hL μ ν

end Sawtooth

section ExponentialCut

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

omit [∀ μ, NeZero (L μ)] in
private theorem distance_relative (x z : Site4D L) :
    periodicSiteL1Distance (x+z) x = periodicSiteL1Distance z 0 := by
  simpa only [add_comm x z,zero_add] using periodicSiteL1Distance_add_right z 0 x

/-- Every one of the four true inverse-block endpoint pairs has total
distance at least the half-cut circumference minus two. -/
theorem endpointDistance_sum_ge_cut (hL : ∀ μ,4≤L μ) (hEven : ∀ μ,2∣L μ)
    (x z : Site4D L) (μ ν : Fin 4) (e f : Bool) (hz : (z ν).val=L ν/2) :
    L ν ≤ periodicSiteL1Distance (derivativeLinkCol (x+z,ν) f) (derivativeLinkRow (x,μ) e) +
      periodicSiteL1Distance (derivativeLinkCol (x,μ) e) (derivativeLinkRow (x+z,ν) f)+2 := by
  have hd := periodicSiteL1Distance_ge_half_of_axis z 0 ν (by simpa using hz)
  have hbase := distance_relative x z
  have hrev : periodicSiteL1Distance x (x+z)=periodicSiteL1Distance z 0 := by
    rw [periodicSiteL1Distance_symm,hbase]
  have h₁ := (periodicSiteL1Distance_shift hL (x+z) x ν).2
  have h₂ := (periodicSiteL1Distance_shift hL x (x+z) μ).2
  have h₃ := (periodicSiteL1Distance_shift hL x (shiftSite (x+z) ν) μ).2
  rw [hbase] at h₁
  rw [hrev] at h₂
  rw [periodicSiteL1Distance_symm x (shiftSite (x+z) ν),
    periodicSiteL1Distance_symm (shiftSite x μ) (shiftSite (x+z) ν)] at h₃
  have he : L ν = 2*(L ν/2) := by have h := Nat.mod_add_div (L ν) 2; rw [Nat.mod_eq_zero_of_dvd (hEven ν)] at h; omega
  cases e <;> cases f
  · simp [derivativeLinkCol,derivativeLinkRow]
    omega
  · simp only [derivativeLinkCol,derivativeLinkRow,Bool.false_eq_true,ite_false,ite_true,hbase,
      periodicSiteL1Distance_symm (shiftSite x μ) (shiftSite (x+z) ν)]
    omega
  · simp only [derivativeLinkCol,derivativeLinkRow,Bool.false_eq_true,ite_false,ite_true,hrev]
    omega
  · simp only [derivativeLinkCol,derivativeLinkRow,ite_true,
      periodicSiteL1Distance_symm (x+z) (shiftSite x μ),
      periodicSiteL1Distance_symm x (shiftSite (x+z) ν)]
    omega

private def rowEquiv (μ : Fin 4) (e : Bool) : Site4D L≃Site4D L :=
  if e then noncompactShiftEquiv μ else Equiv.refl _

private def colEquiv (μ : Fin 4) (e : Bool) : Site4D L≃Site4D L :=
  if e then Equiv.refl _ else noncompactShiftEquiv μ

omit [∀ μ, NeZero (L μ)] in
private theorem rowEquiv_apply (μ : Fin 4) (e : Bool) (x : Site4D L) :
    rowEquiv μ e x=derivativeLinkRow (x,μ) e := by cases e <;> rfl

omit [∀ μ, NeZero (L μ)] in
private theorem colEquiv_apply (μ : Fin 4) (e : Bool) (x : Site4D L) :
    colEquiv μ e x=derivativeLinkCol (x,μ) e := by cases e <;> rfl

private theorem endpoint_columns_CS (F : Site4D L→Site4D L→ℝ) (I : ℝ) (hI : 0≤I)
    (hMom : ∀ v, ∑ u : Site4D L, (F u v)^2≤I) (μ ν : Fin 4) (e f : Bool) :
    (∑ x : Site4D L, ∑ z : Site4D L,
      F (derivativeLinkCol (x+z,ν) f) (derivativeLinkRow (x,μ) e) *
        F (derivativeLinkCol (x,μ) e) (derivativeLinkRow (x+z,ν) f)) ≤
      (Fintype.card (Site4D L):ℝ)*I := by
  let V : ℝ := Fintype.card (Site4D L)
  have hfirst :
      (∑ x : Site4D L, ∑ z : Site4D L, (F (colEquiv ν f (x+z)) (rowEquiv μ e x))^2)≤V*I := by
    calc
      _ = ∑ x : Site4D L, ∑ u : Site4D L, (F u (rowEquiv μ e x))^2 := by
        apply Finset.sum_congr rfl; intro x _
        exact Equiv.sum_comp ((Equiv.addLeft x).trans (colEquiv ν f)) (fun u : Site4D L => (F u (rowEquiv μ e x))^2)
      _ ≤ ∑ x : Site4D L, I := Finset.sum_le_sum fun x _ => hMom _
      _ = _ := by simp [V]
  have hsecond :
      (∑ x : Site4D L, ∑ z : Site4D L, (F (colEquiv μ e x) (rowEquiv ν f (x+z)))^2)≤V*I := by
    calc
      _ = ∑ x : Site4D L, ∑ v : Site4D L, (F (colEquiv μ e x) v)^2 := by
        apply Finset.sum_congr rfl; intro x _
        exact Equiv.sum_comp ((Equiv.addLeft x).trans (rowEquiv ν f)) (fun v : Site4D L => (F (colEquiv μ e x) v)^2)
      _ = ∑ v : Site4D L, ∑ x : Site4D L, (F (colEquiv μ e x) v)^2 := Finset.sum_comm
      _ = ∑ v : Site4D L, ∑ u : Site4D L, (F u v)^2 := by
        apply Finset.sum_congr rfl; intro v _
        exact Equiv.sum_comp (colEquiv μ e) (fun u : Site4D L => (F u v)^2)
      _ ≤ ∑ v : Site4D L, I := Finset.sum_le_sum fun v _ => hMom v
      _ = _ := by simp [V]
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Site4D L×Site4D L))
    (fun p => F (colEquiv ν f (p.1+p.2)) (rowEquiv μ e p.1))
    (fun p => F (colEquiv μ e p.1) (rowEquiv ν f (p.1+p.2)))
  simp only [Fintype.sum_prod_type] at h
  have hh := h.trans ((mul_le_mul (Real.sqrt_le_sqrt hfirst) (Real.sqrt_le_sqrt hsecond)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by
      rw [← pow_two,Real.sq_sqrt (by positivity)]))
  simpa only [rowEquiv_apply,colEquiv_apply,V] using hh

private theorem exp_distance_pair (b : ℝ) (hb : 1<b) (N d₁ d₂ : ℕ)
    (h : N≤d₁+d₂+2) :
    1≤ (b^2*b^(-(N:ℤ)))*(b^d₁*b^d₂) := by
  have hb0 : 0<b := lt_trans zero_lt_one hb
  have hp : b^N≤b^(d₁+d₂+2) := pow_le_pow_right₀ hb.le h
  rw [_root_.zpow_neg,_root_.zpow_natCast,← div_eq_mul_inv]
  have hden : 0<b^N := pow_pos hb0 _
  rw [div_mul_eq_mul_div,(le_div_iff₀ hden),one_mul]
  simpa only [pow_add,mul_comm,mul_left_comm,mul_assoc] using hp

private def expColumn (b : ℝ) (G : Site4D L→Site4D L→ℝ) (u v : Site4D L) : ℝ :=
  (b^periodicSiteL1Distance u v)*G u v

private theorem averagedWard_exp_bound (H : Link4D L→Link4D L→ℝ)
    (G : Site4D L→Site4D L→ℝ) (hG : ∀ u v,0≤G u v)
    (b I C : ℝ) (hb : 1<b) (hI : 0≤I) (hC : 0≤C)
    (hMom : ∀ v, ∑ u : Site4D L, (expColumn b G u v)^2≤I)
    (hH : ∀ p q : Link4D L, p≠q → |H p q|≤C*∑ e : Bool, ∑ f : Bool,
      G (derivativeLinkCol q f) (derivativeLinkRow p e) *
      G (derivativeLinkCol p e) (derivativeLinkRow q f))
    (hWard : ∀ p χ, ∑ q : Link4D L, H p q*gaugeGradient χ q=0)
    (hL : ∀ μ,4≤L μ) (hEven : ∀ μ,2∣L μ) (μ ν : Fin 4) :
    |∑ z : Site4D L, averagedLinkKernel H μ ν z|≤
      (4*C*b^2*I)*(L ν:ℝ)*b^(-(L ν:ℤ)) := by
  let V : ℝ := Fintype.card (Site4D L)
  have hV : 0<V := by unfold V; exact_mod_cast Fintype.card_pos
  have hb0 : 0<b := lt_trans zero_lt_one hb
  let B := b^2*b^(-(L ν:ℤ))
  have hB : 0≤B := by positivity
  let F := expColumn b G
  have hF (u v : Site4D L) : 0≤F u v := mul_nonneg (by positivity) (hG _ _)
  have hpoint (x z : Site4D L) :
      |if (z ν).val=L ν/2 then H (x,μ) (x+z,ν) else 0|≤
        (C*B)*∑ e : Bool, ∑ f : Bool, F (derivativeLinkCol (x+z,ν) f) (derivativeLinkRow (x,μ) e) *
          F (derivativeLinkCol (x,μ) e) (derivativeLinkRow (x+z,ν) f) := by
    by_cases hz : (z ν).val=L ν/2
    · rw [ite_eq_left hz]
      have hne : z≠0 := by
        intro he
        subst z
        simp only [Pi.zero_apply,ZMod.val_zero] at hz
        have hh := hL ν
        omega
      have hpq : (x,μ)≠(x+z,ν) := by
        intro h
        have he := congrArg Prod.fst h
        exact hne (add_left_cancel (show x+z=x+0 by simpa using he.symm))
      refine (hH _ _ hpq).trans ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC
      simp only [Finset.mul_sum]
      apply Finset.sum_le_sum; intro e _
      apply Finset.sum_le_sum; intro f _
      have hh := endpointDistance_sum_ge_cut hL hEven x z μ ν e f hz
      have hp := exp_distance_pair b hb _ _ _ hh
      change _ ≤ B*((b^periodicSiteL1Distance (derivativeLinkCol (x+z,ν) f) (derivativeLinkRow (x,μ) e) *
        G (derivativeLinkCol (x+z,ν) f) (derivativeLinkRow (x,μ) e)) *
        (b^periodicSiteL1Distance (derivativeLinkCol (x,μ) e) (derivativeLinkRow (x+z,ν) f) *
        G (derivativeLinkCol (x,μ) e) (derivativeLinkRow (x+z,ν) f)))
      calc
        _ = 1*(G (derivativeLinkCol (x+z,ν) f) (derivativeLinkRow (x,μ) e) *
          G (derivativeLinkCol (x,μ) e) (derivativeLinkRow (x+z,ν) f)) := by rw [one_mul]
        _ ≤ _ := by
          convert mul_le_mul_of_nonneg_right hp (mul_nonneg (hG _ _) (hG _ _)) using 1
          unfold B
          ring
    · rw [ite_eq_right hz,abs_zero]
      exact mul_nonneg (mul_nonneg hC hB) (Finset.sum_nonneg fun e _ =>
        Finset.sum_nonneg fun f _ => mul_nonneg (hF _ _) (hF _ _))
  have hsum :
      (∑ x : Site4D L, ∑ z : Site4D L,
        |if (z ν).val=L ν/2 then H (x,μ) (x+z,ν) else 0|)≤C*B*4*(V*I) := by
    calc
      _ ≤ ∑ x : Site4D L, ∑ z : Site4D L, (C*B)*∑ e : Bool, ∑ f : Bool,
          F (derivativeLinkCol (x+z,ν) f) (derivativeLinkRow (x,μ) e) *
          F (derivativeLinkCol (x,μ) e) (derivativeLinkRow (x+z,ν) f) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => hpoint x z
      _ = (C*B)*∑ e : Bool, ∑ f : Bool, ∑ x : Site4D L, ∑ z : Site4D L,
          F (derivativeLinkCol (x+z,ν) f) (derivativeLinkRow (x,μ) e) *
          F (derivativeLinkCol (x,μ) e) (derivativeLinkRow (x+z,ν) f) := by
        simp only [Finset.mul_sum]
        let T (x z : Site4D L) (e f : Bool) : ℝ := (C*B)*
          (F (derivativeLinkCol (x+z,ν) f) (derivativeLinkRow (x,μ) e) *
           F (derivativeLinkCol (x,μ) e) (derivativeLinkRow (x+z,ν) f))
        change (∑ x, ∑ z, ∑ e, ∑ f, T x z e f) = ∑ e, ∑ f, ∑ x, ∑ z, T x z e f
        calc
          _ = ∑ x, ∑ e, ∑ z, ∑ f, T x z e f := by
            apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
          _ = ∑ e, ∑ x, ∑ z, ∑ f, T x z e f := Finset.sum_comm
          _ = ∑ e, ∑ x, ∑ f, ∑ z, T x z e f := by
            apply Finset.sum_congr rfl; intro e _
            apply Finset.sum_congr rfl; intro x _
            exact Finset.sum_comm
          _ = _ := by apply Finset.sum_congr rfl; intro e _; exact Finset.sum_comm
      _ ≤ (C*B)*∑ e : Bool, ∑ f : Bool, V*I :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ =>
          endpoint_columns_CS F I hI hMom μ ν e f) (mul_nonneg hC hB)
      _ = _ := by norm_num [Fintype.sum_bool]; ring
  rw [averagedWard_row_cut H hWard hL,abs_mul,abs_of_nonneg (by positivity),abs_div,abs_of_pos hV]
  have habs : |∑ x : Site4D L, ∑ z : Site4D L, if (z ν).val=L ν/2 then H (x,μ) (x+z,ν) else 0| ≤
      ∑ x : Site4D L, ∑ z : Site4D L, |if (z ν).val=L ν/2 then H (x,μ) (x+z,ν) else 0| := by
    have hn := norm_sum_le (Finset.univ : Finset (Site4D L)) (fun x => ∑ z : Site4D L,
      if (z ν).val=L ν/2 then H (x,μ) (x+z,ν) else 0)
    have hna : |∑ x : Site4D L, ∑ z : Site4D L, if (z ν).val=L ν/2 then H (x,μ) (x+z,ν) else 0| ≤
        ∑ x : Site4D L, |∑ z : Site4D L, if (z ν).val=L ν/2 then H (x,μ) (x+z,ν) else 0| := by
      simpa only [Real.norm_eq_abs] using hn
    refine hna.trans ?_
    apply Finset.sum_le_sum; intro x _
    have h := norm_sum_le (Finset.univ : Finset (Site4D L)) (fun z =>
      if (z ν).val=L ν/2 then H (x,μ) (x+z,ν) else 0)
    simpa only [Real.norm_eq_abs] using h
  have hd : |∑ x : Site4D L, ∑ z : Site4D L, if (z ν).val=L ν/2 then H (x,μ) (x+z,ν) else 0|/V≤
      4*C*B*I := (div_le_iff₀ hV).2 ((habs.trans hsum).trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by unfold B; ring)

/-- Explicit volume-independent Wilson half-cut prefactor. -/
def wilsonWardTailConst (κmax : ℝ) (Nf : ℕ) : ℝ :=
  4*((2*(Nf:ℝ))*(2*κmax)^2)*(2/(1+8*κmax))^2*
    (4*((1+8*κmax)/(1-8*κmax))^2)

/-- Explicit volume-independent staggered half-cut prefactor. -/
def staggeredWardTailConst (mmin : ℝ) (Nf : ℕ) : ℝ :=
  4*((Nf:ℝ)/4)*(1+mmin/8)^2*(4/mmin^2)

/-- The actual finite-volume Wilson Hessian constant mode is exponentially
small from the exact Ward cut and column exponential bound. -/
theorem wilsonAveragedHessian_rowSum_bound (hL : ∀ μ,4≤L μ) (hEven : ∀ μ,2∣L μ)
    (κ κmax : ℝ) (hκ : |κ|≤κmax) (hκmax : κmax<1/8)
    (Nf : ℕ) (θ : NoncompactGaugeConfig L) (μ ν : Fin 4) :
    |∑ z : Site4D L, averagedLinkKernel (wilsonLinkHessian κ Nf θ) μ ν z| ≤
      wilsonWardTailConst κmax Nf*(L ν:ℝ)*(2/(1+8*κmax))^(-(L ν:ℤ)) := by
  let S := (wilsonDiracMatrix L κ 1 θ)⁻¹
  let G := wilsonSiteBlockFrobenius S
  let b : ℝ := 2/(1+8*κmax)
  let I : ℝ := 4*((1+8*κmax)/(1-8*κmax))^2
  let C : ℝ := (2*(Nf:ℝ))*(2*κmax)^2
  have hκ0 : 0≤κmax := (abs_nonneg _).trans hκ
  have hb : 1<b := by unfold b; rw [lt_div_iff₀ (by positivity)]; linarith
  have hG (u v : Site4D L) : 0≤G u v := Real.sqrt_nonneg _
  have hMom (v : Site4D L) : (∑ u : Site4D L, (expColumn b G u v)^2)≤I := by
    simp only [expColumn,mul_pow,G,wilsonSiteBlockFrobenius_sq]
    exact wilsonColumnExponential_le hL κ κmax hκ hκmax θ v
  have hH (p q : Link4D L) (hpq : p≠q) : |wilsonLinkHessian κ Nf θ p q|≤
      C*∑ e : Bool, ∑ f : Bool, G (derivativeLinkCol q f) (derivativeLinkRow p e) *
        G (derivativeLinkCol p e) (derivativeLinkRow q f) := by
    refine (wilsonLinkHessian_distinct_bound κ (hκ.trans_lt hκmax) Nf θ p q hpq).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun f _ =>
      mul_nonneg (hG _ _) (hG _ _))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sq_le_sq₀ (by positivity) (by positivity)).2 (by linarith)
  exact averagedWard_exp_bound _ G hG b I C hb (by positivity) (by positivity) hMom hH
    (wilsonLinkHessian_ward κ (hκ.trans_lt hκmax) Nf θ) hL hEven μ ν

theorem staggeredAveragedHessian_rowSum_bound (hL : ∀ μ,4≤L μ) (hEven : ∀ μ,2∣L μ)
    (m mmin : ℝ) (hmmin : 0<mmin) (hm : mmin≤m)
    (Nf : ℕ) (θ : NoncompactGaugeConfig L) (μ ν : Fin 4) :
    |∑ z : Site4D L, averagedLinkKernel (staggeredLinkHessian m Nf θ) μ ν z| ≤
      staggeredWardTailConst mmin Nf*(L ν:ℝ)*(1+mmin/8)^(-(L ν:ℤ)) := by
  let S := (staggeredDiracMatrix L m 1 θ)⁻¹
  let G := fun u v => ‖S u v‖
  let b : ℝ := 1+mmin/8
  let I : ℝ := 4/mmin^2
  let C : ℝ := (Nf:ℝ)/4
  have hb : 1<b := by unfold b; linarith
  have hG (u v : Site4D L) : 0≤G u v := norm_nonneg _
  have hMom (v : Site4D L) : (∑ u : Site4D L, (expColumn b G u v)^2)≤I := by
    simp only [expColumn,mul_pow,G]
    exact staggeredColumnExponential_le hL hEven m mmin hmmin hm θ v
  exact averagedWard_exp_bound _ G hG b I C hb (by positivity) (by positivity) hMom
    (fun p q hpq => staggeredLinkHessian_distinct_bound hEven m (hmmin.trans_le hm) Nf θ p q hpq)
    (staggeredLinkHessian_ward hEven m (hmmin.trans_le hm) Nf θ) hL hEven μ ν

end ExponentialCut

section Limit

/-- All lengths tending to infinity suffice: no aspect-ratio constraint. -/
theorem massiveWardTail_tendsto (b : ℝ) (hb : 1<b) (L : ℕ→Fin 4→ℕ)
    (hL : ∀ ν, Tendsto (fun n => L n ν) atTop atTop) :
    Tendsto (fun n => ∑ ν : Fin 4, (L n ν:ℝ)*b^(-(L n ν:ℤ))) atTop (𝓝 0) := by
  have hb0 : 0<b := lt_trans zero_lt_one hb
  have ht (ν : Fin 4) : Tendsto (fun n => (L n ν:ℝ)*b^(-(L n ν:ℤ))) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (Real.log b) (Real.log_pos hb)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (hL ν))
    convert hh using 1
    funext n
    simp only [Function.comp_apply,Real.rpow_one,← Real.rpow_intCast b (-(L n ν:ℤ)),
      Real.rpow_def_of_pos hb0,Int.cast_neg,Int.cast_natCast]
    congr 2
    ring
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.univ : Finset (Fin 4)) (fun ν _ => ht ν)


/-- Four times the largest absolute constant-mode entry, precisely the
finite maximum used for the uniform Ward error. -/
def wardRowsEpsilon (R : Fin 4→Fin 4→ℝ) : ℝ :=
  4*((Finset.univ : Finset (Fin 4×Fin 4)).sup' (by simp) (fun p => |R p.1 p.2|))

theorem wardRowsEpsilon_nonneg (R : Fin 4→Fin 4→ℝ) : 0≤wardRowsEpsilon R := by
  unfold wardRowsEpsilon
  apply mul_nonneg (by norm_num)
  exact (abs_nonneg (R 0 0)).trans
    (Finset.le_sup' (fun p : Fin 4×Fin 4 => |R p.1 p.2|) (Finset.mem_univ (0,0)))

theorem wardRowsEpsilon_le (R : Fin 4→Fin 4→ℝ) (B : Fin 4→ℝ)
    (hB : ∀ ν, 0≤B ν) (hR : ∀ μ ν, |R μ ν|≤B ν) :
    wardRowsEpsilon R≤4*∑ ν : Fin 4, B ν := by
  unfold wardRowsEpsilon
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sup'_le
  intro p _
  exact (hR p.1 p.2).trans (Finset.single_le_sum (fun ν _ => hB ν) (Finset.mem_univ p.2))

theorem massiveWardEpsilon_tendsto (b C : ℝ) (hb : 1<b) (hC : 0≤C) (L : ℕ→Fin 4→ℕ)
    (hL : ∀ ν, Tendsto (fun n => L n ν) atTop atTop) (R : ℕ→Fin 4→Fin 4→ℝ)
    (hR : ∀ n μ ν, |R n μ ν|≤C*(L n ν:ℝ)*b^(-(L n ν:ℤ))) :
    Tendsto (fun n => wardRowsEpsilon (R n)) atTop (𝓝 0) := by
  have hb0 : 0<b := lt_trans zero_lt_one hb
  have htail := (massiveWardTail_tendsto b hb L hL).const_mul (4*C)
  simp only [mul_zero] at htail
  refine squeeze_zero (fun n => wardRowsEpsilon_nonneg (R n)) (fun n => ?_) htail
  refine (wardRowsEpsilon_le (R n) (fun ν => C*(L n ν:ℝ)*b^(-(L n ν:ℤ)))
    (fun ν => by positivity) (hR n)).trans_eq ?_
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ν _
  ring

/-- Uniform vanishing of the actual Wilson constant-mode error, including
arbitrary choices of gauge configuration and hopping within the massive
compact parameter interval. -/
theorem wilsonWardEpsilon_tendsto (L : ℕ→Fin 4→ℕ) [∀ n μ,NeZero (L n μ)]
    (hSides : ∀ n μ,4≤L n μ) (hEven : ∀ n μ,2∣L n μ)
    (hL : ∀ ν, Tendsto (fun n => L n ν) atTop atTop)
    (κ : ℕ→ℝ) (κmax : ℝ) (hκ : ∀ n,|κ n|≤κmax) (hκmax : κmax<1/8)
    (Nf : ℕ) (θ : ∀ n, NoncompactGaugeConfig (L n)) :
    Tendsto (fun n => wardRowsEpsilon (fun μ ν => ∑ z : Site4D (L n),
      averagedLinkKernel (wilsonLinkHessian (κ n) Nf (θ n)) μ ν z)) atTop (𝓝 0) := by
  have hκ0 : 0≤κmax := (abs_nonneg _).trans (hκ 0)
  have hb : 1<(2/(1+8*κmax):ℝ) := by rw [lt_div_iff₀ (by positivity)]; linarith
  exact massiveWardEpsilon_tendsto _ _ hb (by unfold wilsonWardTailConst; positivity) L hL _
    (fun n μ ν => wilsonAveragedHessian_rowSum_bound (hSides n) (hEven n) (κ n) κmax (hκ n)
      hκmax Nf (θ n) μ ν)

theorem staggeredWardEpsilon_tendsto (L : ℕ→Fin 4→ℕ) [∀ n μ,NeZero (L n μ)]
    (hSides : ∀ n μ,4≤L n μ) (hEven : ∀ n μ,2∣L n μ)
    (hL : ∀ ν, Tendsto (fun n => L n ν) atTop atTop)
    (m : ℕ→ℝ) (mmin : ℝ) (hmmin : 0<mmin) (hm : ∀ n,mmin≤m n)
    (Nf : ℕ) (θ : ∀ n, NoncompactGaugeConfig (L n)) :
    Tendsto (fun n => wardRowsEpsilon (fun μ ν => ∑ z : Site4D (L n),
      averagedLinkKernel (staggeredLinkHessian (m n) Nf (θ n)) μ ν z)) atTop (𝓝 0) := by
  have hb : 1<(1+mmin/8:ℝ) := by linarith
  exact massiveWardEpsilon_tendsto _ _ hb (by unfold staggeredWardTailConst; positivity) L hL _
    (fun n μ ν => staggeredAveragedHessian_rowSum_bound (hSides n) (hEven n) (m n) mmin hmmin (hm n)
      Nf (θ n) μ ν)


end Limit

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
