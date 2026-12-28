/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingGeodesicTube5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

lemma retractSection_initial_deriv (S : CompactT2HorizonShell3) {q : Vec4}
    (hq : q∈S.crossSectionSet3) (v : Vec4) :
    fderiv ℝ (retractSection S) q v=tangentProj4CLM S q v := by
  have hr := ((S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt
  have hn := ((S.contDiffOn_gradR4.contDiffAt (S.isOpen_shell.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt
  have hh := (hasFDerivAt_id q).sub (hr.smul hn)
  change HasFDerivAt (retractSection S) _ q at hh
  rw [hh.fderiv,tangentProj4CLM_apply,CompactT2HorizonShell3.tangentProj4]
  simp [hq.2,radialGradient_dot]

namespace ReslicingGeodesicTube

variable {C : AffineClockChart S g Ω₁ Ω₂} (T : ReslicingGeodesicTube C)

def tubeDomain : Set Vec4 := S.U_shell ∩ S.r_fn ⁻¹' Ioo (-T.δ) T.δ

lemma tubeDomain_open : IsOpen T.tubeDomain :=
  S.smooth_r.continuousOn.isOpen_inter_preimage S.isOpen_shell isOpen_Ioo

lemma section_subset_tubeDomain : S.crossSectionSet3⊆T.tubeDomain := by
  intro q hq
  exact ⟨hq.1,by change S.r_fn q∈Ioo (-T.δ) T.δ
                 rw [hq.2]
                 exact ⟨by linarith [T.δ_pos],T.δ_pos⟩⟩

def tube0 (q : Vec4) : Vec5 := T.base (S.r_fn q,retractSection S q)

lemma tube0_smooth (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) T.tube0 T.tubeDomain :=
  (T.base_smooth D).comp ((S.smooth_r.prodMk (retractSection_smooth S)).mono (fun _ h => h.1))
    (fun _ h => ⟨h.2,T.section_subset_frontDomain (retractSection_mem S h.1)⟩)

lemma tube0_mem {q : Vec4} (hq : q∈T.tubeDomain) : T.tube0 q∈S.collarDomain5 :=
  T.base_mem (T.section_subset_frontDomain (retractSection_mem S hq.1)) hq.2

lemma tube0_initial {q : Vec4} (hq : q∈S.crossSectionSet3) : T.tube0 q=C.frontPoint q := by
  unfold tube0
  rw [hq.2,retractSection_eq_self S hq,T.base_zero (T.section_subset_frontDomain hq)]

lemma tube0_deriv (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) (v : Vec4) :
    fderiv ℝ T.tube0 q v=fderiv ℝ C.frontPoint q (tangentProj4CLM S q v)+
      (fderiv ℝ S.r_fn q v) • nullTransverse5 S g C.w Ω₁ Ω₂ (C.frontPoint q) := by
  have hq' := T.section_subset_frontDomain hq
  have h0 : (0:ℝ)∈Ioo (-T.δ) T.δ := ⟨by linarith [T.δ_pos],T.δ_pos⟩
  have hmem : ((0:ℝ),q)∈Ioo (-T.δ) T.δ×ˢ T.frontDomain := ⟨h0,hq'⟩
  have hB := (((T.base_smooth D).contDiffAt
    ((isOpen_Ioo.prod (T.frontDomain_open D)).mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
  have hr := ((S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt
  have hR := (((retractSection_smooth S).contDiffAt (S.isOpen_shell.mem_nhds hq.1)).differentiableAt
    (by simp)).hasFDerivAt
  have hX := hr.prodMk hR
  have hB' : DifferentiableAt ℝ T.base (S.r_fn q,retractSection S q) := by
    rw [hq.2,retractSection_eq_self S hq]
    exact hB.differentiableAt
  have h := hB'.hasFDerivAt.comp q hX
  change HasFDerivAt T.tube0 _ q at h
  rw [h.fderiv,ContinuousLinearMap.comp_apply,hq.2,retractSection_eq_self S hq]
  change fderiv ℝ T.base (0,q) (fderiv ℝ S.r_fn q v,fderiv ℝ (retractSection S) q v)=_
  rw [T.base_initialJet D hq',retractSection_initial_deriv S hq]

end ReslicingGeodesicTube

namespace AffineClockChart

variable (C : AffineClockChart S g Ω₁ Ω₂)

lemma frontPoint_deriv_proj {q : Vec4} (hq : q∈smallerNativeShell S) (v : Vec4) :
    proj4 (fderiv ℝ C.frontPoint q v)=v := by
  have hd := ((C.frontPoint_smooth.contDiffAt ((smallerNativeShell_open S).mem_nhds hq)).differentiableAt
    (by simp)).hasFDerivAt
  have hp := spatialProj45CLM.hasFDerivAt.comp q hd
  have he : (fun p => spatialProj45CLM (C.frontPoint p))=(fun p => p) := by
    funext p; rw [spatialProj45CLM_apply,C.frontPoint_proj]
  change HasFDerivAt (fun p => spatialProj45CLM (C.frontPoint p)) _ q at hp
  rw [he] at hp
  have h := DFunLike.congr_fun (hp.unique (hasFDerivAt_id q)) v
  simpa [ContinuousLinearMap.comp_apply,spatialProj45CLM_apply] using h

lemma frontPoint_deriv_clock {q : Vec4} (hq : q∈smallerNativeShell S) (v : Vec4) :
    clockCovector5 C.w Ω₁ Ω₂ (C.frontPoint q) (fderiv ℝ C.frontPoint q v)=0 := by
  have hx : C.frontPoint q∈clockDomain5 S := by
    change proj4 (C.frontPoint q)∈smallerNativeShell S
    rw [C.frontPoint_proj]
    exact hq
  have hd := ((C.frontPoint_smooth.contDiffAt ((smallerNativeShell_open S).mem_nhds hq)).differentiableAt
    (by simp)).hasFDerivAt
  have hc := (((clock5_smooth C.w_smooth Ω₁ Ω₂).contDiffAt ((clockDomain5_open S).mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt
  have h := hc.comp q hd
  have he : (fun p => clock5 C.w Ω₁ Ω₂ (C.frontPoint p))=ᶠ[𝓝 q] fun _ => (0:ℝ) := by
    filter_upwards [(smallerNativeShell_open S).mem_nhds hq] with p hp
    exact C.frontPoint_clock_zero hp
  have hz := (hasFDerivAt_const (𝕜:=ℝ) (x:=q) (c:=(0:ℝ))).congr_of_eventuallyEq he
  exact DFunLike.congr_fun (h.unique hz) v

lemma frontPoint_deriv_radial {q : Vec4} (hq : q∈S.crossSectionSet3) (v : Vec4) :
    radialCovector5 S (C.frontPoint q) (fderiv ℝ C.frontPoint q v)=fderiv ℝ S.r_fn q v := by
  rw [radialCovector5_eval (C.frontPoint_horizon hq).1,C.frontPoint_proj,
    C.frontPoint_deriv_proj (section_subset_smallerNativeShell S hq),radialGradient_dot]

end AffineClockChart
end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
