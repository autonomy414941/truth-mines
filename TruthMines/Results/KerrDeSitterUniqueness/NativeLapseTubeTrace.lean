/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeFactorization
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeConnection
import Mathlib.Tactic

/-! # The true orbit Laplacian in the rigid normal coordinates

The trace is taken with the inverse native horizontal metric Q.
Its expression on the two actual orthogonal coordinate velocities
is the diagonal inverse-metric trace.  The covariant corrections
are computed from the native Christoffel symbols and metric
compatibility. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

private theorem tubeGammaPair_compat (S:Space)(p X V W:OrbitPlane):
    flatPair S.μ (tubeGammaPair S p X V) W+flatPair S.μ V (tubeGammaPair S p X W)=
      2*directional X S.a p*flatPair S.μ V W := by
  rw [directional_components]
  simp [tubeGammaPair,flatPair,tubeSlot,Fin.sum_univ_two,horizGamma_eq,RawCircular.conformalSymbols]
  field_simp [S.μ_pos.ne']
  ring

theorem tube_metric_compat (S:Space){φ:OrbitPlane→OrbitPlane}{z:OrbitPlane}
    (reg:ContDiffAt ℝ 2 φ z)(i j k:OrbitSlot):
    orbitD i (fun w=>lapseTubeMetric S φ w j k) z =
      Real.exp (2*S.a (φ z))*
      (flatPair S.μ (tubeCovVelocity S φ z i j) (planeD k φ z)+
        flatPair S.μ (planeD j φ z) (tubeCovVelocity S φ z i k)) := by
  have d:=direction_flow_pair S.μ i (v:=planeD j φ) (w:=planeD k φ)
    (reg.differentiableAt (by norm_num)) (S.a_smooth.differentiable (by simp) (φ z))
    ((planeD_regular reg j).differentiableAt (by norm_num))
    ((planeD_regular reg k).differentiableAt (by norm_num))
  change orbitD i (fun w=>lapseTubeMetric S φ w j k) z=_ at d
  rw [d]
  have C:=tubeGammaPair_compat S (φ z) (planeD i φ z) (planeD j φ z) (planeD k φ z)
  unfold tubeCovVelocity
  unfold flatPair at C ⊢
  simp only [Prod.fst_add,Prod.snd_add]
  linear_combination -Real.exp (2*S.a (φ z))*C

theorem tubeCovVelocity_comm (S:Space){φ:OrbitPlane→OrbitPlane}{z:OrbitPlane}
    (reg:ContDiffAt ℝ 2 φ z):
    tubeCovVelocity S φ z 1 0=tubeMixedVelocity S φ z := by
  unfold tubeCovVelocity tubeMixedVelocity
  rw [planeD_mixed reg]
  congr 1
  ext <;> simp [tubeGammaPair,tubeSlot,Fin.sum_univ_two,horizGamma_eq,RawCircular.conformalSymbols] <;> ring

private theorem tube_directional_from_pair (S:Space)(p A B C:OrbitPlane)(f:OrbitPlane→ℝ)
    (hA:0<flatPair S.μ A A)(hB:0<flatPair S.μ B B)(ho:flatPair S.μ A B=0)
    (hb:directional B f p=0):
    directional C f p = flatPair S.μ C A/flatPair S.μ A A*directional A f p := by
  let c:=flatPair S.μ C A/flatPair S.μ A A
  let d:=flatPair S.μ C B/flatPair S.μ B B
  have HA:flatPair S.μ (C-c•A) A=0:=by
    have H:flatPair S.μ (C-c•A) A=flatPair S.μ C A-c*flatPair S.μ A A:=by
      unfold flatPair
      simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [H]
    dsimp only [c]
    rw [div_mul_cancel₀ _ hA.ne',sub_self]
  have HB:flatPair S.μ (C-c•A) B=d*flatPair S.μ B B:=by
    dsimp [d]
    rw [div_mul_cancel₀ _ hB.ne']
    unfold flatPair at ho ⊢
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination -c*ho
  have X:=tube_flat_pair_unique S.μ_pos.ne' hA hB ho HA HB
  have E:C=c•A+d•B:=by
    rw [←X]
    abel
  change directional C f p=c*directional A f p
  rw [E]
  unfold directional at *
  rw [map_add,map_smul,map_smul,hb,smul_zero,add_zero]
  rfl

private theorem tube_trace_coefficients (S:Space)(p A B:OrbitPlane)
    (hA:0<flatPair S.μ A A)(hB:0<flatPair S.μ B B)(ho:flatPair S.μ A B=0)
    (i j:OrbitSlot):
    (Q S p)⁻¹ i j =
      tubeSlot A i*tubeSlot A j/(Real.exp (2*S.a p)*flatPair S.μ A A)+
        tubeSlot B i*tubeSlot B j/(Real.exp (2*S.a p)*flatPair S.μ B B) := by
  rw [Q_inv]
  have a0:Real.exp (2*S.a p)≠0:=Real.exp_ne_zero _
  have A0:flatPair S.μ A A≠0:=hA.ne'
  have B0:flatPair S.μ B B≠0:=hB.ne'
  unfold flatPair at ho
  fin_cases i <;> fin_cases j <;> simp [tubeSlot,CircularNative.sym2] <;>
    field_simp [S.μ_pos.ne',a0,A0,B0] <;> unfold flatPair
  · linear_combination (A.2*B.2-S.μ^2*A.1*B.1)*ho
  · linear_combination -(A.1*B.2+A.2*B.1)*ho
  · linear_combination -(A.1*B.2+A.2*B.1)*ho
  · linear_combination (S.μ^2*A.1*B.1-A.2*B.2)*ho

theorem tube_hessian_trace (S:Space)(f:OrbitPlane→ℝ){φ:OrbitPlane→OrbitPlane}{z:OrbitPlane}
    (hA:0<lapseTubeMetric S φ z 0 0)(hB:0<lapseTubeMetric S φ z 1 1)
    (ho:lapseTubeMetric S φ z 0 1=0):
    spatialHorizontalTrace S f (φ z)=
      tubeHessPair S f (φ z) (planeD 0 φ z) (planeD 0 φ z)/lapseTubeMetric S φ z 0 0+
        tubeHessPair S f (φ z) (planeD 1 φ z) (planeD 1 φ z)/lapseTubeMetric S φ z 1 1 := by
  let A:=planeD 0 φ z
  let B:=planeD 1 φ z
  let a:=Real.exp (2*S.a (φ z))
  have a0:0<a:=Real.exp_pos _
  change 0<a*flatPair S.μ A A at hA
  change 0<a*flatPair S.μ B B at hB
  change a*flatPair S.μ A B=0 at ho
  have ha:0<flatPair S.μ A A:=(mul_pos_iff.mp hA).resolve_right (fun x=>a0.not_gt x.1) |>.2
  have hb:0<flatPair S.μ B B:=(mul_pos_iff.mp hB).resolve_right (fun x=>a0.not_gt x.1) |>.2
  have o:flatPair S.μ A B=0:=(mul_eq_zero.mp ho).resolve_left a0.ne'
  simp only [spatialHorizontalTrace,tube_trace_coefficients S (φ z) A B ha hb o,tubeHessPair,Fin.sum_univ_two]
  change _=_/(a*flatPair S.μ A A)+_/(a*flatPair S.μ B B)
  ring

variable {S:Space}(W:GlobalTwist S)
variable {β:ℝ→OrbitPlane}{φ:OrbitPlane→OrbitPlane}{δ:ℝ}
variable (F:LapseNormalFamily S β φ δ)
variable (hc:∀ s∈Ioo 0 1,lapseFlowMean S W φ (s,0)=0)
variable (hm:∀ t∈Ioo (-δ) δ,(∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,0))≤
  ∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,t))
include F W hc hm

/-- Trace identity for a genuine physical scalar constant on the
normal trajectories, on an interior neighborhood. -/
theorem LapseNormalFamily.tube_trace_leaf_scalar
    {f:OrbitPlane→ℝ}{z:OrbitPlane}(hz:z∈Ioo 0 1×ˢIoo (-δ) δ)
    (hf:ContDiffAt ℝ 2 f (φ z))
    (hconst:(orbitD 1 (fun w=>f (φ w)))=ᶠ[𝓝 z] fun _=>0):
    spatialHorizontalTrace S f (φ z)=
      (orbitD 0 (orbitD 0 (fun w=>f (φ w))) z-
        (orbitD 0 (fun w=>lapseTubeMetric S φ w 0 0) z/(2*lapseTubeMetric S φ z 0 0)-
          orbitD 0 (tubeLapse S φ) z/tubeLapse S φ z)*orbitD 0 (fun w=>f (φ w)) z)/
        lapseTubeMetric S φ z 0 0 := by
  let A:=planeD 0 φ z
  let B:=planeD 1 φ z
  let p:=φ z
  let a:=Real.exp (2*S.a p)
  let g:=lapseTubeMetric S φ z 0 0
  let U:=tubeLapse S φ z
  let Us:=orbitD 0 (tubeLapse S φ) z
  let Gs:=orbitD 0 (fun w=>lapseTubeMetric S φ w 0 0) z
  let fs:=orbitD 0 (fun w=>f (φ w)) z
  let C0:=tubeCovVelocity S φ z 0 0
  let C1:=tubeCovVelocity S φ z 1 1
  have reg:ContDiffAt ℝ 2 φ z:=(F.regular z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩).of_le (by norm_num)
  have a0:0<a:=Real.exp_pos _
  have u0:0<U:=F.tube_lapse_pos hz
  have g0:0<g:=(F.tube_metric_ss W hz).1
  have M:=F.tube_metric_orth hz
  have gA:a*flatPair S.μ A A=g:=rfl
  have gB:a*flatPair S.μ B B=U^2:=M.2.2
  have gO:a*flatPair S.μ A B=0:=M.1
  have hA:0<flatPair S.μ A A:=(mul_pos_iff.mp (gA.trans_gt g0)).resolve_right (fun x=>a0.not_gt x.1) |>.2
  have hB:0<flatPair S.μ B B:=(mul_pos_iff.mp (gB.trans_gt (sq_pos_of_pos u0))).resolve_right (fun x=>a0.not_gt x.1) |>.2
  have ho:flatPair S.μ A B=0:=(mul_eq_zero.mp gO).resolve_left a0.ne'
  have hBd:directional B f p=0:=(tube_scalar_chain (hf.differentiableAt (by norm_num))
    (reg.differentiableAt (by norm_num)) 1).symm.trans hconst.self_of_nhds
  have hAd:directional A f p=fs:=(tube_scalar_chain (hf.differentiableAt (by norm_num))
    (reg.differentiableAt (by norm_num)) 0).symm
  have Eq(C:OrbitPlane):directional C f p=flatPair S.μ C A/flatPair S.μ A A*fs:=by
    rw [tube_directional_from_pair S p A B C f hA hB ho hBd,hAd]
  have c0:=tube_metric_compat S reg 0 0 0
  have c1:=tube_metric_compat S reg 1 1 0
  have c1z:orbitD 1 (fun w=>lapseTubeMetric S φ w 1 0) z=0:=by
    have e:(fun w=>lapseTubeMetric S φ w 1 0)=ᶠ[𝓝 z] fun _=>0:=
      (show ∀ᶠ w in 𝓝 z,w∈Ioo 0 1×ˢIoo (-δ) δ from
        (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz).mono fun w hw=>(F.tube_metric_orth hw).2.1
    unfold orbitD;rw [e.fderiv_eq];simp
  change Gs=a*(flatPair S.μ C0 A+flatPair S.μ A C0) at c0
  rw [c1z,tubeCovVelocity_comm S reg,F.tube_mixed_velocity W hc hm hz] at c1
  change 0=a*(flatPair S.μ C1 A+flatPair S.μ B ((Us/U)•B)) at c1
  have aC0:a*flatPair S.μ C0 A=Gs/2:=by unfold flatPair at c0 ⊢;linarith only [c0]
  have aC1:a*flatPair S.μ C1 A= -(Us/U)*U^2:=by
    unfold flatPair at c1 gB ⊢
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at c1
    linear_combination -c1-(Us/U)*gB
  have C0f:directional C0 f p=Gs/(2*g)*fs:=by
    rw [Eq]
    field_simp [hA.ne',g0.ne']
    linear_combination -2*fs*flatPair S.μ C0 A*gA+2*fs*flatPair S.μ A A*aC0
  have C1f:directional C1 f p= -(Us/U)*U^2/g*fs:=by
    rw [Eq]
    have E:flatPair S.μ C1 A/flatPair S.μ A A=(a*flatPair S.μ C1 A)/(a*flatPair S.μ A A):=by
      field_simp [a0.ne',hA.ne']
    rw [E,aC1,gA]
  have h0:=tube_hessian_chain S hf reg 0 0
  have h1:=tube_hessian_chain S hf reg 1 1
  change _=tubeHessPair S f p A A+directional C0 f p at h0
  change _=tubeHessPair S f p B B+directional C1 f p at h1
  have e1:orbitD 1 (orbitD 1 (fun w=>f (φ w))) z=0:=by
    unfold orbitD;rw [hconst.fderiv_eq];simp
  rw [C0f] at h0
  rw [e1,C1f] at h1
  rw [tube_hessian_trace S f g0 (M.2.2.trans_gt (sq_pos_of_pos u0)) M.1,M.2.2]
  change tubeHessPair S f p A A/g+tubeHessPair S f p B B/U^2=
    (orbitD 0 (orbitD 0 (fun w=>f (φ w))) z-(Gs/(2*g)-Us/U)*fs)/g
  have eA:tubeHessPair S f p A A=orbitD 0 (orbitD 0 (fun w=>f (φ w))) z-Gs/(2*g)*fs:=by linarith only [h0]
  have eB:tubeHessPair S f p B B=(Us/U)*U^2/g*fs:=by
    calc
      _ = -(-(Us/U)*U^2/g*fs):=by linarith only [h1]
      _ = _ := by ring
  rw [eA,eB]
  field_simp [g0.ne',u0.ne']
  ring

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
