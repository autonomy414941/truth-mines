/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeConnection
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLapseNormalFlowGeometry
import Mathlib.Tactic

/-! # Mixed Ricci and Hessian on the actual normal tube

The mixed base Ricci term vanishes by the conformal two-dimensional
Ricci formula. The mixed axial-radius Hessian vanishes by its actual
normal constancy and the mixed connection already computed. The
native substatic identity therefore gives the mixed lapse Hessian
equal to zero. -/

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

def tubeHessPair (S:Space)(f:OrbitPlane→ℝ)(p A B:OrbitPlane):ℝ :=
  ∑ i:OrbitSlot,∑ j:OrbitSlot,tubeSlot A i*horizHess S f i j p*tubeSlot B j

def tubeCovVelocity (S:Space)(φ:OrbitPlane→OrbitPlane)(z:OrbitPlane)
    (i j:OrbitSlot):OrbitPlane :=
  planeD i (planeD j φ) z+tubeGammaPair S (φ z) (planeD i φ z) (planeD j φ z)

/-- The literal second-derivative chain rule with the native Christoffel
correction in the pulled-back coordinates. -/
theorem tube_hessian_chain (S:Space){f:OrbitPlane→ℝ}{φ:OrbitPlane→OrbitPlane}{z:OrbitPlane}
    (hf:ContDiffAt ℝ 2 f (φ z))(hφ:ContDiffAt ℝ 2 φ z)(i j:OrbitSlot):
    orbitD i (orbitD j (fun w=>f (φ w))) z =
      tubeHessPair S f (φ z) (planeD i φ z) (planeD j φ z) +
        directional (tubeCovVelocity S φ z i j) f (φ z) := by
  let A:=planeD i φ z
  let B:=planeD j φ
  let g0:=fun w=>orbD 0 f (φ w)
  let g1:=fun w=>orbD 1 f (φ w)
  have hfd:=hf.differentiableAt (by norm_num)
  have hφd:=hφ.differentiableAt (by norm_num)
  have dB: DifferentiableAt ℝ B z:=(planeD_regular hφ j).differentiableAt (by norm_num)
  have dG(k:OrbitSlot):DifferentiableAt ℝ (orbD k f) (φ z):=
    (directional_contDiffAt (n:=1) (planarBasis k) hf).differentiableAt (by norm_num)
  have d0:DifferentiableAt ℝ g0 z:=(dG 0).comp z hφd
  have d1:DifferentiableAt ℝ g1 z:=(dG 1).comp z hφd
  have e:orbitD j (fun w=>f (φ w))=ᶠ[𝓝 z] fun w=>(B w).1*g0 w+(B w).2*g1 w:=by
    filter_upwards [hφ.eventually (by norm_num),hφ.continuousAt.tendsto.eventually (hf.eventually (by norm_num))] with w hw fw
    rw [tube_scalar_chain (fw.differentiableAt (by norm_num)) (hw.differentiableAt (by norm_num)),
      directional_components]
  have G0:orbitD i g0 z=A.1*orbDD 0 0 f (φ z)+A.2*orbDD 1 0 f (φ z):=by
    rw [tube_scalar_chain (dG 0) hφd,directional_components]
  have G1:orbitD i g1 z=A.1*orbDD 0 1 f (φ z)+A.2*orbDD 1 1 f (φ z):=by
    rw [tube_scalar_chain (dG 1) hφd,directional_components]
  have dP:=directional_add_real (planarBasis i) (dB.fst.mul d0) (dB.snd.mul d1)
  have dL:=directional_mul_real (planarBasis i) dB.fst d0
  have dR:=directional_mul_real (planarBasis i) dB.snd d1
  have D:orbitD i (fun w=>(B w).1*g0 w+(B w).2*g1 w) z =
      (planeD i B z).1*g0 z+(B z).1*orbitD i g0 z+
       ((planeD i B z).2*g1 z+(B z).2*orbitD i g1 z) := by
    change directional (planarBasis i) (fun w=>(B w).1*g0 w+(B w).2*g1 w) z=_
    change directional (planarBasis i) (fun w=>(B w).1*g0 w+(B w).2*g1 w) z=
      directional (planarBasis i) (fun w=>(B w).1*g0 w) z+
      directional (planarBasis i) (fun w=>(B w).2*g1 w) z at dP
    rw [dP]
    change directional (planarBasis i) (fun w=>(B w).1*g0 w) z=
      directional (planarBasis i) (fun w=>(B w).1) z*g0 z+(B z).1*directional (planarBasis i) g0 z at dL
    change directional (planarBasis i) (fun w=>(B w).2*g1 w) z=
      directional (planarBasis i) (fun w=>(B w).2) z*g1 z+(B z).2*directional (planarBasis i) g1 z at dR
    rw [dL,dR]
    rfl
  have E:orbitD i (orbitD j (fun w=>f (φ w))) z =
      orbitD i (fun w=>(B w).1*g0 w+(B w).2*g1 w) z := by
    unfold orbitD
    rw [e.fderiv_eq]
  rw [E,D,G0,G1,directional_components]
  simp [tubeHessPair,tubeCovVelocity,tubeGammaPair,tubeSlot,Fin.sum_univ_two,horizHess,A,B,g0,g1]
  ring

private theorem tube_baseRicci_mixed (S:Space){φ:OrbitPlane→OrbitPlane}{z:OrbitPlane}
    (ho:lapseTubeMetric S φ z 0 1=0):
    ∑ i:OrbitSlot,∑ j:OrbitSlot,tubeSlot (planeD 0 φ z) i*horizRic S (φ z) i j*
      tubeSlot (planeD 1 φ z) j=0 := by
  have Q:=conformal_base_ric S.μ_pos.ne' (S.a_smooth.contDiffAt.of_le (by simp)) (p:=φ z)
  have h:flatPair S.μ (planeD 0 φ z) (planeD 1 φ z)=0:=
    (mul_eq_zero.mp ho).resolve_left (Real.exp_ne_zero _)
  simp only [raw_lapse_ric_eq,Q,Fin.sum_univ_two,tubeSlot]
  norm_num
  unfold flatPair at h
  linear_combination -(conformalLaplacian S.μ S.a (φ z))*h

variable {S:Space}(W:GlobalTwist S)
variable {β:ℝ→OrbitPlane}{φ:OrbitPlane→OrbitPlane}{δ:ℝ}
variable (F:LapseNormalFamily S β φ δ)
include F

variable (hc:∀ s∈Ioo 0 1,lapseFlowMean S W φ (s,0)=0)
variable (hm:∀ t∈Ioo (-δ) δ,(∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,0))≤
  ∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,t))
include W hc hm

theorem LapseNormalFamily.tube_mixed_hessian_V {z:OrbitPlane}
    (hz:z∈Ioo 0 1×ˢIoo (-δ) δ):
    tubeHessPair S S.V (φ z) (planeD 0 φ z) (planeD 1 φ z)=0 := by
  have R:=(F.minimum_rigidity W hc hm).2
  have d(w:OrbitPlane)(hw:w∈Ioo 0 1×ˢIoo (-δ) δ):
      orbitD 1 (fun q=>S.V (φ q)) w=0 := by
    have pd:=((V_smooth S).differentiable (by simp) _).comp w
      ((F.regular w ⟨Ioo_subset_Icc_self hw.1,hw.2⟩).differentiableAt (by norm_num))
    exact (orbitD_time_section pd).unique
      (F.normal_invariants W hw (R w hw).2.2.2 (R w hw).2.2.1).1
  have e:orbitD 1 (fun q=>S.V (φ q))=ᶠ[𝓝 z] fun _=>0:=
    (show ∀ᶠ w in 𝓝 z,w∈Ioo 0 1×ˢIoo (-δ) δ from
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz).mono d
  have E:orbitD 0 (orbitD 1 (fun q=>S.V (φ q))) z=0:=by
    unfold orbitD
    rw [e.fderiv_eq]
    simp
  have reg:ContDiffAt ℝ 2 φ z:=(F.regular z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩).of_le (by norm_num)
  have H:=tube_hessian_chain S ((V_smooth S).contDiffAt.of_le (by simp)) reg 0 1
  change _=tubeHessPair S S.V (φ z) (planeD 0 φ z) (planeD 1 φ z)+
    directional (tubeMixedVelocity S φ z) S.V (φ z) at H
  rw [F.tube_mixed_velocity W hc hm hz] at H
  have vB:directional (planeD 1 φ z) S.V (φ z)=0:=
    (tube_scalar_chain ((V_smooth S).differentiable (by simp) _) (reg.differentiableAt (by norm_num)) 1).symm.trans (d z hz)
  have H0:directional ((orbitD 0 (fun w=>S.U (φ w)) z/S.U (φ z))•planeD 1 φ z) S.V (φ z)=0:=by
    unfold directional at *
    rw [map_smul,vB,smul_zero]
  rw [E,H0,add_zero] at H
  exact H.symm

/-- The physical Hessian of the lapse has zero mixed component in the
actual pulled-back frame, as required by (5.2). -/
theorem LapseNormalFamily.tube_mixed_hessian_U {z:OrbitPlane}
    (hz:z∈Ioo 0 1×ˢIoo (-δ) δ):
    tubeHessPair S S.U (φ z) (planeD 0 φ z) (planeD 1 φ z)=0 := by
  let A:=planeD 0 φ z
  let B:=planeD 1 φ z
  let p:=φ z
  have hp:=F.interiorImage hz
  have u0:= (U_pos S hp).ne'
  have v0:= (V_pos S hp).ne'
  have H:=F.tube_mixed_hessian_V W hc hm hz
  have R:=tube_baseRicci_mixed S (F.tube_metric_orth hz).1
  have Q0:= (F.tube_metric_orth hz).1
  rw [lapseTubeMetric_eq_Q] at Q0
  have b0:lapseFlowTwistNormal S W φ z=0:=((F.minimum_rigidity W hc hm).2 z hz).2.2.1
  have b:∑ j:OrbitSlot,spatialTwistB S W p j*tubeSlot B j=0:=by
    unfold lapseFlowTwistNormal lapseFlowNormal at b0
    simp [Fin.sum_univ_two,tubeSlot,B,p] at *
    field_simp [u0] at b0
    linarith only [b0]
  have E(i j:OrbitSlot):=spatialSubstaticBase_eq S W hp i j
  have EQ:
      (∑ i:OrbitSlot,∑ j:OrbitSlot,tubeSlot A i*horizRic S p i j*tubeSlot B j)
        -tubeHessPair S S.V p A B/S.V p-tubeHessPair S S.U p A B/S.U p+
      spatialLapseRatio S p*(∑ i:OrbitSlot,∑ j:OrbitSlot,tubeSlot A i*Q S p i j*tubeSlot B j)=
        2*(∑ i:OrbitSlot,tubeSlot A i*spatialTwistB S W p i)*
          (∑ j:OrbitSlot,spatialTwistB S W p j*tubeSlot B j):=by
    unfold spatialSubstaticBase spatialBaseRicci at E
    simp only [tubeHessPair,Fin.sum_univ_two]
    dsimp only [p] at E ⊢
    linear_combination (norm:= (field_simp [u0,v0];ring)) tubeSlot A 0*tubeSlot B 0*E 0 0+tubeSlot A 0*tubeSlot B 1*E 0 1+
      tubeSlot A 1*tubeSlot B 0*E 1 0+tubeSlot A 1*tubeSlot B 1*E 1 1
  change _-tubeHessPair S S.V (φ z) (planeD 0 φ z) (planeD 1 φ z)/S.V (φ z)-_+_=_ at EQ
  rw [R,H,Q0,b,zero_div,sub_zero,mul_zero,mul_zero,add_zero,zero_sub,neg_eq_zero] at EQ
  exact (div_eq_zero_iff.mp EQ).resolve_right u0

theorem LapseNormalFamily.tube_lapse_mixed_rate {z:OrbitPlane}
    (hz:z∈Ioo 0 1×ˢIoo (-δ) δ):
    orbitD 0 (orbitD 1 (fun w=>S.U (φ w))) z =
      orbitD 0 (fun w=>S.U (φ w)) z/S.U (φ z)*orbitD 1 (fun w=>S.U (φ w)) z := by
  have reg:ContDiffAt ℝ 2 φ z:=(F.regular z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩).of_le (by norm_num)
  have H:=tube_hessian_chain S ((U_smooth S).contDiffAt.of_le (by simp)) reg 0 1
  change _=tubeHessPair S S.U (φ z) (planeD 0 φ z) (planeD 1 φ z)+
    directional (tubeMixedVelocity S φ z) S.U (φ z) at H
  rw [F.tube_mixed_hessian_U W hc hm hz,zero_add,F.tube_mixed_velocity W hc hm hz] at H
  rw [H, tube_scalar_chain ((U_smooth S).differentiable (by simp) _) (reg.differentiableAt (by norm_num)) 1]
  unfold directional
  rw [map_smul]
  rfl

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
