/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeMetric
import Mathlib.Tactic

/-! # The actual mixed covariant derivative of the normal coordinates

The mixed acceleration uses the native spatial Christoffel symbols,
not a new connection on an abstract product model. Metric
compatibility and the true rigid-strip identities determine it
uniquely. -/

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

def tubeGammaPair (S:Space)(p A B:OrbitPlane):OrbitPlane :=
  (∑ i:OrbitSlot,∑ j:OrbitSlot,tubeSlot A i*tubeSlot B j*horizGamma S p 0 i j,
   ∑ i:OrbitSlot,∑ j:OrbitSlot,tubeSlot A i*tubeSlot B j*horizGamma S p 1 i j)

/-- The native pullback covariant derivative of the time-coordinate vector
in the meridional coordinate direction. -/
def tubeMixedVelocity (S:Space)(φ:OrbitPlane→OrbitPlane)(z:OrbitPlane):OrbitPlane :=
  planeD 0 (planeD 1 φ) z+tubeGammaPair S (φ z) (planeD 0 φ z) (planeD 1 φ z)

theorem tubeGammaPair_left (S:Space)(p A B:OrbitPlane):
    flatPair S.μ (tubeGammaPair S p A B) A =
      directional B S.a p*flatPair S.μ A A := by
  rw [directional_components]
  simp [tubeGammaPair,flatPair,tubeSlot,Fin.sum_univ_two,horizGamma_eq,RawCircular.conformalSymbols]
  field_simp [S.μ_pos.ne']
  ring

theorem tubeGammaPair_right (S:Space)(p A B:OrbitPlane):
    flatPair S.μ (tubeGammaPair S p A B) B =
      directional A S.a p*flatPair S.μ B B := by
  rw [directional_components]
  simp [tubeGammaPair,flatPair,tubeSlot,Fin.sum_univ_two,horizGamma_eq,RawCircular.conformalSymbols]
  field_simp [S.μ_pos.ne']
  ring

theorem tube_scalar_chain {f:OrbitPlane→ℝ}{φ:OrbitPlane→OrbitPlane}{z:OrbitPlane}
    (hf:DifferentiableAt ℝ f (φ z))(hφ:DifferentiableAt ℝ φ z)(i:OrbitSlot):
    orbitD i (fun w=>f (φ w)) z = directional (planeD i φ z) f (φ z) := by
  unfold orbitD directional
  have E:fderiv ℝ (fun w=>f (φ w)) z=(fderiv ℝ f (φ z)).comp (fderiv ℝ φ z):=
    (hf.hasFDerivAt.comp z hφ.hasFDerivAt).fderiv
  rw [E,planeD_eq_fderiv i hφ]
  rfl

theorem lapseTubeMetric_diff (S:Space){φ:OrbitPlane→OrbitPlane}{z:OrbitPlane}
    (reg:ContDiffAt ℝ 2 φ z)(i j:OrbitSlot):
    DifferentiableAt ℝ (fun w=>lapseTubeMetric S φ w i j) z := by
  have A:=(planeD_regular reg i).differentiableAt (by norm_num)
  have B:=(planeD_regular reg j).differentiableAt (by norm_num)
  have H:=((S.a_smooth.differentiable (by simp) (φ z)).comp z
    (reg.differentiableAt (by norm_num))).const_mul 2
  exact H.exp.mul (((A.fst.const_mul (S.μ^2)).mul B.fst).add (A.snd.mul B.snd))

theorem tubeMixedVelocity_left (S:Space){φ:OrbitPlane→OrbitPlane}{z:OrbitPlane}
    (reg:ContDiffAt ℝ 2 φ z):
    orbitD 1 (fun w=>lapseTubeMetric S φ w 0 0) z =
      2*Real.exp (2*S.a (φ z))*flatPair S.μ (tubeMixedVelocity S φ z) (planeD 0 φ z) := by
  have d:=direction_flow_pair S.μ 1 (v:=planeD 0 φ) (w:=planeD 0 φ)
    (reg.differentiableAt (by norm_num)) (S.a_smooth.differentiable (by simp) (φ z))
    ((planeD_regular reg 0).differentiableAt (by norm_num))
    ((planeD_regular reg 0).differentiableAt (by norm_num))
  change orbitD 1 (fun w=>lapseTubeMetric S φ w 0 0) z=_ at d
  rw [d,planeD_mixed reg]
  have C:=tubeGammaPair_left S (φ z) (planeD 0 φ z) (planeD 1 φ z)
  unfold tubeMixedVelocity
  unfold flatPair at C ⊢
  simp only [Prod.fst_add,Prod.snd_add]
  linear_combination -2*Real.exp (2*S.a (φ z))*C

theorem tubeMixedVelocity_right (S:Space){φ:OrbitPlane→OrbitPlane}{z:OrbitPlane}
    (reg:ContDiffAt ℝ 2 φ z):
    orbitD 0 (fun w=>lapseTubeMetric S φ w 1 1) z =
      2*Real.exp (2*S.a (φ z))*flatPair S.μ (tubeMixedVelocity S φ z) (planeD 1 φ z) := by
  have d:=direction_flow_pair S.μ 0 (v:=planeD 1 φ) (w:=planeD 1 φ)
    (reg.differentiableAt (by norm_num)) (S.a_smooth.differentiable (by simp) (φ z))
    ((planeD_regular reg 1).differentiableAt (by norm_num))
    ((planeD_regular reg 1).differentiableAt (by norm_num))
  change orbitD 0 (fun w=>lapseTubeMetric S φ w 1 1) z=_ at d
  rw [d]
  have C:=tubeGammaPair_right S (φ z) (planeD 0 φ z) (planeD 1 φ z)
  unfold tubeMixedVelocity
  unfold flatPair at C ⊢
  simp only [Prod.fst_add,Prod.snd_add]
  linear_combination -2*Real.exp (2*S.a (φ z))*C

private theorem tube_flat_pair_det {μ:ℝ}{A B:OrbitPlane}
    (hA:0<flatPair μ A A)(hB:0<flatPair μ B B)(ho:flatPair μ A B=0):
    A.1*B.2-A.2*B.1≠0 := by
  have E:flatPair μ A A*flatPair μ B B-(flatPair μ A B)^2=
      μ^2*(A.1*B.2-A.2*B.1)^2 := by unfold flatPair;ring
  intro hh
  rw [ho,hh] at E
  nlinarith only [E,mul_pos hA hB]

private theorem tube_flat_pair_unique {μ:ℝ}(hμ:μ≠0){A B C:OrbitPlane}{c:ℝ}
    (hA:0<flatPair μ A A)(hB:0<flatPair μ B B)(ho:flatPair μ A B=0)
    (ha:flatPair μ C A=0)(hb:flatPair μ C B=c*flatPair μ B B): C=c•B := by
  have nd:=tube_flat_pair_det hA hB ho
  have e1:μ^2*(C.1-c*B.1)*(A.1*B.2-A.2*B.1)=0:=by
    unfold flatPair at ha hb ho
    linear_combination B.2*ha-A.2*hb-c*B.2*ho
  have e2:(C.2-c*B.2)*(A.1*B.2-A.2*B.1)=0:=by
    unfold flatPair at ha hb ho
    linear_combination A.1*hb-B.1*ha+c*B.1*ho
  apply Prod.ext
  · change C.1=c*B.1
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp e1).resolve_right nd)).resolve_left (pow_ne_zero _ hμ))
  · change C.2=c*B.2
    exact sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_right nd)

/-- The actual mixed connection coefficient is (U_s/U) ∂τ. -/
theorem LapseNormalFamily.tube_mixed_velocity {S:Space}(W:GlobalTwist S)
    {β:ℝ→OrbitPlane}{φ:OrbitPlane→OrbitPlane}{δ:ℝ}(F:LapseNormalFamily S β φ δ)
    (hc:∀ s∈Ioo 0 1,lapseFlowMean S W φ (s,0)=0)
    (hm:∀ t∈Ioo (-δ) δ,(∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,0))≤
      ∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,t))
    {z:OrbitPlane}(hz:z∈Ioo 0 1×ˢIoo (-δ) δ):
    tubeMixedVelocity S φ z=
      (orbitD 0 (fun w=>S.U (φ w)) z/S.U (φ z))•planeD 1 φ z := by
  let A:=planeD 0 φ z
  let B:=planeD 1 φ z
  let C:=tubeMixedVelocity S φ z
  let U:=S.U (φ z)
  let Us:=orbitD 0 (fun w=>S.U (φ w)) z
  let a:=Real.exp (2*S.a (φ z))
  have u0:0<U:=U_pos S (F.interiorImage hz)
  have a0:0<a:=Real.exp_pos _
  have reg:ContDiffAt ℝ 2 φ z:=(F.regular z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩).of_le (by norm_num)
  have hss:0<a*flatPair S.μ A A:= (F.tube_metric_ss W hz).1
  obtain ⟨hST,_,hTT⟩:=F.tube_metric_orth hz
  change a*flatPair S.μ A B=0 at hST
  change a*flatPair S.μ B B=U^2 at hTT
  have hA:0<flatPair S.μ A A:=(mul_pos_iff.mp hss).resolve_right (fun x=>a0.not_gt x.1) |>.2
  have hB:0<flatPair S.μ B B:=(mul_pos_iff.mp (hTT.trans_gt (sq_pos_of_pos u0))).resolve_right (fun x=>a0.not_gt x.1) |>.2
  have ho:flatPair S.μ A B=0:=(mul_eq_zero.mp hST).resolve_left a0.ne'
  have dss:orbitD 1 (fun w=>lapseTubeMetric S φ w 0 0) z=0:=by
    have d:=orbitD_time_section (lapseTubeMetric_diff S reg 0 0)
    have e:HasDerivAt (fun t=>lapseTubeMetric S φ (z.1,t) 0 0) 0 z.2 :=
      (hasDerivAt_const z.2 (lapseTubeMetric S φ (z.1,0) 0 0)).congr_of_eventuallyEq
        ((show ∀ᶠ t in 𝓝 z.2,t∈Ioo (-δ) δ from isOpen_Ioo.mem_nhds hz.2).mono
          fun t ht=>(F.tube_metric_rigid W hc hm (show (z.1,t)∈Ioo 0 1×ˢIoo (-δ) δ from ⟨hz.1,ht⟩)).1)
    exact d.unique e
  have dtt:orbitD 0 (fun w=>lapseTubeMetric S φ w 1 1) z=2*U*Us:=by
    have e:(fun w=>lapseTubeMetric S φ w 1 1)=ᶠ[𝓝 z] fun w=>S.U (φ w)^2 :=
      (show ∀ᶠ w in 𝓝 z,w∈Ioo 0 1×ˢIoo (-δ) δ from
        (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz).mono fun w hw=>(F.tube_metric_orth hw).2.2
    have ud: DifferentiableAt ℝ (fun w=>S.U (φ w)) z:=
      ((U_smooth S).differentiable (by simp) _).comp z (reg.differentiableAt (by norm_num))
    unfold orbitD
    rw [e.fderiv_eq]
    change directional (planarBasis 0) (fun w=>S.U (φ w)^2) z=_
    rw [directional_sq_real _ ud]
    rfl
  rw [tubeMixedVelocity_left S reg] at dss
  rw [tubeMixedVelocity_right S reg] at dtt
  change 2*a*flatPair S.μ C A=0 at dss
  change 2*a*flatPair S.μ C B=2*U*Us at dtt
  have ca:flatPair S.μ C A=0:=(mul_eq_zero.mp dss).resolve_left (mul_ne_zero (by norm_num) a0.ne')
  have cb:flatPair S.μ C B=Us/U*flatPair S.μ B B:=by
    field_simp [u0.ne']
    apply mul_left_cancel₀ a0.ne'
    linear_combination U/2*dtt-Us*hTT
  exact tube_flat_pair_unique S.μ_pos.ne' hA hB ho ca cb

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
