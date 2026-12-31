/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeTrace
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeFactorization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Actual harmonic conformal coordinate of the split tube

Before arclength reparametrization, the meridional length element
is sqrt(g_ss) ds. Thus the conformal coordinate has derivative
sqrt(g_ss)/β(s). Its primitive is genuinely twice differentiable
on the interior strip. The native orbit Laplacian of every scalar
having this pullback is zero. -/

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

def tubeInitialMetric (S:Space)(φ:OrbitPlane→OrbitPlane)(s:ℝ):ℝ:=
  lapseTubeMetric S φ (s,0) 0 0

def tubeInitialLapse (S:Space)(φ:OrbitPlane→OrbitPlane)(s:ℝ):ℝ:=
  tubeLapse S φ (s,0)

def tubeEtaSpeed (S:Space)(φ:OrbitPlane→OrbitPlane)(s:ℝ):ℝ:=
  Real.sqrt (tubeInitialMetric S φ s)/tubeInitialLapse S φ s

/-- A genuine conformal meridional coordinate, with a fixed additive
constant at the middle of the initial leaf. -/
def tubeEta (S:Space)(φ:OrbitPlane→OrbitPlane)(s:ℝ):ℝ:=
  ∫r in (1/2:ℝ)..s,tubeEtaSpeed S φ r

variable {S:Space}(W:GlobalTwist S)
variable {β:ℝ→OrbitPlane}{φ:OrbitPlane→OrbitPlane}{δ:ℝ}
variable (F:LapseNormalFamily S β φ δ)
include F

omit F in
private theorem lapseTubeMetric_regular (S:Space){φ:OrbitPlane→OrbitPlane}{z:OrbitPlane}
    (reg:ContDiffAt ℝ 2 φ z)(i j:OrbitSlot):
    ContDiffAt ℝ 1 (fun w=>lapseTubeMetric S φ w i j) z := by
  have A:=planeD_regular reg i
  have B:=planeD_regular reg j
  have H:ContDiffAt ℝ 1 (fun w=>S.a (φ w)) z:=
    (S.a_smooth.contDiffAt.of_le (by simp)).comp z (reg.of_le (by norm_num))
  exact (contDiffAt_const.mul H).exp.mul (((contDiffAt_const.mul A.fst).mul B.fst).add (A.snd.mul B.snd))

theorem LapseNormalFamily.tube_initial_metric_regular {s:ℝ}(hs:s∈Ioo 0 1):
    ContDiffAt ℝ 1 (tubeInitialMetric S φ) s := by
  have reg:ContDiffAt ℝ 2 φ (s,0):=(F.regular (s,0)
    ⟨Ioo_subset_Icc_self hs,neg_lt_zero.mpr F.time_pos,F.time_pos⟩).of_le (by norm_num)
  exact (lapseTubeMetric_regular S reg 0 0).comp s (contDiffAt_id.prodMk contDiffAt_const)

theorem LapseNormalFamily.tube_initial_lapse_regular {s:ℝ}(hs:s∈Ioo 0 1):
    ContDiffAt ℝ 2 (tubeInitialLapse S φ) s :=
  (F.tube_lapse_regular (show (s,0)∈Ioo 0 1×ˢIoo (-δ) δ from
    ⟨hs,neg_lt_zero.mpr F.time_pos,F.time_pos⟩)).comp s (contDiffAt_id.prodMk contDiffAt_const)

theorem LapseNormalFamily.tube_initial_metric_pos {s:ℝ}(hs:s∈Ioo 0 1):
    0<tubeInitialMetric S φ s :=
  conformalAreaPair_positive S.μ_pos.ne' S.a (φ (s,0)) _
    (F.tangent_nonzero (s,0) ⟨Ioo_subset_Icc_self hs,neg_lt_zero.mpr F.time_pos,F.time_pos⟩)

theorem LapseNormalFamily.tube_initial_lapse_pos {s:ℝ}(hs:s∈Ioo 0 1):
    0<tubeInitialLapse S φ s :=
  F.tube_lapse_pos (show (s,0)∈Ioo 0 1×ˢIoo (-δ) δ from ⟨hs,neg_lt_zero.mpr F.time_pos,F.time_pos⟩)

theorem LapseNormalFamily.tube_eta_speed_regular {s:ℝ}(hs:s∈Ioo 0 1):
    ContDiffAt ℝ 1 (tubeEtaSpeed S φ) s :=
  ((F.tube_initial_metric_regular hs).sqrt (F.tube_initial_metric_pos hs).ne').div
    ((F.tube_initial_lapse_regular hs).of_le (by norm_num)) (F.tube_initial_lapse_pos hs).ne'

theorem LapseNormalFamily.tube_eta_derivative {s:ℝ}(hs:s∈Ioo 0 1):
    HasDerivAt (tubeEta S φ) (tubeEtaSpeed S φ s) s := by
  have h:ContinuousOn (tubeEtaSpeed S φ) (Ioo 0 1):=
    fun r hr=>(F.tube_eta_speed_regular hr).continuousAt.continuousWithinAt
  have sub:uIcc (1/2:ℝ) s⊆Ioo 0 1:=by
    have h0:(1/2:ℝ)∈Ioo 0 1:=by norm_num
    rcases le_total (1/2:ℝ) s with H|H
    · rw [uIcc_of_le H];exact fun t ht=>⟨h0.1.trans_le ht.1,ht.2.trans_lt hs.2⟩
    · rw [uIcc_of_ge H];exact fun t ht=>⟨hs.1.trans_le ht.1,ht.2.trans_lt h0.2⟩
  exact intervalIntegral.integral_hasDerivAt_right
    ((h.mono sub).intervalIntegrable) (h.stronglyMeasurableAtFilter isOpen_Ioo s hs)
    (F.tube_eta_speed_regular hs).continuousAt

theorem LapseNormalFamily.tube_eta_regular {s:ℝ}(hs:s∈Ioo 0 1):
    ContDiffAt ℝ 2 (tubeEta S φ) s := by
  have C:ContDiffOn ℝ 2 (tubeEta S φ) (Ioo 0 1):=by
    rw [show (2:ℕ∞ω)=1+1 by norm_num,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun r hr=>(F.tube_eta_derivative hr).differentiableAt.differentiableWithinAt,by simp,
      (show ContDiffOn ℝ 1 (tubeEtaSpeed S φ) (Ioo 0 1) from
        fun r hr=>(F.tube_eta_speed_regular hr).contDiffWithinAt).congr
          (fun r hr=>(F.tube_eta_derivative hr).deriv)⟩
  exact C.contDiffAt (isOpen_Ioo.mem_nhds hs)

omit F in
private theorem orbitD_fst_comp {f:ℝ→ℝ}{z:OrbitPlane}(hf:DifferentiableAt ℝ f z.1):
    orbitD 0 (fun w:OrbitPlane=>f w.1) z=deriv f z.1 ∧
      orbitD 1 (fun w:OrbitPlane=>f w.1) z=0 := by
  have D:HasFDerivAt (fun w:OrbitPlane=>f w.1)
      ((fderiv ℝ f z.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) z:=
    hf.hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  unfold orbitD
  rw [D.fderiv]
  constructor
  · rfl
  · simp [planarBasis]

private theorem tube_eta_speed_deriv {s:ℝ}(hs:s∈Ioo 0 1):
    deriv (tubeEtaSpeed S φ) s =
      (deriv (tubeInitialMetric S φ) s/(2*tubeInitialMetric S φ s)-
        deriv (tubeInitialLapse S φ) s/tubeInitialLapse S φ s)*tubeEtaSpeed S φ s := by
  let g:=tubeInitialMetric S φ
  let b:=tubeInitialLapse S φ
  have gp:0<g s:=F.tube_initial_metric_pos hs
  have bp:0<b s:=F.tube_initial_lapse_pos hs
  have dg:HasDerivAt g (deriv g s) s:=(F.tube_initial_metric_regular hs).differentiableAt (by norm_num) |>.hasDerivAt
  have db:HasDerivAt b (deriv b s) s:=(F.tube_initial_lapse_regular hs).differentiableAt (by norm_num) |>.hasDerivAt
  have D:= (dg.sqrt gp.ne').div db bp.ne'
  change HasDerivAt (tubeEtaSpeed S φ) _ s at D
  rw [D.deriv]
  change _=(deriv g s/(2*g s)-deriv b s/b s)*(Real.sqrt (g s)/b s)
  have p:0<Real.sqrt (g s):=Real.sqrt_pos.mpr gp
  field_simp [gp.ne',bp.ne',p.ne']
  rw [Real.sq_sqrt gp.le]
  ring

variable (hc:∀ s∈Ioo 0 1,lapseFlowMean S W φ (s,0)=0)
variable (hm:∀ t∈Ioo (-δ) δ,(∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,0))≤
  ∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,t))
include W hc hm

/-- Any genuine scalar with the actual meridional conformal-coordinate
pullback is harmonic for the original native orbit coordinates. -/
theorem LapseNormalFamily.tube_eta_harmonic {f:OrbitPlane→ℝ}{z:OrbitPlane}
    (hz:z∈Ioo 0 1×ˢIoo (-δ) δ)
    (hf:ContDiffAt ℝ 2 f (φ z))
    (hEq:(fun w=>f (φ w))=ᶠ[𝓝 z] fun w=>tubeEta S φ w.1):
    lap S.μ f (φ z)=0 := by
  let g:=tubeInitialMetric S φ
  let b:=tubeInitialLapse S φ
  let η:=tubeEta S φ
  let k:=tubeEtaSpeed S φ
  have win:∀ᶠ w in 𝓝 z,w∈Ioo 0 1×ˢIoo (-δ) δ:=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz
  have E0:orbitD 0 (fun w=>f (φ w)) z=k z.1:=by
    unfold orbitD
    rw [hEq.fderiv_eq]
    exact (orbitD_fst_comp ((F.tube_eta_derivative hz.1).differentiableAt)).1.trans
      (F.tube_eta_derivative hz.1).deriv
  have E:orbitD 0 (fun w=>f (φ w))=ᶠ[𝓝 z] fun w=>k w.1:=by
    filter_upwards [hEq.eventuallyEq_nhds,win] with w he hw
    unfold orbitD
    rw [he.fderiv_eq]
    exact (orbitD_fst_comp ((F.tube_eta_derivative hw.1).differentiableAt)).1.trans
      (F.tube_eta_derivative hw.1).deriv
  have E1:orbitD 1 (fun w=>f (φ w))=ᶠ[𝓝 z] fun _=>0:=by
    filter_upwards [hEq.eventuallyEq_nhds,win] with w he hw
    unfold orbitD
    rw [he.fderiv_eq]
    exact (orbitD_fst_comp ((F.tube_eta_derivative hw.1).differentiableAt)).2
  have E00:orbitD 0 (orbitD 0 (fun w=>f (φ w))) z=deriv k z.1:=by
    unfold orbitD
    rw [E.fderiv_eq]
    exact (orbitD_fst_comp ((F.tube_eta_speed_regular hz.1).differentiableAt (by norm_num))).1
  have EG:(fun w=>lapseTubeMetric S φ w 0 0)=ᶠ[𝓝 z] fun w=>g w.1:=
    win.mono (fun w hw=>(F.tube_metric_rigid W hc hm hw).1)
  have EGs:orbitD 0 (fun w=>lapseTubeMetric S φ w 0 0) z=deriv g z.1:=by
    unfold orbitD
    rw [EG.fderiv_eq]
    exact (orbitD_fst_comp ((F.tube_initial_metric_regular hz.1).differentiableAt (by norm_num))).1
  let c:=tubeLapse S φ ((1/2:ℝ),z.2)/tubeLapse S φ ((1/2:ℝ),0)
  have c0:0<c:=div_pos
    (F.tube_lapse_pos (show ((1/2:ℝ),z.2)∈Ioo 0 1×ˢIoo (-δ) δ from ⟨by norm_num,hz.2⟩))
    (F.tube_lapse_pos (show ((1/2:ℝ),0)∈Ioo 0 1×ˢIoo (-δ) δ from
      ⟨by norm_num,neg_lt_zero.mpr F.time_pos,F.time_pos⟩))
  have Eu:tubeLapse S φ z=b z.1*c:=F.tube_lapse_factorization W hc hm hz
  have Eus:orbitD 0 (tubeLapse S φ) z=deriv b z.1*c:=by
    have e:HasDerivAt (fun s=>tubeLapse S φ (s,z.2)) (deriv b z.1*c) z.1 :=
      (((F.tube_initial_lapse_regular hz.1).differentiableAt (by norm_num)).hasDerivAt.mul_const c).congr_of_eventuallyEq
        ((show ∀ᶠ s in 𝓝 z.1,s∈Ioo 0 1 from isOpen_Ioo.mem_nhds hz.1).mono
          fun s hs=>F.tube_lapse_factorization W hc hm
            (show (s,z.2)∈Ioo 0 1×ˢIoo (-δ) δ from ⟨hs,hz.2⟩))
    exact (tube_scalar_space_section ((F.tube_lapse_regular hz).differentiableAt (by norm_num))).unique e
  have H:=F.tube_trace_leaf_scalar W hc hm hz hf E1
  have Eg:lapseTubeMetric S φ z 0 0=g z.1:=EG.self_of_nhds
  rw [E0,E00,EGs,Eg,Eus,Eu] at H
  rw [show deriv b z.1*c/(b z.1*c)=deriv b z.1/b z.1 by
    field_simp [(F.tube_initial_lapse_pos hz.1).ne',c0.ne']] at H
  rw [tube_eta_speed_deriv F hz.1,sub_self,zero_div,spatialHorizontalTrace_eq] at H
  exact (mul_eq_zero.mp H).resolve_left (inv_ne_zero (Real.exp_ne_zero _))

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
