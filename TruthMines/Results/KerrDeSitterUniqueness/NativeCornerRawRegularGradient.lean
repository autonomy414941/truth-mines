/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerWideHorizonRegularEnergy
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerRawRectangleAnchor
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedDefects
import Mathlib.Tactic

/-! # True translated regular-field gradient masses on both patches -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem cornerShift_preimage_packedRect (t a b l u:ℝ):
    cornerShiftEquiv t ⁻¹' (Icc (t+a) (t+b)×ˢ Icc l u)=cornerPackedRect a b l u:=by
  ext z
  change cornerShiftEquiv t z∈Icc (t+a) (t+b)×ˢ Icc l u↔z 0∈Icc a b∧z 1∈Icc l u
  rw [cornerShiftEquiv_apply]
  constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨⟨by linarith [h1.1],by linarith [h1.2]⟩,h2⟩

theorem cornerShift_gradient_sq_mass (t a b l u:ℝ)(f:OrbitPlane→ℝ)
    (hs:∀p∈Icc (t+a) (t+b)×ˢ Icc l u,DifferentiableAt ℝ f p)
    (hi:IntegrableOn (fun p=>conformalDot 1 f f p) (Icc (t+a) (t+b)×ˢ Icc l u)):
    IntegrableOn (fun z=>‖planarGradient (cornerNormalizedPull 1 t f) z‖^2)
      (cornerPackedRect a b l u)∧
    (∫z in cornerPackedRect a b l u,‖planarGradient (cornerNormalizedPull 1 t f) z‖^2)=
      ∫p in Icc (t+a) (t+b)×ˢ Icc l u,conformalDot 1 f f p:=by
  let I:=Icc (t+a) (t+b)×ˢ Icc l u
  let K:=cornerPackedRect a b l u
  have hK:cornerShiftEquiv t ⁻¹' I=K:=cornerShift_preimage_packedRect t a b l u
  have he(z:E₂)(hz:z∈K):‖planarGradient (cornerNormalizedPull 1 t f) z‖^2=
      conformalDot 1 f f (cornerShiftEquiv t z):=by
    have hp:cornerShiftEquiv t z∈I:=by rw [←hK] at hz;exact hz
    rw [cornerNormalizedPull_planarGradient_sq 1 t (hs _ hp)]
    ring
  have hI:= (cornerShift_integrableOn t (fun p=>conformalDot 1 f f p) I).mpr hi
  rw [hK] at hI
  refine ⟨hI.congr_fun (fun z hz=>(he z hz).symm) (cornerPackedRect_compact _ _ _ _).measurableSet,?_⟩
  calc
    (∫z in K,‖planarGradient (cornerNormalizedPull 1 t f) z‖^2)=
      ∫z in K,conformalDot 1 f f (cornerShiftEquiv t z):=
        setIntegral_congr_fun (cornerPackedRect_compact _ _ _ _).measurableSet he
    _=∫p in I,conformalDot 1 f f p:=by rw [←hK,cornerShift_integral]

theorem nativeCorner_raw_regular_gradient_sq_bound {B Mmax:ℝ}(hB:0≤B)(hMmax:0≤Mmax):
    ∃N≥0,∀(S:Space)(T:GlobalTwist S)(left north upper:Bool){r0 δ d t:ℝ},
      0<r0→ r0≤S.μ*Real.pi/2→ r0≤Real.pi/2→ r0≤δ→0<δ→δ<Real.pi→0<d→
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)→
      nativePolarNormalization S T r0 δ B d≤Mmax→2≤t→
      let K:=cornerPackedRect (-1) 1 (cornerAnchorLower upper)
        (cornerAnchorLower upper+cornerAnchorWidth upper)
      let q:=cornerNormalizedPull 1 t (if upper then logCornerP S T left north r0 else logCornerA S left north r0)
      IntegrableOn (fun z=>‖planarGradient q z‖^2) K∧
      (∫z in K,‖planarGradient q z‖^2)≤N:=by
  obtain ⟨C,hC,HC⟩:=logCorner_wideHorizon_regular_energy_bound hB
  let N:=max ((10/axisSquareEta B)*3*Mmax) (C*3*Mmax)
  have hN:0≤N:=le_trans (by positivity : (0:ℝ)≤C*3*Mmax) (le_max_right _ _)
  refine ⟨N,hN,?_⟩
  intro S T left north upper r0 δ d t hr hrx hry hrδ hδ hδπ hd hb hm ht
  have hX:r0<S.μ*Real.pi:=by nlinarith [mul_pos S.μ_pos Real.pi_pos]
  have hY:r0<Real.pi:=by linarith [Real.pi_pos]
  have ha:0≤t-1:=by linarith
  have hLen:t+1-(t-1)=2:=by ring
  cases upper
  · simp only [cornerAnchorLower,cornerAnchorWidth,Bool.false_eq_true,ite_false,zero_add]
    obtain ⟨⟨iQ,iA,hA⟩,_⟩:=logCorner_regular_patch_energy_bound S T left north hr hrx hry hrδ hδ hδπ hB hd
      hb hm (a:=t-1) (b:=t+1) ha (by linarith)
    rw [hLen] at hA
    norm_num at hA
    let I:=Icc (t-1) (t+1)×ˢ Icc 0 (Real.pi/3)
    have hQ:0≤∫z in I,logCornerQ S left north r0 z:=by
      apply integral_nonneg
      intro z
      exact mul_nonneg (mul_nonneg (by norm_num) S.Λ_pos.le) (Real.exp_pos _).le
    have hBound:(∫z in I,conformalDot 1 (logCornerA S left north r0) (logCornerA S left north r0) z)≤
        (10/axisSquareEta B)*3*Mmax:=by
      change (∫z in I,logCornerQ S left north r0 z)+(∫z in I,conformalDot 1 (logCornerA S left north r0) (logCornerA S left north r0) z)≤_ at hA
      linarith
    obtain ⟨hi,he⟩:=cornerShift_gradient_sq_mass t (-1) 1 0 (Real.pi/3) (logCornerA S left north r0)
      (fun p hp=>(logCornerA_reflected_smoothAt S T left north hr hX hY (by linarith [hp.1.1])
        ⟨by linarith [hp.2.1,Real.pi_pos],by linarith [hp.2.2,Real.pi_pos]⟩).differentiableAt (by simp))
      (by simpa only [sub_eq_add_neg] using iA)
    exact ⟨hi,he.le.trans (by simpa only [sub_eq_add_neg] using hBound.trans (le_max_left _ _))⟩
  · simp only [cornerAnchorLower,cornerAnchorWidth,ite_true,add_sub_cancel]
    have e:Real.pi/10+(Real.pi/2-Real.pi/10)=Real.pi/2:=by ring
    simp only [e]
    obtain ⟨iQ,iP,hP⟩:=HC S T left north hr hrx hry hrδ hδ hδπ hd hb hm (a:=t-1) (b:=t+1)
      (by linarith) (by linarith)
    rw [hLen] at hP
    norm_num at hP
    let J:=Icc (t-1) (t+1)×ˢ Icc (Real.pi/10) (Real.pi/2)
    have hQ:0≤∫z in J,logCornerQ S left north r0 z:=by
      apply integral_nonneg
      intro z
      exact mul_nonneg (mul_nonneg (by norm_num) S.Λ_pos.le) (Real.exp_pos _).le
    have hBound:(∫z in J,conformalDot 1 (logCornerP S T left north r0) (logCornerP S T left north r0) z)≤C*3*Mmax:=by
      change (∫z in J,logCornerQ S left north r0 z)+(∫z in J,conformalDot 1 (logCornerP S T left north r0) (logCornerP S T left north r0) z)≤_ at hP
      linarith
    obtain ⟨hi,he⟩:=cornerShift_gradient_sq_mass t (-1) 1 (Real.pi/10) (Real.pi/2) (logCornerP S T left north r0)
      (fun p hp=>(logCornerP_reflected_smoothAt S T left north hr hX hY (by linarith [hp.1.1])
        ⟨by linarith [hp.2.1,Real.pi_pos],by linarith [hp.2.2,Real.pi_pos]⟩).differentiableAt (by simp))
      (by simpa only [sub_eq_add_neg] using iP)
    exact ⟨hi,he.le.trans (by simpa only [sub_eq_add_neg] using hBound.trans (le_max_right _ _))⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
