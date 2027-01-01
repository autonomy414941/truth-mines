/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerNormalizedWindowUniform
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerRawTwistEnergy
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorLogDensityH1
import Mathlib.Tactic

/-! # The fixed-spin matched corner-window estimates

The already established uniform polar energy provides the actual
normalization ceiling. With that ceiling the common Whitney matching,
both regular square moments, the conformal moments, twist energy and
middle log-density moments hold simultaneously in each translated
corner window. -/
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

/-- All value and gradient moments with the actual common corner scale,
with constants chosen solely from the fixed-spin area-bounded class
and the chosen angular collar. -/
theorem fixedSpin_corner_matched_moments {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃r0>0,∃B≥0,∃tmin≥2,∃N≥0,r0≤δ∧r0≤Real.pi/3∧
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ → T.J=J →
      S.horizonAreaLeft≤A → S.horizonAreaRight≤A →
      r0≤S.μ*Real.pi/2 ∧ (∀north p,p∈relativeAxisCollar north δ →
        |nativeAxisNormalizedTwist S T north p|≤B) ∧
      ∀(left north:Bool)(t:ℝ),tmin≤t →
      let K0:=cornerPackedRect (-1) 1 0 (Real.pi/3)
      let K1:=cornerPackedRect (-1) 1 (Real.pi/10) (Real.pi/2)
      let Kmid:=cornerPackedRect (-1) 1 (Real.pi/10) (Real.pi/3)
      let m:=nativeCornerRetainedReference S T left north r0 t
      let braw:=fun z=>logCornerB S T left north r0 (cornerShiftEquiv t z)
      let Traw:=fun z=>logCornerTwistEnergyPlane S T left north r0 (horizonAffine t 0 false z)
      let f:=cornerNormalizedPull 1 t (fun p=>Real.log (logCornerR S T left north r0 p))
      (IntegrableOn (fun z=>braw z^2) K0 ∧ (∫z in K0,braw z^2)≤N)∧
      (IntegrableOn (fun z=>‖planarGradient braw z‖^2) K0 ∧
        (∫z in K0,‖planarGradient braw z‖^2)≤N)∧
      (IntegrableOn Traw K0 ∧ (∫z in K0,Traw z)≤N)∧
      (IntegrableOn Traw K1 ∧ (∫z in K1,Traw z)≤N)∧
      (IntegrableOn (fun z=>‖planarGradient f z‖^2) Kmid ∧
        (∫z in Kmid,‖planarGradient f z‖^2)≤N)∧
      (IntegrableOn (fun z=>(f z-m)^2) Kmid ∧ (∫z in Kmid,(f z-m)^2)≤N)∧
      ∀upper:Bool,
      let K:=cornerPackedRect (-1) 1 (cornerAnchorLower upper)
        (cornerAnchorLower upper+cornerAnchorWidth upper)
      let q:=cornerNormalizedPull 1 t (cornerRetainedOrbitW S T left north upper r0 B)
      let a:=cornerNormalizedPull 1 t (cornerRetainedOrbitA S T left north upper r0)
      let s:=cornerNormalizedPull 1 t (logCornerSigma S left north r0)
      (IntegrableOn (fun z=>|q z-m|^(3/2:ℝ)) K ∧ (∫z in K,|q z-m|^(3/2:ℝ))≤N)∧
      (IntegrableOn (fun z=>‖planarGradient q z‖^(3/2:ℝ)) K ∧
        (∫z in K,‖planarGradient q z‖^(3/2:ℝ))≤N)∧
      (IntegrableOn (fun z=>(a z-m/2)^2) K ∧ (∫z in K,(a z-m/2)^2)≤N)∧
      (IntegrableOn (fun z=>‖planarGradient a z‖^2) K ∧ (∫z in K,‖planarGradient a z‖^2)≤N)∧
      (IntegrableOn (fun z=>|s z-m/2|^(3/2:ℝ)) K ∧ (∫z in K,|s z-m/2|^(3/2:ℝ))≤N)∧
      (IntegrableOn (fun z=>‖planarGradient s z‖^(3/2:ℝ)) K ∧
        (∫z in K,‖planarGradient s z‖^(3/2:ℝ))≤N)∧
      Real.exp m≤N:=by
  obtain ⟨r0,hr,B,hB,Mmax,hMmax,hrδ',hry,H⟩:=
    fixedSpin_polarNormalization_uniform (A:=A) hΛ hJ hδ hδ'
  have hrδ:r0≤δ:=by linarith
  have hry':r0≤Real.pi/2:=by linarith [Real.pi_pos]
  have hδπ:δ<Real.pi:=by linarith [Real.pi_pos]
  have hd:0<r0/4:=by positivity
  have hMM:0≤Mmax:=by linarith
  obtain ⟨t0,ht0,N0,hN0,H0⟩:=nativeCorner_normalized_window_uniform hΛ hr hry' hrδ hδ hδπ hB hd hMM
  obtain ⟨t1,_ht1,N1,hN1,H1⟩:=nativeCorner_raw_rectangle_twist_energy_bound hr hry' hrδ
    hδ hδπ hB hd hMM (show (-1:ℝ)≤1 by norm_num)
  obtain ⟨t2,_ht2,N2,hN2,H2⟩:=nativeCorner_interior_logDensity_H1_bound
    (show (-1:ℝ)<1 by norm_num)
    (show 0<Real.pi/10 by positivity)
    (show Real.pi/10<Real.pi/3 by linarith [Real.pi_pos])
    (show Real.pi/3<Real.pi/2 by linarith [Real.pi_pos])
    (show (-1:ℝ)≤ -(Real.pi/512) by linarith [Real.pi_lt_four])
    (show Real.pi/512≤(1:ℝ) by linarith [Real.pi_lt_four])
    (show Real.pi/10≤Real.pi/8-Real.pi/512 by linarith [Real.pi_pos])
    (show Real.pi/8+Real.pi/512≤Real.pi/3 by linarith [Real.pi_pos])
  let tmin:=max t0 (max t1 t2)
  let N:=N0+N1+N2
  have h0:N0≤N:=by dsimp [N]; linarith
  have h1:N1≤N:=by dsimp [N]; linarith
  have h2:N2≤N:=by dsimp [N]; linarith
  refine ⟨r0,hr,B,hB,tmin,ht0.trans (le_max_left _ _),N,by dsimp [N]; positivity,hrδ,hry,?_⟩
  intro S T hS hT hLe hRi
  obtain ⟨hrx,hb,_,hM⟩:=H S T hS hT hLe hRi
  refine ⟨hrx,hb,?_⟩
  intro left north t ht
  have ht0':t0≤t:=(le_max_left _ _).trans ht
  have ht1':t1≤t:=(le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have ht2':t2≤t:=(le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have Ht:=H1 S T left north t ht1' hrx hb hM
  have Hf:=H2 S T left north r0 t hr hrx hry' ht2'
  refine ⟨⟨Ht.1.1,Ht.1.2.trans h1⟩,⟨Ht.2.1.1,Ht.2.1.2.trans h1⟩,
    ⟨Ht.2.2.1.1,Ht.2.2.1.2.trans h1⟩,⟨Ht.2.2.2.1,Ht.2.2.2.2.trans h1⟩,
    ⟨Hf.1,Hf.2.1.trans h2⟩,⟨Hf.2.2.1,Hf.2.2.2.trans h2⟩,?_⟩
  intro upper
  obtain ⟨hQ,hDQ,hA,hDA,hSg,hDS,hExp⟩:=H0 S T left north upper t ht0' hS hrx hb hM
  exact ⟨⟨hQ.1,hQ.2.trans h0⟩,⟨hDQ.1,hDQ.2.trans h0⟩,⟨hA.1,hA.2.trans h0⟩,
    ⟨hDA.1,hDA.2.trans h0⟩,⟨hSg.1,hSg.2.trans h0⟩,⟨hDS.1,hDS.2.trans h0⟩,hExp.trans h0⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
