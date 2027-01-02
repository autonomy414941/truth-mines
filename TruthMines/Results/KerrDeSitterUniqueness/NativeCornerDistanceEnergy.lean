/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerHalfPlaneWindowCoefficients
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerHalfPlaneSmallEnergy
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSecondBlowupSelectedMass
import Mathlib.Tactic

/-! # Actual corner distance-to-edge energy estimate (5.4)

The selected positive energy disk contradicts the true small source
mass. At the axial edge only the regular lapse and twist mass are
used; the small logarithmic drift transfers the lower bound.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Function Filter
open scoped ContDiff ENNReal NNReal Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem corner_center_ball_geometry (S:Space)(left north:Bool){r0 t θ:ℝ}
    (hr:0<r0)(hrx:r0≤S.μ*Real.pi/2)(hry:r0≤Real.pi/2)(ht:2≤t)
    (hθ:θ∈Ioo 0 (Real.pi/2)):
    let D:=cornerAngularDistance θ
    let x:=microscopicEuclidean (t,θ)
    let K:=cornerPackedRect (t-1/2) (t+1/2) 0 (Real.pi/2)
    0<D∧D≤1∧∀z∈ball x (D/8),
      z∈K∧z∈logCornerDifferenceDomain S left north r0∧
      (0<z 0∧0<z 1∧z 1<Real.pi/2)∧D/8≤cornerAngularDistance (z 1):=by
  let D:=cornerAngularDistance θ
  let x:=microscopicEuclidean (t,θ)
  let K:=cornerPackedRect (t-1/2) (t+1/2) 0 (Real.pi/2)
  have hD:0<D:=lt_min hθ.1 (sub_pos.mpr hθ.2)
  have hD0:D≤θ:=min_le_left _ _
  have hD1:D≤Real.pi/2-θ:=min_le_right _ _
  have hD2:D≤1:=by linarith [Real.pi_lt_four]
  refine ⟨hD,hD2,?_⟩
  intro z hz
  have hdist:‖z-x‖<D/8:=by simpa [mem_ball,dist_eq_norm] using hz
  have hcoord(i:Fin 2):|(z-x) i|≤‖z-x‖:=by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z-x) i
  have ht0:|z 0-t|<D/8:=(hcoord 0).trans_lt hdist
  have hθ0:|z 1-θ|<D/8:=(hcoord 1).trans_lt hdist
  have hxt:=abs_lt.mp ht0
  have hxθ:=abs_lt.mp hθ0
  have htime:0<z 0:=by linarith [hxt.1]
  have hangle: z 1∈Ioo 0 (Real.pi/2):=⟨by linarith [hxθ.1],by linarith [hxθ.2]⟩
  have hDom:z∈logCornerDifferenceDomain S left north r0:=by
    change logCornerMap S.μ left north r0 (euclideanPlane z)∈Exterior
    exact logCornerMap_interior S.μ_pos hr (by linarith [mul_pos S.μ_pos Real.pi_pos])
      (by linarith [Real.pi_pos]) left north htime.le hangle
  refine ⟨⟨⟨by linarith [hxt.1],by linarith [hxt.2]⟩,⟨hangle.1.le,hangle.2.le⟩⟩,
    hDom,⟨htime,hangle.1,hangle.2⟩,?_⟩
  exact le_min (by linarith [hxθ.1]) (by linarith [hxθ.2])

/-- The regular lapse and actual twist control the hyperbolic energy
up to twice the squared true logarithmic density gradient. -/
theorem nativeCorner_energy_le_regular_plus_logDensity (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0){z:E₂}(hz:z∈logCornerDifferenceDomain S left north r0):
    let a:=logCornerA S left north r0∘euclideanPlane
    let p:=logCornerP S T left north r0∘euclideanPlane
    let Y:=logCornerActualY S T left north r0∘euclideanPlane
    let f:=(fun w:OrbitPlane=>Real.log (logCornerR S T left north r0 w))∘euclideanPlane
    let V:=logCornerTwistEnergyPlane S T left north r0
    hyperbolicEnergy p Y z≤2*(gradSq a z+V z)+2*gradSq f z:=by
  let a:=logCornerA S left north r0∘euclideanPlane
  let p:=logCornerP S T left north r0∘euclideanPlane
  let Y:=logCornerActualY S T left north r0∘euclideanPlane
  let f:=(fun w:OrbitPlane=>Real.log (logCornerR S T left north r0 w))∘euclideanPlane
  let V:=logCornerTwistEnergyPlane S T left north r0
  have H:=nativeLogCorner_halfPlane_system S T left north hr hz
  have hEq:planarGradient a z+planarGradient p z=planarGradient f z:=H.2.2.2.2.2.2
  have hP(i:Fin 2):partialDeriv i p z=partialDeriv i f z-partialDeriv i a z:=by
    have h:=congrArg (fun v:E₂=>v i) hEq
    change partialDeriv i a z+partialDeriv i p z=partialDeriv i f z at h
    linarith
  have hG:gradSq p z≤2*gradSq a z+2*gradSq f z:=by
    simp only [gradSq,Fin.sum_univ_two,hP]
    nlinarith [sq_nonneg (partialDeriv 0 f z+partialDeriv 0 a z),
      sq_nonneg (partialDeriv 1 f z+partialDeriv 1 a z)]
  have hT:(∑i:Fin 2,(hyperbolicZ p Y i z)^2)=V z:=H.2.2.1
  change hyperbolicEnergy p Y z≤2*(gradSq a z+V z)+2*gradSq f z
  rw [hyperbolicEnergy,hT]
  linarith [logCornerTwistEnergyPlane_nonneg S T left north r0 z]

/-- Uniform distance-weighted hyperbolic energy at every actual
positive angular point of a late corner window. All local moments and
small energy premises are supplied by the preceding verified estimates. -/
theorem nativeCorner_halfPlane_distance_energy_bound {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(left north:Bool):
    ∃tmin≥2,∃K≥0,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∀θ∈Ioo 0 (Real.pi/2),
      let p:=logCornerP S T left north r0∘euclideanPlane
      let Y:=logCornerActualY S T left north r0∘euclideanPlane
      cornerAngularDistance θ*Real.sqrt (hyperbolicEnergy p Y (microscopicEuclidean (t,θ)))≤K:=by
  obtain ⟨t0,ht0,C,hC,N,hN,H⟩:=nativeCorner_halfPlane_window_coefficients hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  obtain ⟨a,ha,ha1,e,he,G⟩:=secondBlowup_selected_positive_mass hN
  obtain ⟨t1,ht1,η,hη,b,hb,F⟩:=nativeCorner_halfPlane_small_energy_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax (ε:=e/8) (by positivity) left north
  let s:=Real.sqrt (e/(8*Real.pi))
  have hs:0<s:=Real.sqrt_pos.2 (by positivity)
  let L:=16+C+1/b+C/s+1
  have hbN:0≤1/b:=by positivity
  have hsN:0≤C/s:=by positivity
  have hL:16≤L:=by dsimp [L];linarith
  have hLp:0<L:=by linarith
  have hLC:C≤L:=by dsimp [L];linarith
  have hLb:1/b≤L:=by dsimp [L];linarith
  have hLs:C/s≤L:=by dsimp [L];linarith
  have hrad:1/L≤b:=(div_le_iff₀ hLp).2 (by
    have H0:1≤L*b:=(div_le_iff₀ hb).1 hLb
    simpa [mul_comm] using H0)
  have hmass:Real.pi*(C/L)^2≤e/8:=by
    have hratio:C/L≤s:=(div_le_iff₀ hLp).2 (by
      have H0:C≤L*s:=(div_le_iff₀ hs).1 hLs
      simpa [mul_comm] using H0)
    calc
      _≤Real.pi*s^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) Real.pi_pos.le
      _=e/8:=by dsimp [s];rw [Real.sq_sqrt (by positivity)];field_simp [Real.pi_ne_zero]
  let tmin:=max t0 (t1+1)
  refine ⟨tmin,ht0.trans (le_max_left _ _),8*L,by positivity,?_⟩
  intro S T t ht hS hrx htw hM θ hθ
  let p:=logCornerP S T left north r0∘euclideanPlane
  let Y:=logCornerActualY S T left north r0∘euclideanPlane
  let f:=(fun w:OrbitPlane=>Real.log (logCornerR S T left north r0 w))∘euclideanPlane
  let A:=logCornerA S left north r0∘euclideanPlane
  let V:=fun z:E₂=>logCornerQ S left north r0 (euclideanPlane z)/2
  let U:=logCornerDifferenceDomain S left north r0
  let K:=cornerPackedRect (t-1/2) (t+1/2) 0 (Real.pi/2)
  let x:=microscopicEuclidean (t,θ)
  let D:=cornerAngularDistance θ
  let R:=D/8
  have ht0':2≤t:=ht0.trans ((le_max_left _ _).trans ht)
  obtain ⟨hD,hD1,hgeom⟩:=corner_center_ball_geometry S left north hr hrx hry ht0' hθ
  have hR:0<R:=by dsimp [R];positivity
  have hR1:R≤1:=by dsimp [R];linarith
  have hsub:ball x R⊆U:=fun z hz=>(hgeom z hz).2.1
  have hsmooth:=nativeLogCorner_halfPlane_fields_smooth S T left north hr
  obtain ⟨hCoeff,hVI,hVN⟩:=H S T t ((le_max_left _ _).trans ht) hS hrx htw hM
  change D*Real.sqrt (hyperbolicEnergy p Y x)≤8*L
  by_contra! hbad
  have hlarge:L<R*Real.sqrt (hyperbolicEnergy p Y x):=by
    change 8*L<D*Real.sqrt (hyperbolicEnergy p Y x) at hbad
    dsimp [R];linarith
  have hDrift:∀z∈ball x R,R*Real.sqrt (gradSq f z)≤C:=by
    intro z hz
    have HZ:=hgeom z hz
    have hd:=hCoeff z HZ.1 ⟨HZ.2.2.1.2.1,HZ.2.2.1.2.2⟩
    exact (mul_le_mul_of_nonneg_right HZ.2.2.2 (Real.sqrt_nonneg _)).trans hd
  have hEq:∀z∈ball x R,
      (Δ p) z=halfPlanePSource p Y (fun z i=>partialDeriv i f z) V z∧
      (Δ Y) z=halfPlaneYSource p Y (fun z i=>partialDeriv i f z) z:=by
    intro z hz
    have HZ:=nativeLogCorner_halfPlane_system S T left north hr (hsub hz)
    exact ⟨HZ.1,HZ.2.1⟩
  have hKB:ball x R⊆K:=fun z hz=>(hgeom z hz).1
  obtain ⟨y,hy,r,hr',hrL,h8r,hEI,hEM,hFI,hFM⟩:=G p Y f V U x R C L
    (logCornerDifferenceDomain_open S left north r0)
    hsmooth.1 hsmooth.2.1 hsmooth.2.2.2.1 hsmooth.2.2.2.2.1.continuousOn hsub
    hR hR1 hC hL hLC hDrift hEq (hVI.mono_set hKB)
    ((setIntegral_mono_set hVI (Eventually.of_forall fun _=>pow_nonneg (abs_nonneg _) _) hKB.eventuallySubset).trans hVN) hlarge
  let J:=ball y (r*a)
  have hJ: J⊆ball x R:=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by nlinarith [mul_le_mul_of_nonneg_left ha1 hr'.le]))).trans h8r
  have hJy: J⊆ball (microscopicEuclidean (y 0,y 1)) b:=by
    rw [←euclideanPlane_apply,microscopicEuclidean_leftInv]
    have hrb:r≤b:=hrL.trans ((div_le_div_of_nonneg_right hR1 hLp.le).trans hrad)
    exact ball_subset_ball ((mul_le_of_le_one_right hr'.le ha1).trans hrb)
  have hzy:=hgeom y hy
  have hty:t1≤y 0:=by
    have ht' : t1+1≤t:=(le_max_right _ _).trans ht
    have hzK:=hzy.1.1.1
    linarith
  have Hsmall:=F S T (y 0) hty hS hrx htw hM (y 1) ⟨hzy.2.2.1.2.1,hzy.2.2.1.2.2⟩
    J measurableSet_ball hJy (hJ.trans hsub) (fun z hz=>(hgeom z (hJ hz)).2.2.1)
  by_cases hηy:y 1≤η
  · obtain ⟨hAI,hAM⟩:=Hsmall.1 hηy
    have hpt:∀z∈J,hyperbolicEnergy p Y z≤2*(gradSq A z+logCornerTwistEnergyPlane S T left north r0 z)+2*gradSq f z:=
      fun z hz=>nativeCorner_energy_le_regular_plus_logDensity S T left north hr (hsub (hJ hz))
    have hsum:IntegrableOn (fun z=>2*(gradSq A z+logCornerTwistEnergyPlane S T left north r0 z)+2*gradSq f z) J:=
      (hAI.const_mul 2).add (hFI.const_mul 2)
    have HH:=setIntegral_mono_on hEI hsum measurableSet_ball hpt
    rw [integral_add (hAI.const_mul 2) (hFI.const_mul 2),integral_const_mul,integral_const_mul] at HH
    linarith [hFM.trans hmass]
  · have HH:=(Hsmall.2 (lt_of_not_ge hηy)).2
    linarith

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
