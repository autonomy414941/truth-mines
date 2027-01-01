/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticGlobalDensity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticGlobalDensity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOddBoundaryDensityLocal
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSemilinearInitial
import Mathlib.Tactic

/-! # Gluing the signed local regular-field representatives

Given common local radii and explicit bounds for the actual
normal-first representatives, their values agree at the axis
by the positive-side identity and limits from the open positive
half-plane. Thus a single new signed time-normal field is C¹
on a fixed strip. All local derivative estimates transfer
through the genuine affine isometry. No quantitative existence
of the input family or value of the original field on the axis
is hypothesized implicitly. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- New signed time-normal field. Only the new representatives supply
values at the collapsed edge. -/
def staticSignedRegularGlobal (h:OrbitPlane→ℝ)(f:ℝ→E₂→ℝ)(z:E₂):ℝ:=
  if z 1=0 then f (z 0) (microscopicEuclidean (0,0)) else h (z 0,|z 1|)

private theorem signedRegular_axis_agreement {ρ:ℝ}(hρ:0<ρ)
    (h:OrbitPlane→ℝ)(f:ℝ→E₂→ℝ)
    (hC:∀t,ContDiffOn ℝ 1 (f t) (ball (0:E₂) ρ))
    (hpos:∀t z,z∈ball (0:E₂) ρ→0<z 0→f t z=h (t+z 1,z 0))
    (t s:ℝ)(hs:|s|<ρ):
    f (t+s) (microscopicEuclidean (0,0))=f t (microscopicEuclidean (0,s)):=by
  let p:=fun d:ℝ=>microscopicEuclidean (d,s)
  let q:=fun d:ℝ=>microscopicEuclidean (d,0)
  have hp:Continuous p:=microscopicEuclidean_smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hq:Continuous q:=microscopicEuclidean_smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hp0:p 0∈ball (0:E₂) ρ:=by
    apply mem_ball_zero_iff.mpr
    exact (microscopicEuclidean_norm_le (0,s)).trans_lt (by simpa using hs)
  have hq0:q 0∈ball (0:E₂) ρ:=by
    apply mem_ball_zero_iff.mpr
    exact (microscopicEuclidean_norm_le (0,0)).trans_lt (by simpa using hρ)
  have Lp:Tendsto p (𝓝[>] (0:ℝ)) (𝓝 (p 0)):=hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have Lq:Tendsto q (𝓝[>] (0:ℝ)) (𝓝 (q 0)):=hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have L1:Tendsto (f t∘p) (𝓝[>] (0:ℝ)) (𝓝 (f t (p 0))):=
    ((hC t).continuousOn.continuousAt (isOpen_ball.mem_nhds hp0)).tendsto.comp Lp
  have L2:Tendsto (f (t+s)∘q) (𝓝[>] (0:ℝ)) (𝓝 (f (t+s) (q 0))):=
    ((hC (t+s)).continuousOn.continuousAt (isOpen_ball.mem_nhds hq0)).tendsto.comp Lq
  have he:f (t+s)∘q=ᶠ[𝓝[>] (0:ℝ)]f t∘p:=by
    filter_upwards [Lp.eventually (isOpen_ball.mem_nhds hp0),Lq.eventually (isOpen_ball.mem_nhds hq0),
      (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ))] with d hdP hdQ hd
    have E1:=hpos t (p d) hdP (show 0<(p d) 0 from hd)
    have E2:=hpos (t+s) (q d) hdQ (show 0<(q d) 0 from hd)
    change f (t+s) (q d)=f t (p d)
    rw [E1,E2]
    change h (t+s+0,d)=h (t+s,d)
    rw [add_zero]
  exact tendsto_nhds_unique (L2.congr' he) L1

/-- Genuine globalization of signed representatives with common local
bounds. The new field's axis values come only from its local representatives. -/
theorem staticSignedRegularGlobal_C1_of_uniform_local
    {ρ S W:ℝ}(hρ:0<ρ)(h:OrbitPlane→ℝ)(f:ℝ→E₂→ℝ)(K:ℝ≥0)
    (hLocal:∀t:ℝ,
      ContDiffOn ℝ 1 (f t) (ball (0:E₂) ρ)∧
      (∀z∈closedBall (0:E₂) (ρ/2),|f t z|≤S∧‖fderiv ℝ (f t) z‖≤W)∧
      HolderOnWith K (1/3:ℝ≥0) (fderiv ℝ (f t)) (closedBall (0:E₂) (ρ/2))∧
      (∀z∈ball (0:E₂) ρ,0<z 0→f t z=h (t+z 1,z 0))∧
      (∀d s:ℝ,microscopicEuclidean (d,s)∈ball (0:E₂) ρ→
        f t (microscopicEuclidean (-d,s))=f t (microscopicEuclidean (d,s)))∧
      (∀s:ℝ,|s|<ρ→partialDeriv 0 (f t) (microscopicEuclidean (0,s))=0)):
    let g:=staticSignedRegularGlobal h f
    (∀t:ℝ,EqOn g (fun z=>f t (microscopicEuclidean (z 1,z 0-t)))
      (ball (microscopicEuclidean (t,0)) ρ))∧
    ContDiffOn ℝ 1 g (nativeCornerStrip (-ρ/4) (ρ/4))∧
    (∀z:E₂,|z 1|≤ρ/4→|g z|≤S∧‖fderiv ℝ g z‖≤W)∧
    (∀t:ℝ,partialDeriv 1 g (microscopicEuclidean (t,0))=0)∧
    (∀t:ℝ,HolderOnWith K (1/3:ℝ≥0) (fderiv ℝ g) (closedBall (microscopicEuclidean (t,0)) (ρ/4)))∧
    (∀z:E₂,0<z 1→g z=h (z 0,z 1)):=by
  let g:=staticSignedRegularGlobal h f
  let o:=fun t=>microscopicEuclidean (t,0)
  let L:=densityRecenterLinear
  have hL:‖L‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z;rw [one_mul,densityRecenterLinear_norm]
  have hMap(t:ℝ)(z:E₂):‖densityRecenter t z‖=dist z (o t):=by
    rw [←dist_zero_right,←densityRecenter_zero t,densityRecenter_dist]
  have hCoord(t:ℝ)(z:E₂):densityRecenter t z=microscopicEuclidean (z 1,z 0-t):=by
    ext i
    fin_cases i
    · exact (densityRecenter_coords t z).1
    · exact (densityRecenter_coords t z).2
  have hEq(t:ℝ):EqOn g (f t∘densityRecenter t) (ball (o t) ρ):=by
    intro z hz
    have hN:densityRecenter t z∈ball (0:E₂) ρ:=by
      apply mem_ball_zero_iff.mpr
      rw [hMap]
      exact hz
    rw [Function.comp_apply,hCoord] at *
    change (if z 1=0 then f (z 0) (microscopicEuclidean (0,0)) else h (z 0,|z 1|))=
      f t (microscopicEuclidean (z 1,z 0-t))
    by_cases hd:0<z 1
    · rw [ite_eq_right hd.ne',abs_of_pos hd]
      have J:=(hLocal t).2.2.2.1 _ hN hd
      change f t (microscopicEuclidean (z 1,z 0-t))=h (t+(z 0-t),z 1) at J
      rw [show t+(z 0-t)=z 0 by ring] at J
      exact J.symm
    · by_cases hd0:z 1=0
      · rw [hd0] at hN
        rw [ite_eq_left hd0,hd0]
        have hnorm:=microscopic_coordinate_abs_le (microscopicEuclidean (0,z 0-t)) 1
        have hs:|z 0-t|<ρ:=hnorm.trans_lt (mem_ball_zero_iff.mp hN)
        have J:=signedRegular_axis_agreement hρ h f (fun t=>(hLocal t).1)
          (fun t=>(hLocal t).2.2.2.1) t (z 0-t) hs
        rwa [show t+(z 0-t)=z 0 by ring] at J
      · have hd':z 1<0:=lt_of_le_of_ne (le_of_not_gt hd) hd0
        have hN':microscopicEuclidean (-z 1,z 0-t)∈ball (0:E₂) ρ:=
          reflectedFlatDisk_flip hN
        have J:=(hLocal t).2.2.2.1 _ hN' (show 0< -z 1 by linarith)
        change f t (microscopicEuclidean (-z 1,z 0-t))=h (t+(z 0-t),-z 1) at J
        rw [show t+(z 0-t)=z 0 by ring] at J
        rw [ite_eq_right hd0,abs_of_neg hd',←(hLocal t).2.2.2.2.1 _ _ hN,J]
  have hCAt(t:ℝ)(z:E₂)(hz:z∈ball (o t) ρ):ContDiffAt ℝ 1 g z:=by
    have J:densityRecenter t z∈ball (0:E₂) ρ:=by
      change dist (densityRecenter t z) 0<ρ
      rw [dist_zero_right,hMap];exact hz
    have E:g=ᶠ[𝓝 z]f t∘densityRecenter t:=(hEq t).eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    exact (((hLocal t).1.contDiffAt (isOpen_ball.mem_nhds J)).comp z
      ((densityRecenter_contDiff t).contDiffAt.of_le (by simp))).congr_of_eventuallyEq E
  have hD(t:ℝ)(z:E₂)(hz:z∈ball (o t) ρ):
      fderiv ℝ g z=(fderiv ℝ (f t) (densityRecenter t z)).comp L:=by
    have J:densityRecenter t z∈ball (0:E₂) ρ:=by
      change dist (densityRecenter t z) 0<ρ
      rw [dist_zero_right,hMap];exact hz
    have E:g=ᶠ[𝓝 z]f t∘densityRecenter t:=(hEq t).eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    rw [E.fderiv_eq]
    exact (((hLocal t).1.contDiffAt (isOpen_ball.mem_nhds J)).differentiableAt one_ne_zero).hasFDerivAt.comp z
      (densityRecenter_deriv t z) |>.fderiv
  have hDist(z:E₂):dist z (o (z 0))=|z 1|:=by
    rw [←hMap,hCoord,sub_self]
    have J:‖microscopicEuclidean (z 1,0)‖^2=|z 1|^2:=by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      simp [microscopicEuclidean,Real.norm_eq_abs]
    nlinarith [norm_nonneg (microscopicEuclidean (z 1,0)),abs_nonneg (z 1)]
  have hSmall(t:ℝ)(z:E₂)(hz:z∈closedBall (o t) (ρ/4)):
      z∈ball (o t) ρ∧densityRecenter t z∈closedBall (0:E₂) (ρ/2):=by
    have J:dist z (o t)≤ρ/4:=hz
    refine ⟨by change dist z (o t)<ρ;linarith,?_⟩
    change dist (densityRecenter t z) 0≤ρ/2
    rw [dist_zero_right,hMap];linarith
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro t z hz
    simpa only [Function.comp_apply,hCoord] using hEq t hz
  · intro z hz
    change (-ρ)/4<z 1∧z 1<ρ/4 at hz
    have J:|z 1|<ρ/4:=abs_lt.mpr ⟨by linarith [hz.1],hz.2⟩
    exact (hCAt (z 0) z (by change dist z (o (z 0))<ρ;rw [hDist];linarith)).contDiffWithinAt
  · intro z hz
    have J:z∈closedBall (o (z 0)) (ρ/4):=by change dist z (o (z 0))≤ρ/4;rw [hDist];exact hz
    obtain ⟨hV,hP⟩:=hSmall (z 0) z J
    have H:=(hLocal (z 0)).2.1 _ hP
    change |g z|≤S∧‖fderiv ℝ g z‖≤W
    rw [hEq (z 0) hV,hD (z 0) z hV]
    exact ⟨H.1,(ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hL).trans H.2)⟩
  · intro t
    have ht:o t∈ball (o t) ρ:=mem_ball_self hρ
    have h0:densityRecenter t (o t)=microscopicEuclidean (0,0):=by
      rw [densityRecenter_zero];ext i;fin_cases i <;> rfl
    change fderiv ℝ g (o t) (stdBasis 1)=0
    rw [hD t _ ht,ContinuousLinearMap.comp_apply,h0]
    have E:L (stdBasis 1)=stdBasis 0:=by ext i;fin_cases i <;> simp [L,densityRecenterLinear,stdBasis,microscopicEuclidean]
    rw [E]
    exact (hLocal t).2.2.2.2.2 0 (by simpa using hρ)
  · intro t
    apply holder_from_dist
    intro x hx y hy
    obtain ⟨hVx,hPx⟩:=hSmall t x hx
    obtain ⟨hVy,hPy⟩:=hSmall t y hy
    have H:=(hLocal t).2.2.1.dist_le hPx hPy
    rw [densityRecenter_dist,dist_eq_norm] at H
    rw [dist_eq_norm,hD t x hVx,hD t y hVy,
      show ((fderiv ℝ (f t) (densityRecenter t x)).comp L)-
        ((fderiv ℝ (f t) (densityRecenter t y)).comp L)=
        (fderiv ℝ (f t) (densityRecenter t x)-fderiv ℝ (f t) (densityRecenter t y)).comp L by ext w;rfl]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hL).trans H)
  · intro z hz
    change (if z 1=0 then f (z 0) (microscopicEuclidean (0,0)) else h (z 0,|z 1|))=_
    rw [ite_eq_right hz.ne',abs_of_pos hz]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
