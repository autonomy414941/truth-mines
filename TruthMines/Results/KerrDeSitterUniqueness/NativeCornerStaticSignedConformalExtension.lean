/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitConformalLocalRep
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOddContinuousRepresentative
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOddContinuousRepresentative
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSemilinearInitial
import Mathlib.Tactic

/-! # Genuine signed conformal extension

The actual odd function agrees with each local representative on the
whole signed ball: positive-side equality, true reflection parity,
and the two zero axis values suffice. Thus no choice of an old
conformal axis value is required. Adding the actual logarithmic
coefficient and subtracting the signed regular field defines a new
C¹ extension with the elementary-flat trace. Its normal derivative
and evenness are not asserted. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual signed odd extension and its local continuous
representative coincide even at the axis, by genuine oddness. -/
theorem zeroTraceOddExtension_eqOn_signed_ball {r R:ℝ}(hR:0<R)(hRr:R≤r)
    (t:ℝ)(u v:E₂→ℝ)
    (hv:ContinuousOn v (ball (microscopicEuclidean (t,0)) R))
    (hae:zeroTraceOddExtension r u=ᵐ[volume.restrict (ball (microscopicEuclidean (t,0)) R)]v)
    (he:EqOn u v (ball (microscopicEuclidean (t,0)) R∩nativeCornerStrip 0 r)):
    EqOn (zeroTraceOddExtension r u) v (ball (microscopicEuclidean (t,0)) R):=by
  let c:=microscopicEuclidean (t,0)
  let B:=ball c R
  let w:=zeroTraceOddExtension r u
  let H:=angularReflect 0
  obtain ⟨hOdd,_⟩:=zeroTraceOddExtension_continuous_rep_odd hR t u v hv hae
  have hmap:MapsTo H B B:=by
    intro z hz
    change dist (angularReflect 0 z) c<R
    rw [oddRep_reflection_distance]
    exact hz
  have hmargin(z:E₂)(hz:z∈B):|z 1|<r:=by
    have J:=microscopic_coordinate_abs_le (z-c) 1
    change |z 1-0|≤‖z-c‖ at J
    rw [sub_zero] at J
    exact (J.trans_lt hz).trans_le hRr
  have hPos(z:E₂)(hz:z∈B)(hp:0<z 1):w z=v z:=by
    have J:=hmargin z hz
    rw [abs_of_pos hp] at J
    have hu:z∈nativeCornerStrip 0 r:=⟨hp,J⟩
    exact (zeroTraceOddExtension_positive u hu).trans (he ⟨hz,hu⟩)
  intro z hz
  by_cases hp:0<z 1
  · exact hPos z hz hp
  · by_cases h0:z 1=0
    · have hfix:H z=z:=by
        ext i
        fin_cases i
        · exact (angularReflect_coords 0 z).1
        · change (angularReflect 0 z) 1=z 1
          rw [(angularReflect_coords 0 z).2,h0]
          norm_num
      have Hv:=hOdd z hz
      change v (H z)= -v z at Hv
      have Hw:=zeroTraceOddExtension_reflect r u z
      change w (H z)= -w z at Hw
      rw [hfix] at Hv Hw
      change w z=v z
      linarith
    · have hm:z 1<0:=lt_of_le_of_ne (le_of_not_gt hp) h0
      have hP:0<(H z) 1:=by
        change 0<(angularReflect 0 z) 1
        rw [(angularReflect_coords 0 z).2,mul_zero,zero_sub]
        linarith
      have J:=hPos (H z) (hmap hz) hP
      have Hv:=hOdd z hz
      change v (H z)= -v z at Hv
      have Hw:=zeroTraceOddExtension_reflect r u z
      change w (H z)= -w z at Hw
      rw [Hv,Hw] at J
      exact neg_inj.mp J

/-- A genuine global signed C¹ odd extension from quantitative local
representatives. All derivatives on a local ball are derivatives
of the actual odd function, not merely almost-everywhere derivatives. -/
theorem zeroTraceOddExtension_signed_global_C1 {r R:ℝ}(hR:0<R)(hRr:8*R≤r)
    (u:E₂→ℝ)(C:ℝ≥0)
    (hLocal:∀t:ℝ,
      let c:=microscopicEuclidean (t,0)
      let O:=ball c (3*R/4)∩nativeCornerStrip 0 r
      ∃v:E₂→ℝ,ContDiff ℝ 1 v∧zeroTraceOddExtension r u=ᵐ[volume.restrict (ball c (3*R/4))]v∧
        (∀z∈closedBall c (R/2),|v z|≤(C:ℝ)∧‖fderiv ℝ v z‖≤(C:ℝ))∧
        HolderOnWith C (1/4:ℝ≥0) (fderiv ℝ v) (closedBall c (R/2))∧EqOn u v O):
    let w:=zeroTraceOddExtension r u
    ContDiffOn ℝ 1 w (nativeCornerStrip (-R/2) (R/2))∧
    (∀z:E₂,|z 1|≤R/2→|w z|≤(C:ℝ)∧‖fderiv ℝ w z‖≤(C:ℝ))∧
    (∀t:ℝ,w (microscopicEuclidean (t,0))=0)∧
    (∀t:ℝ,HolderOnWith C (1/4:ℝ≥0) (fderiv ℝ w) (closedBall (microscopicEuclidean (t,0)) (R/2))):=by
  intro w
  let c:=fun t:ℝ=>microscopicEuclidean (t,0)
  have hBall(t:ℝ):
      ∃v:E₂→ℝ,ContDiff ℝ 1 v∧
        EqOn w v (ball (c t) (3*R/4))∧
        (∀z∈closedBall (c t) (R/2),|v z|≤(C:ℝ)∧‖fderiv ℝ v z‖≤(C:ℝ))∧
        HolderOnWith C (1/4:ℝ≥0) (fderiv ℝ v) (closedBall (c t) (R/2)):=by
    obtain ⟨v,hv,hae,hB,hH,he⟩:=hLocal t
    exact ⟨v,hv,zeroTraceOddExtension_eqOn_signed_ball (by positivity) (by linarith) t u v
      hv.continuous.continuousOn hae he,hB,hH⟩
  have hDist(z:E₂):dist z (c (z 0))≤|z 1|:=by
    have E:z-c (z 0)=microscopicEuclidean (0,z 1):=by
      ext i;fin_cases i <;> simp [c,microscopicEuclidean]
    rw [dist_eq_norm,E]
    exact (microscopicEuclidean_norm_le (0,z 1)).trans_eq (by simp)
  have hBallSub(t:ℝ):closedBall (c t) (R/2)⊆ball (c t) (3*R/4):=by
    intro z hz
    change dist z (c t)<3*R/4
    exact (show dist z (c t)≤R/2 from hz).trans_lt (by linarith)
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    have hz':z∈ball (c (z 0)) (3*R/4):=by
      change dist z (c (z 0))<3*R/4
      have J:=abs_lt.mpr ⟨by linarith [hz.1],hz.2⟩
      exact (hDist z).trans_lt (J.trans (by linarith))
    obtain ⟨v,hv,he,_,_⟩:=hBall (z 0)
    exact (hv.contDiffAt.congr_of_eventuallyEq
      (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz'))).contDiffWithinAt
  · intro z hz
    have hz':z∈closedBall (c (z 0)) (R/2):=(hDist z).trans hz
    obtain ⟨v,hv,he,hB,_⟩:=hBall (z 0)
    have E:=he.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hBallSub (z 0) hz'))
    rw [E.eq_of_nhds,E.fderiv_eq]
    exact hB z hz'
  · intro t
    have H:=zeroTraceOddExtension_reflect r u (c t)
    rw [oddRep_reflection_axis_fix] at H
    change w (c t)= -w (c t) at H
    linarith
  · intro t
    obtain ⟨v,hv,he,hB,hH⟩:=hBall t
    apply holder_from_dist
    intro x hx y hy
    rw [(he.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hBallSub t hx))).fderiv_eq,
      (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hBallSub t hy))).fderiv_eq]
    exact hH.dist_le hx hy

/-- New signed conformal field; its value at the old collapsed edge
is defined by the proved trace, not by the original function. -/
def staticCornerSignedConformalExtension (r:ℝ)(v σ h:E₂→ℝ)(upper:Bool)(z:E₂):ℝ:=
  zeroTraceOddExtension r (staticCornerConformalDifference v σ h upper) z+
    staticEdgeGlobalLogDensity v upper z-h z

/-- Exact addition of the three C¹ fields, with the original positive
field and its new continuous trace. The derivative exponent is
downgraded only on the true small balls. -/
theorem staticCornerSignedConformalExtension_C1
    {r R M W L D:ℝ}(hR:0<R)(hRr:8*R≤r)(hR1:16*R≤1)
    (v σ h:E₂→ℝ)(upper:Bool)(C K H:ℝ≥0)
    (hh:ContDiffOn ℝ 1 h (nativeCornerStrip (-(2*r)) (2*r)))
    (hB:∀z:E₂,|z 1|≤2*r→|h z|≤M∧‖fderiv ℝ h z‖≤W)
    (hH:∀t:ℝ,HolderOnWith K (1/3:ℝ≥0) (fderiv ℝ h) (closedBall (microscopicEuclidean (t,0)) (2*r)))
    (hG:ContDiffOn ℝ 1 (staticEdgeGlobalLogDensity v upper) (nativeCornerStrip (-(2*r)) (2*r)))
    (hBG:∀z:E₂,|z 1|≤2*r→|staticEdgeGlobalLogDensity v upper z|≤L∧‖fderiv ℝ (staticEdgeGlobalLogDensity v upper) z‖≤D)
    (haxis:∀t:ℝ,staticEdgeGlobalLogDensity v upper (microscopicEuclidean (t,0))=
      Real.log (cornerInwardDerivative v upper t))
    (hHG:∀t:ℝ,HolderOnWith H (4/5:ℝ≥0) (fderiv ℝ (staticEdgeGlobalLogDensity v upper))
      (closedBall (microscopicEuclidean (t,0)) (2*r)))
    (hw:ContDiffOn ℝ 1 (zeroTraceOddExtension r (staticCornerConformalDifference v σ h upper))
      (nativeCornerStrip (-R/2) (R/2)))
    (hBw:∀z:E₂,|z 1|≤R/2→
      |zeroTraceOddExtension r (staticCornerConformalDifference v σ h upper) z|≤(C:ℝ)∧
      ‖fderiv ℝ (zeroTraceOddExtension r (staticCornerConformalDifference v σ h upper)) z‖≤(C:ℝ))
    (hw0:∀t:ℝ,zeroTraceOddExtension r (staticCornerConformalDifference v σ h upper) (microscopicEuclidean (t,0))=0)
    (hHw:∀t:ℝ,HolderOnWith C (1/4:ℝ≥0)
      (fderiv ℝ (zeroTraceOddExtension r (staticCornerConformalDifference v σ h upper)))
      (closedBall (microscopicEuclidean (t,0)) (R/2))):
    let S:=staticCornerSignedConformalExtension r v σ h upper
    ContDiffOn ℝ 1 S (nativeCornerStrip (-R/2) (R/2))∧
    (∀z:E₂,|z 1|≤R/4→|S z|≤(C:ℝ)+L+M∧‖fderiv ℝ S z‖≤(C:ℝ)+D+W)∧
    (∀t:ℝ,HolderOnWith (C+K+H) (1/4:ℝ≥0) (fderiv ℝ S) (closedBall (microscopicEuclidean (t,0)) (R/4)))∧
    (∀z∈nativeCornerStrip 0 (R/2),S z=σ (polarAffine 0 (cornerNormalOffset upper) upper z))∧
    (∀t:ℝ,S (microscopicEuclidean (t,0))+h (microscopicEuclidean (t,0))=
      Real.log (cornerInwardDerivative v upper t)):=by
  intro S
  let w:=zeroTraceOddExtension r (staticCornerConformalDifference v σ h upper)
  let G:=staticEdgeGlobalLogDensity v upper
  let U:=nativeCornerStrip (-R/2) (R/2)
  let V:=nativeCornerStrip (-(2*r)) (2*r)
  have hUV:U⊆V:=fun z hz=>⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have hV:IsOpen V:=nativeCornerStrip_open _ _
  have hS:ContDiffOn ℝ 1 S U:=(hw.add (hG.mono hUV)).sub (hh.mono hUV)
  have hDiff(z:E₂)(hz:z∈U):fderiv ℝ S z=fderiv ℝ w z+fderiv ℝ G z-fderiv ℝ h z:=by
    have wa:=hw.contDiffAt (hU.mem_nhds hz)
    have Ga:=hG.contDiffAt (hV.mem_nhds (hUV hz))
    have ha:=hh.contDiffAt (hV.mem_nhds (hUV hz))
    exact (((wa.differentiableAt (by simp)).hasFDerivAt.add
      (Ga.differentiableAt (by simp)).hasFDerivAt).sub
      (ha.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hSmall(z:E₂)(hz:|z 1|≤R/4):z∈U:=by
    have J:=abs_le.mp hz
    exact ⟨by linarith [J.1],by linarith [J.2]⟩
  refine ⟨hS,?_,?_,?_,?_⟩
  · intro z hz
    have hzR:|z 1|≤R/2:=by linarith
    have hzr:|z 1|≤2*r:=by linarith
    refine ⟨?_,?_⟩
    · change |w z+G z-h z|≤_
      calc
        _≤|w z+G z|+|h z|:=abs_sub _ _
        _≤_:=by linarith [abs_add_le (w z) (G z),(hBw z hzR).1,(hBG z hzr).1,(hB z hzr).1]
    · rw [hDiff z (hSmall z hz)]
      calc
        _≤‖fderiv ℝ w z+fderiv ℝ G z‖+‖fderiv ℝ h z‖:=norm_sub_le _ _
        _≤_:=by linarith [norm_add_le (fderiv ℝ w z) (fderiv ℝ G z),(hBw z hzR).2,(hBG z hzr).2,(hB z hzr).2]
  · intro t
    let c:=microscopicEuclidean (t,0)
    let B:=closedBall c (R/4)
    have hs(z:E₂)(hz:z∈B):|z 1|≤R/4:=by
      have J:=microscopic_coordinate_abs_le (z-c) 1
      change |z 1-0|≤‖z-c‖ at J
      rw [sub_zero] at J
      exact J.trans hz
    have hsubW:B⊆closedBall c (R/2):=closedBall_subset_closedBall (by linarith)
    have hsubG:B⊆closedBall c (2*r):=closedBall_subset_closedBall (by linarith)
    apply holder_from_dist
    intro x hx y hy
    change x∈B at hx
    change y∈B at hy
    by_cases hxy:x=y
    · subst y;simp
    have hdist:dist x y≤1:=by
      have J:=dist_triangle x c y
      rw [dist_comm c y] at J
      linarith [show dist x c≤R/4 from hx,show dist y c≤R/4 from hy]
    have hd:0<dist x y:=dist_pos.mpr hxy
    have hwB:dist (fderiv ℝ w x) (fderiv ℝ w y)≤(C:ℝ)*(dist x y)^(1/4:ℝ):=by
      have J:=(hHw t).dist_le (hsubW hx) (hsubW hy)
      norm_num at J
      exact J
    have hGB:dist (fderiv ℝ G x) (fderiv ℝ G y)≤(H:ℝ)*(dist x y)^(1/4:ℝ):=by
      have J:=(hHG t).dist_le (hsubG hx) (hsubG hy)
      norm_num at J
      exact J.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hd hdist (by norm_num)) H.coe_nonneg)
    have hhB:dist (fderiv ℝ h x) (fderiv ℝ h y)≤(K:ℝ)*(dist x y)^(1/4:ℝ):=by
      have J:=(hH t).dist_le (hsubG hx) (hsubG hy)
      norm_num at J
      exact J.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hd hdist (by norm_num)) K.coe_nonneg)
    rw [dist_eq_norm,hDiff x (hSmall x (hs x hx)),hDiff y (hSmall y (hs y hy)),
      show (fderiv ℝ w x+fderiv ℝ G x-fderiv ℝ h x)-(fderiv ℝ w y+fderiv ℝ G y-fderiv ℝ h y)=
        (fderiv ℝ w x-fderiv ℝ w y)+(fderiv ℝ G x-fderiv ℝ G y)-(fderiv ℝ h x-fderiv ℝ h y) by abel]
    rw [dist_eq_norm] at hwB hGB hhB
    calc
      _≤‖(fderiv ℝ w x-fderiv ℝ w y)+(fderiv ℝ G x-fderiv ℝ G y)‖+‖fderiv ℝ h x-fderiv ℝ h y‖:=norm_sub_le _ _
      _≤_:=by
        have J:=norm_add_le (fderiv ℝ w x-fderiv ℝ w y) (fderiv ℝ G x-fderiv ℝ G y)
        norm_num
        nlinarith
  · intro z hz
    have hz':z∈nativeCornerStrip 0 r:=⟨hz.1,by linarith [hz.2]⟩
    change w z+G z-h z=_
    rw [show w z=staticCornerConformalDifference v σ h upper z from zeroTraceOddExtension_positive _ hz']
    unfold staticCornerConformalDifference
    ring
  · intro t
    change w (microscopicEuclidean (t,0))+G (microscopicEuclidean (t,0))-h (microscopicEuclidean (t,0))+
      h (microscopicEuclidean (t,0))=_
    have Hw:w (microscopicEuclidean (t,0))=0:=hw0 t
    have HG:G (microscopicEuclidean (t,0))=Real.log (cornerInwardDerivative v upper t):=haxis t
    linarith

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
