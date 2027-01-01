/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerSelectedEndpointDensity
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerDensityCurrentNorm
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfAnnulusRangeFlux
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerCurrentBounds

/-! # Uniform actual density and first jet on the selected annular range -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem cornerArc_endpoint_geometry {R a s b:ℝ}
    (_hR:0<R)(_ha:0<a)(hb:b=a/16)(_hs:s∈Icc (5*R/4) (7*R/4))
    {z:E₂}(hz:z∈upperHalfAnnulusRange (s-b) (s+b))(hzsmall:z 1<b)
    (t:ℝ):
    ∃e:ℝ,(e=s∨e= -s) ∧ microscopicEuclidean (z 1,t+z 0)∈
      closedBall (microscopicEuclidean (0,t+e)) (a/2):=by
  have h1:0<z 1:=hz.2
  have hout:s-b<‖z‖:=by
    by_contra! h
    exact hz.1.2 (by simpa [mem_closedBall,dist_zero_right] using h)
  have hin:‖z‖<s+b:=by simpa [mem_ball,dist_zero_right] using hz.1.1
  have h0:=microscopic_coordinate_abs_le z 0
  have hrep:z=microscopicEuclidean (z 0,z 1):=by ext i;fin_cases i<;>rfl
  have hnorm:‖z‖≤|z 0|+z 1:=by
    conv_lhs=>rw [hrep]
    simpa [abs_of_pos h1] using microscopicEuclidean_norm_le ((z 0,z 1):OrbitPlane)
  let e:=if 0≤z 0 then s else -s
  have hdiff:|z 0-e|≤b+z 1:=by
    rw [abs_le]
    by_cases h:0≤z 0
    · have h0':|z 0|=z 0:=abs_of_nonneg h
      rw [h0'] at h0 hnorm
      simp [e,h]
      constructor <;> linarith
    · have h0':|z 0|= -z 0:=abs_of_neg (lt_of_not_ge h)
      rw [h0'] at h0 hnorm
      simp [e,h]
      constructor <;> linarith
  have he:e=s∨e= -s:=by by_cases h:0≤z 0 <;> simp [e,h]
  have hw:microscopicEuclidean (z 1,t+z 0)∈closedBall (microscopicEuclidean (0,t+e)) (a/2):=by
    have Eq:microscopicEuclidean (z 1,t+z 0)-microscopicEuclidean (0,t+e)=
        microscopicEuclidean (z 1,z 0-e):=by
      ext i;fin_cases i
      · change z 1-0=z 1;ring
      · change (t+z 0)-(t+e)=z 0-e;ring
    rw [mem_closedBall,dist_eq_norm,Eq]
    have H:=microscopicEuclidean_norm_le ((z 1,z 0-e):OrbitPlane)
    rw [abs_of_pos h1] at H
    exact H.trans (by linarith)
  exact ⟨e,he,hw⟩

/-- The actual annulus is divided into the two endpoint neighborhoods
and an interior angular band. Every bound is in the same reference gauge. -/
theorem nativeCornerMatchedEdge_selected_annular_density {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax):
    ∃tmin≥2,∃b>0,b≤(Real.pi/64)/4∧∃D≥0,
    ∀(S:Space)(T:GlobalTwist S)(left north upper:Bool)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∃s∈Icc (5*(Real.pi/64)/4) (7*(Real.pi/64)/4),
      let m:=nativeCornerRetainedReference S T left north r0 t
      let u:=logCornerMatchedR S T left north r0 m
      ∀z∈upperHalfAnnulusRange (s-b) (s+b),
        u (logCornerCurrentChart upper t z)≤D∧
        currentNorm (fun i=>orbD i u) (logCornerCurrentChart upper t z)≤D:=by
  let R:=Real.pi/64
  have hR:0<R:=by dsimp [R];positivity
  obtain ⟨t0,ht0,a,ha,ha64,C,hC,H0⟩:=nativeCornerMatchedEdge_selected_endpoint_density hΛ hr hry hrδ hδ hδπ hB hd hMmax
  change a≤R/64 at ha64
  let b:=a/16
  have hb:0<b:=by dsimp [b];positivity
  have hbR:b≤R/4:=by dsimp [b];linarith
  have hbπ:b<Real.pi/4:=by dsimp [R] at hbR;linarith [Real.pi_pos]
  obtain ⟨t1,ht1,R1,hR1,m₁,hm₁,D,hD,_,_,_,H1⟩:=nativeCornerInterior_density_C1_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax hb hbπ
  let tmin:=max t0 t1
  refine ⟨tmin,ht0.trans (le_max_left _ _),b,hb,hbR,max C D,hC.trans (le_max_left _ _),?_⟩
  intro S T left north upper t ht hS hrx htw hNorm
  obtain ⟨s,hs,Hs⟩:=H0 S T left north upper t ((le_max_left _ _).trans ht) hS hrx htw hNorm
  refine ⟨s,hs,?_⟩
  intro m u z hz
  let p:=logCornerCurrentChart upper t z
  have h1:0<z 1:=hz.2
  have hnorm:‖z‖<s+b:=by simpa [mem_ball,dist_zero_right] using hz.1.1
  have hnormR:‖z‖<2*R:=by
    change s∈Icc (5*R/4) (7*R/4) at hs
    linarith [hs.2]
  have h0B:|z 0|<2*R:=(microscopic_coordinate_abs_le z 0).trans_lt hnormR
  have h1B:|z 1|<2*R:=(microscopic_coordinate_abs_le z 1).trans_lt hnormR
  by_cases hzb:z 1<b
  · obtain ⟨e,he,hw⟩:=cornerArc_endpoint_geometry hR ha (show b=a/16 from rfl) hs hz hzb t
    let w:=microscopicEuclidean (z 1,t+z 0)
    have H:=Hs e he w hw
    have hp:cornerNormalOrbit upper (euclideanPlane w)=p:=by
      rw [show w=microscopicEuclidean (z 1,t+z 0) from rfl,microscopicEuclidean_plane,cornerNormalOrbit_apply]
      rfl
    have hval:cornerNormalMatchedDensity S T left north upper r0 m w=u p:=by
      unfold cornerNormalMatchedDensity cornerNormalDensity u logCornerMatchedR
      rw [hp]
    have hder:=cornerNormalMatchedDensity_currentNorm_eq S T left north upper r0 m w
    rw [hp] at hder
    change currentNorm (fun i=>orbD i u) p=‖fderiv ℝ (cornerNormalMatchedDensity S T left north upper r0 m) w‖ at hder
    change |cornerNormalMatchedDensity S T left north upper r0 m w|≤C ∧ _≤C at H
    rw [hval] at H
    exact ⟨((le_abs_self _).trans H.1).trans (le_max_left _ _),
      (hder.trans_le H.2).trans (le_max_left _ _)⟩
  · let c:=microscopicEuclidean (z 0,cornerNormalOffset upper+cornerNormalSign upper*z 1)
    have hc:c∈cornerPackedRect (-1/2) (1/2) b (Real.pi/2-b):=by
      obtain ⟨h01,h02⟩:=abs_lt.mp h0B
      obtain ⟨h11,h12⟩:=abs_lt.mp h1B
      change euclideanPlane c∈Icc (-1/2:ℝ) (1/2)×ˢIcc b (Real.pi/2-b)
      rw [microscopicEuclidean_plane]
      constructor
      · constructor <;> linarith [Real.pi_lt_four,show R=Real.pi/64 from rfl]
      · cases upper <;> simp [cornerNormalOffset,cornerNormalSign] <;> constructor <;>
          linarith [le_of_not_gt hzb,show R=Real.pi/64 from rfl,Real.pi_pos]
    have H:=H1 S T left north t ((le_max_right _ _).trans ht) hS hrx htw hNorm c hc (0:E₂)
      (by rw [mem_closedBall,dist_self];positivity)
    have hp:cornerInteriorCenterEquiv t c 0=p:=by
      rw [cornerInteriorCenterEquiv_apply]
      ext
      · change t+(z 0+0)=t+z 0;ring
      · change cornerNormalOffset upper+cornerNormalSign upper*z 1+0=cornerNormalOffset upper+cornerNormalSign upper*z 1;ring
    have hval:nativeCornerInteriorDensity S T left north r0 t c 0=u p:=by
      unfold nativeCornerInteriorDensity
      rw [Function.comp_apply,hp]
      rfl
    have hder:=nativeCornerInteriorDensity_currentNorm_eq S T left north r0 t c (0:E₂)
    rw [hp] at hder
    change currentNorm (fun i=>orbD i u) p=‖fderiv ℝ (nativeCornerInteriorDensity S T left north r0 t c) 0‖ at hder
    rw [hval] at H
    exact ⟨H.2.1.trans (le_max_right _ _),(hder.trans_le H.2.2).trans (le_max_right _ _)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
