/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEdgeNormalComparison
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEdgeSmallSourceExponential
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedDensityGradient
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedEdgeEndpointSource

/-! # Actual density bounds at a pair of selected endpoints of the arc -/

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

/-- The selected endpoints have bounded matched density and first jet,
with a common positive observation radius before the solution is chosen. -/
theorem nativeCornerMatchedEdge_selected_endpoint_density {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax):
    ∃tmin≥2,∃a>0,a≤(Real.pi/64)/64∧∃C≥0,
      ∀(S:Space)(T:GlobalTwist S)(left north upper:Bool)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∃s∈Icc (5*(Real.pi/64)/4) (7*(Real.pi/64)/4),
      ∀e:ℝ,e=s∨e= -s→
      let m:=nativeCornerRetainedReference S T left north r0 t
      let u:=cornerNormalMatchedDensity S T left north upper r0 m
      ∀z∈closedBall (microscopicEuclidean (0,t+e)) (a/2), |u z|≤C∧‖fderiv ℝ u z‖≤C:=by
  let R:=Real.pi/64
  have hR:0<R:=by dsimp [R];positivity
  let ε:=surfaceMass/(2*8)
  have hε:0<ε:=div_pos surfaceMass_pos (by norm_num)
  obtain ⟨t0,ht0,h,hh,hhR,H0⟩:=nativeCornerMatchedEdge_select_endpoint_small_mass hΛ hr hry hrδ hδ hδπ hB hd hMmax hε
  change h≤R/32 at hhR
  let r:=2*h
  have hr':0<r:=by dsimp [r];positivity
  have hrsmall:r≤R/8:=by dsimp [r];linarith
  obtain ⟨t1,ht1,N,hN,H1⟩:=nativeCornerMatchedEdge_small_source_exponential hΛ hr hry hrδ hδ hδπ hB hd hMmax
    hr' hrsmall (k:=8) (by norm_num)
  obtain ⟨t2,ht2,a,ha,ha8,L,hL,D,hD,H2⟩:=nativeCornerMatchedEdge_normal_comparison_of_lp hΛ hr hry hrδ hδ hδπ hB hd hMmax
    hr' hrsmall hN (pExp:=4) (by norm_num)
  have haR:a≤R/64:=by linarith
  obtain ⟨G,hG,HG⟩:=nativeCornerMatched_normal_density_gradient_bound (h:=4*a) (by positivity) hD hN
  let tmin:=max t0 (max t1 t2)
  refine ⟨tmin,ht0.trans (le_max_left _ _),a,ha,haR,max D G,hD.trans (le_max_left _ _),?_⟩
  intro S T left north upper t ht hS hrx hb hM
  obtain ⟨s,hs,Hp,Hm⟩:=H0 S T left north upper t ((le_max_left _ _).trans ht) hS hrx hb hM
  refine ⟨s,hs,?_⟩
  intro e he m u
  let q:=nativeCornerMatchedEdgeQ S T left north upper r0 B t
  let Q:=cornerMatchedEdgePull upper t (logCornerQ S left north r0)
  let V:=cornerNormalPotential S left north upper r0
  let c:=microscopicEuclidean (0,t+e)
  have hsabs:|s|≤2*R:=by
    change s∈Icc (5*R/4) (7*R/4) at hs
    rw [abs_of_nonneg (by linarith [hs.1])]
    linarith [hs.2]
  have heR:|e|≤2*R:=by
    rcases he with rfl|rfl
    · exact hsabs
    · simpa only [abs_neg] using hsabs
  have hmass:(∫z in ball (microscopicEuclidean (e,0)) (2*r),-Δ q z)≤ε:=by
    rw [show 2*r=4*h by dsimp [r];ring]
    rcases he with rfl|rfl
    · exact Hp.2
    · exact Hm.2
  have hExp:=H1 S T left north upper t ((le_max_left _ _).trans ((le_max_right _ _).trans ht)) hS hrx hb hM e heR hmass
  have hQmom:IntegrableOn (fun z=>|Q z|^(4:ℝ)) (ball (microscopicEuclidean (e,0)) r)∧
      (∫z in ball (microscopicEuclidean (e,0)) r,|Q z|^(4:ℝ))≤N:=by
    simpa only [show (8:ℝ)/2=4 by norm_num] using hExp.2.2
  have hComp:=H2 S T left north upper t ((le_max_right _ _).trans ((le_max_right _ _).trans ht)) hS hrx hb hM e heR hQmom.2
  have hval:∀z∈closedBall c a, |u z|≤D:=by
    intro z hz
    exact hComp.1 z hz
  have hVm:(∫z in ball c a,|V z|^(4:ℝ))≤N:=by
    rw [cornerEndpoint_normalPotential_moment]
    exact (setIntegral_mono_set hQmom.1 (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall (ball_subset_ball (by linarith)))).trans hQmom.2
  have hVi:IntegrableOn (fun z=>|V z|^(4:ℝ)) (ball c a):=
    continuous_integrableOn_ball ((cornerNormalPotential_smooth S left north upper hr).continuous.abs.rpow_const
      (fun _=>Or.inr (by norm_num))) _ _
  have hx:r0<S.μ*Real.pi:=by linarith [mul_pos S.μ_pos Real.pi_pos]
  have hy:r0<Real.pi:=by linarith [Real.pi_pos]
  have ht2:2≤t:=ht0.trans ((le_max_left _ _).trans ht)
  have hgt:4*a<t+e:=by
    have J : -(2*R)≤e :=(neg_le_neg heR).trans (neg_abs_le e)
    linarith [Real.pi_lt_four,show R=Real.pi/64 from rfl]
  have hgπ:4*a≤Real.pi/4:=by dsimp [R] at haR;linarith [Real.pi_pos]
  have Hgrad:=HG S T left north upper r0 m (t+e) hr hx hy hgt hgπ
  have Gbound:=Hgrad (by simpa only [show 4*a/4=a by ring] using hval)
    (by simpa only [show 4*a/4=a by ring] using hVi)
    (by simpa only [show 4*a/4=a by ring] using hVm)
  have Gfinal:∀z∈closedBall c (a/2),‖fderiv ℝ u z‖≤G:=by
    simpa only [show 4*a/8=a/2 by ring] using Gbound.2.2.2
  intro z hz
  exact ⟨(hval z (closedBall_subset_closedBall (by linarith) hz)).trans (le_max_left _ _),
    (Gfinal z hz).trans (le_max_right _ _)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
