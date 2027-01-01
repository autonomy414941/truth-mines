/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOddBoundaryDensityLift
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonKatoHarnack
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonNewtonMass
import Mathlib.Tactic

/-! Conditional boundary density comparison on a normalized
reflected half-disk. A bounded actual flat L³ potential yields the
four-dimensional Newton smallness on one uniform radius. The
genuine positive Harnack comparison for the divided density
controls the actual normal derivative at the edge. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff Laplacian ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem radialProj4_norm_le (z:E₄):‖radialProj4 z‖≤‖z‖:=by
  nlinarith [radialSplit4_norm_sq z,norm_nonneg (radialProj4 z),norm_nonneg z,sq_nonneg (z 3)]

private theorem radialPoint4_zero:radialPoint4 (0:E₄)=(0,0):=by
  unfold radialPoint4
  rw [map_zero,norm_zero]
  simp

/-- All positive-radius flat points have an actual representative in the
four-dimensional lift, of the same norm. -/
private theorem radialFlatPoint_representative (p:OrbitPlane)(hp:0≤p.1):
    ∃z:E₄, ‖z‖=‖microscopicEuclidean p‖ ∧ radialPoint4 z=p:=by
  let z:E₄:=WithLp.toLp 2 ![p.1,0,0,p.2]
  have hs:‖radialProj4 z‖^2=p.1^2:=by
    rw [radialNorm4_sq]
    change p.1^2+0^2+0^2=p.1^2
    ring
  have hs':‖z‖^2=p.1^2+p.2^2:=by
    rw [radialSplit4_norm_sq,hs]
    rfl
  have hm:‖microscopicEuclidean p‖^2=p.1^2+p.2^2:=by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    change |p.1|^2+|p.2|^2=p.1^2+p.2^2
    rw [sq_abs,sq_abs]
  exact ⟨z,by nlinarith [norm_nonneg z,norm_nonneg (microscopicEuclidean p)],
    Prod.ext (by change ‖radialProj4 z‖=p.1; nlinarith [norm_nonneg (radialProj4 z)]) rfl⟩

/-- Uniform conditional boundary comparison. The hypotheses specify
the actual reflected density and potential, their ordinary flat cubic
moment on the unit disk, and positivity of the actual normal derivative
at the edge. No good-set or boundary trace hypothesis is inferred. -/
theorem oddDensity_boundary_normal_comparison_all_lp {M pExp:ℝ}(hM:0≤M)(hpExp:1<pExp):
    ∃ r>0,r≤1/8 ∧ ∀ (f V:OrbitPlane→ℝ),
      ContDiff ℝ ∞ f→(∀x y,f (-x,y)= -f (x,y))→
      ContDiff ℝ ∞ V→(∀x y,V (-x,y)=V (x,y))→
      (∀p,0<p.1→microscopicEuclidean p∈ball 0 1→0<f p)→
      (∀y,microscopicEuclidean (0,y)∈ball 0 1→0<orbD 0 f (0,y))→
      (∀p,0<p.1→microscopicEuclidean p∈ball 0 1→
        conformalLaplacian 1 f p= -(V p*f p))→
      (∀x∈ball (0:E₂) 1,0≤V (euclideanPlane x))→
      (∫ x in ball (0:E₂) 1,|V (euclideanPlane x)|^pExp)≤M→
      (∀p:OrbitPlane,0<p.1→microscopicEuclidean p∈closedBall (0:E₂) r→
        p.1*orbD 0 f (0,0)/512≤f p ∧ f p≤512*p.1*orbD 0 f (0,0)) ∧
      (∀y:ℝ,microscopicEuclidean (0,y)∈closedBall (0:E₂) r→
        orbD 0 f (0,0)/512≤orbD 0 f (0,y) ∧ orbD 0 f (0,y)≤512*orbD 0 f (0,0)):=by
  let p:ℝ:=pExp
  let q:ℝ:=p/(p-1)
  have hp:0<p:=by dsimp [p];linarith
  have hp1:0<p-1:=by dsimp [p];linarith
  have hpq:p.HolderConjugate q:=by
    apply Real.holderConjugate_iff.mpr
    refine ⟨hpExp,?_⟩
    unfold q
    field_simp [hp.ne',hp1.ne']
    ring
  have hq:0<q:=hpq.symm.pos
  let B:=M^(1/p:ℝ)
  have hB:0≤B:=Real.rpow_nonneg hM _
  have hsmall:∀ᶠ s:ℝ in 𝓝[>] 0,
      newtonLogConstant 1*(1+2*q)*B*(surfaceMass*s)^(1/q:ℝ)<surfaceMass4/16:=
    (tendsto_order.1 (horizonNewton_holder_rate_zero hq 1 B)).2 _ (div_pos surfaceMass4_pos (by norm_num))
  obtain ⟨η,hη,hηs⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  let r:=min (1/8:ℝ) (η/2)
  have hη0:0<η:=hη
  have hr:0<r:=lt_min (by norm_num) (by positivity)
  have hr1:r≤1/8:=min_le_left _ _
  have hrη:r≤η/2:=min_le_right _ _
  refine ⟨r,hr,hr1,?_⟩
  intro f V fs fo Vs Ve hpos hedge hEq hV hMom
  have hVn:=hV
  obtain ⟨a,as,ae,fac,edge,ha⟩:=oddDensity_radialLift4 fs fo Vs hpos hedge hEq
  let u:=lift4 a
  let W:=lift4 V
  let F:=fun x:E₂=>max 0 (V (euclideanPlane x))
  have hF:Continuous F:=continuous_const.max (Vs.continuous.comp euclideanPlane.continuous)
  have hFn(x:E₂):0≤F x:=le_max_left _ _
  have hFp:IntegrableOn (fun x=>F x^p) (ball (0:E₂) 1):=
    continuous_integrableOn_ball (hF.rpow_const (fun _=>Or.inr hp.le)) 0 1
  have hFLp:MemLp F (ENNReal.ofReal p) (volume.restrict (ball (0:E₂) 1)):=by
    apply (integrable_norm_rpow_iff hF.measurable.aestronglyMeasurable (by simp [hp]) ENNReal.ofReal_ne_top).mp
    simp only [ENNReal.toReal_ofReal hp.le,Real.norm_eq_abs,abs_of_nonneg (hFn _)]
    exact hFp
  have hFMom:(∫x in ball (0:E₂) 1,F x^p)≤M:=by
    have E:(∫x in ball (0:E₂) 1,F x^p)=∫x in ball (0:E₂) 1,|V (euclideanPlane x)|^pExp:=by
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      dsimp [F,p]
      rw [max_eq_right (hVn x hx),abs_of_nonneg (hVn x hx)]
    rwa [E]
  have hVeq(z:E₄)(hz:z∈ball 0 1):F (newtonFlatPoint z)=W z:=by
    have hx:newtonFlatPoint z∈ball (0:E₂) 1:=
      mem_ball_zero_iff.mpr ((newtonFlatPoint_norm_le z).trans_lt (mem_ball_zero_iff.mp hz))
    unfold F W lift4 newtonFlatPoint
    rw [microscopicEuclidean_plane]
    have hn:=hVn (newtonFlatPoint z) hx
    rw [newtonFlatPoint,microscopicEuclidean_plane] at hn
    exact max_eq_right hn
  have hu:ContDiff ℝ ∞ u:=lift4_smooth as ae
  have hPE(z:E₄)(hz:z∈ball (0:E₄) (4*r)):0<u z∧0≤W z∧Δ u z=-(W z*u z):=by
    have hz':z∈ball (0:E₄) 1:=ball_subset_ball (by linarith) hz
    have H:=ha z hz'
    exact ⟨H.1,(hVeq z hz').symm ▸ hFn (newtonFlatPoint z),H.2⟩
  have hK:∀x∈ball (0:E₄) (3*r),∀s:ℝ,0<s→s≤r→
      IntegrableOn (fun y=>(‖x-y‖^2)⁻¹*W y) (ball x s) ∧
      (∫y in ball x s,(‖x-y‖^2)⁻¹*W y)≤surfaceMass4/16:=by
    intro x hx s hs hsR
    have hxc:‖newtonFlatPoint x‖<3*r:=
      (newtonFlatPoint_norm_le x).trans_lt (mem_ball_zero_iff.mp hx)
    have hsub:ball (newtonFlatPoint x) s⊆ball (0:E₂) 1:=by
      intro y hy
      have hy':dist y (newtonFlatPoint x)<s:=mem_ball.mp hy
      have H:=dist_triangle y (newtonFlatPoint x) (0:E₂)
      rw [dist_zero_right,dist_zero_right] at H
      exact mem_ball_zero_iff.mpr (by linarith)
    have hrad:‖radialProj4 x‖+s≤1:=by
      have hd:=radialProj4_norm_le x
      have hx':‖x‖<3*r:=mem_ball_zero_iff.mp hx
      linarith
    have hlp:=hFLp.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hMom':(∫y in ball (newtonFlatPoint x) s,F y^p)≤M:=
      (setIntegral_mono_set hFp (Eventually.of_forall fun y=>Real.rpow_nonneg (hFn y) _)
        hsub.eventuallySubset).trans hFMom
    have hM0:0≤∫y in ball (newtonFlatPoint x) s,F y^p:=
      integral_nonneg fun y=>Real.rpow_nonneg (hFn y) _
    have hpMom:(∫y in ball (newtonFlatPoint x) s,F y^p)^(1/p:ℝ)≤B:=
      Real.rpow_le_rpow hM0 hMom' (by positivity)
    have H:=horizonNewton_integral_le_holder x F hF.measurable hFn hs
      (hsR.trans (hr1.trans (by norm_num))) hrad hpq hlp
    have hE:EqOn (fun y:E₄=>(‖x-y‖^2)⁻¹*F (newtonFlatPoint y))
        (fun y:E₄=>(‖x-y‖^2)⁻¹*W y) (ball x s):=by
      intro y hy
      have hy':dist y x<s:=mem_ball.mp hy
      have hx':dist x (0:E₄)<3*r:=mem_ball.mp hx
      have hy1:y∈ball (0:E₄) 1:=mem_ball.mpr (by linarith [dist_triangle y x (0:E₄)])
      change (‖x-y‖^2)⁻¹*F (newtonFlatPoint y)=(‖x-y‖^2)⁻¹*W y
      rw [hVeq y hy1]
    refine ⟨H.1.congr_fun hE measurableSet_ball,?_⟩
    have hRate:=hηs ⟨hs,by linarith [hsR,hrη,hη0]⟩
    calc (∫y in ball x s,(‖x-y‖^2)⁻¹*W y)=∫y in ball x s,(‖x-y‖^2)⁻¹*F (newtonFlatPoint y):=
          setIntegral_congr_fun measurableSet_ball hE.symm
      _≤_:=H.2.trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpMom (mul_nonneg (newtonLogConstant_pos 1).le (by positivity)))
          (Real.rpow_nonneg (mul_nonneg surfaceMass_pos.le hs.le) _)).trans hRate.le)
  have HH:=positive_horizon_newton_harnack hr 0 u W hu.contDiffOn hPE hK
  have Hcomp (v:OrbitPlane)(hv:0≤v.1)(hb:microscopicEuclidean v∈closedBall (0:E₂) r):
      orbD 0 f (0,0)/512≤a v ∧ a v≤512*orbD 0 f (0,0):=by
    obtain ⟨z,hz,hrp⟩:=radialFlatPoint_representative v hv
    have hzB:z∈closedBall (0:E₄) r:=by
      rw [mem_closedBall,dist_zero_right,hz]
      exact mem_closedBall_zero_iff.mp hb
    have H:=HH z hzB
    change a (radialPoint4 0)/512≤a (radialPoint4 z) ∧
      a (radialPoint4 z)≤512*a (radialPoint4 0) at H
    rw [radialPoint4_zero,hrp,edge] at H
    exact H
  refine ⟨?_,?_⟩
  · intro v hv hb
    have H:=Hcomp v hv.le hb
    rw [fac v]
    constructor
    · calc v.1*orbD 0 f (0,0)/512=v.1*(orbD 0 f (0,0)/512):=by ring
        _≤_:=mul_le_mul_of_nonneg_left H.1 hv.le
    · calc v.1*a v≤v.1*(512*orbD 0 f (0,0)):=mul_le_mul_of_nonneg_left H.2 hv.le
        _=_:=by ring
  · intro y hb
    have H:=Hcomp (0,y) (by simp) hb
    rwa [edge] at H

/-- The original cubic comparison, with its exact public statement. -/
theorem oddDensity_boundary_normal_comparison_all {M:ℝ}(hM:0≤M):
    ∃ r>0,r≤1/8 ∧ ∀ (f V:OrbitPlane→ℝ),
      ContDiff ℝ ∞ f→(∀x y,f (-x,y)= -f (x,y))→
      ContDiff ℝ ∞ V→(∀x y,V (-x,y)=V (x,y))→
      (∀p,0<p.1→microscopicEuclidean p∈ball 0 1→0<f p)→
      (∀y,microscopicEuclidean (0,y)∈ball 0 1→0<orbD 0 f (0,y))→
      (∀p,0<p.1→microscopicEuclidean p∈ball 0 1→
        conformalLaplacian 1 f p= -(V p*f p))→
      (∀x∈ball (0:E₂) 1,0≤V (euclideanPlane x))→
      (∫ x in ball (0:E₂) 1,|V (euclideanPlane x)|^(3:ℝ))≤M→
      ∀p:OrbitPlane,0<p.1→microscopicEuclidean p∈closedBall (0:E₂) r→
      p.1*orbD 0 f (0,0)/512≤f p ∧ f p≤512*p.1*orbD 0 f (0,0):=by
  obtain ⟨r,hr,hr1,H⟩:=oddDensity_boundary_normal_comparison_all_lp (pExp:=3) hM (by norm_num)
  refine ⟨r,hr,hr1,?_⟩
  intro f V fs fo Vs Ve hpos hedge hEq hV hMom
  exact (H f V fs fo Vs Ve hpos hedge hEq hV hMom).1

/-- The original normal-line comparison at the chosen radius. -/
theorem oddDensity_boundary_normal_comparison {M:ℝ}(hM:0≤M):
    ∃ r>0,r≤1/8 ∧ ∀ (f V:OrbitPlane→ℝ),
      ContDiff ℝ ∞ f→(∀x y,f (-x,y)= -f (x,y))→
      ContDiff ℝ ∞ V→(∀x y,V (-x,y)=V (x,y))→
      (∀p,0<p.1→microscopicEuclidean p∈ball 0 1→0<f p)→
      (∀y,microscopicEuclidean (0,y)∈ball 0 1→0<orbD 0 f (0,y))→
      (∀p,0<p.1→microscopicEuclidean p∈ball 0 1→
        conformalLaplacian 1 f p= -(V p*f p))→
      (∀x∈ball (0:E₂) 1,0≤V (euclideanPlane x))→
      (∫ x in ball (0:E₂) 1,|V (euclideanPlane x)|^(3:ℝ))≤M→
      f (r,0)/(512*r)≤orbD 0 f (0,0) ∧ orbD 0 f (0,0)≤512*f (r,0)/r:=by
  obtain ⟨r,hr,hr1,H⟩:=oddDensity_boundary_normal_comparison_all hM
  refine ⟨r,hr,hr1,?_⟩
  intro f V fs fo Vs Ve hp he hEq hV hM
  have hb:microscopicEuclidean (r,0)∈closedBall (0:E₂) r:=by
    apply mem_closedBall_zero_iff.mpr
    simpa [abs_of_pos hr] using microscopicEuclidean_norm_le ((r,0):OrbitPlane)
  have K:=H f V fs fo Vs Ve hp he hEq hV hM (r,0) hr hb
  constructor
  · apply (div_le_iff₀ (by positivity:0<512*r)).2
    linarith only [K.2]
  · apply (le_div_iff₀ hr).2
    linarith only [K.1]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
