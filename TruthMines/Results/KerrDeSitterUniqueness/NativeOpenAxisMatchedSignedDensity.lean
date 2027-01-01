/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisMatchedAllOrders
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisSelectedEndpointDensity

/-! # Uniform actual signed density and its first derivative at an ordinary axis

The uniform fourth physical potential moment, true interior anchor,
and signed Poisson equation give simultaneous comparison and first-jet
bounds on a fixed signed disk in the normal-first coordinates.
-/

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

/-- The actual ordinary matched density is comparable to the normal
coordinate on the positive half of one fixed signed disk. Its full
first derivative has a uniform bound throughout that disk. The
matching mean and all admissibility conditions are the actual ones. -/
theorem nativeOpenAxis_matched_signed_density_uniform {Λ J A r0 δ B Mmax:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax):
    ∃a>0,a≤(r0/2048)/64∧∃m₀>0,∃C≥0,
      ∀(S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      nativeOpenAxisAdmissible Λ J A r0 δ B Mmax S T c →
      let m:=nativeOpenAxisReferenceLogMean S north c r0
      let u:=nativeOpenAxisNormalMatchedDensity S north c m
      (∀z∈closedBall (0:E₂) a,0≤z 0 → m₀*z 0≤u z∧u z≤C*z 0)∧
      (∀z∈closedBall (0:E₂) a,|u z|≤C∧‖fderiv ℝ u z‖≤C)∧
      (∀v:ℝ,microscopicEuclidean (0,v)∈closedBall (0:E₂) a →
        m₀≤partialDeriv 0 (nativeOpenAxisNormalDensity S north c)
          (microscopicEuclidean (0,v))/Real.exp m ∧
        partialDeriv 0 (nativeOpenAxisNormalDensity S north c)
          (microscopicEuclidean (0,v))/Real.exp m≤C) :=by
  let R:=r0/2048
  have hR:0<R:=by positivity
  obtain ⟨r,hrr,N,hN,H⟩:=nativeOpenAxis_matched_all_orders_uniform
    (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hMmax (k:=8) (by norm_num)
  let h:=min r (R/32)
  have hh:0<h:=lt_min hrr.1 (by positivity)
  have hhr:h≤r:=min_le_left _ _
  have hhR:h≤R/32:=min_le_right _ _
  obtain ⟨a,ha,ha8,L,hL,D,hD,Hcomp⟩:=nativeOpenAxis_matched_normal_comparison_of_lp
    hΛ hJ hr hry hh hhR hN (pExp:=4) (by norm_num)
  obtain ⟨G,hG,HG⟩:=nativeOpenAxisMatched_normal_density_gradient_bound ha hD hN
  have hzero:microscopicEuclidean (0,0)=(0:E₂):=by
    ext i;fin_cases i<;>rfl
  refine ⟨a/2,by positivity,by change a/2≤R/64;linarith,L,hL,max D G,hD.trans (le_max_left _ _),?_⟩
  intro S T north c hpar m u
  let Q:=nativeOpenAxisPhysicalPotential S north c
  let V:=nativeOpenAxisNormalPotential S north c
  have HQ:=H S T north c hpar
  have hQr:IntegrableOn (fun z=>|Q z|^(4:ℝ)) (ball 0 r)∧
      (∫z in ball 0 r,|Q z|^(4:ℝ))≤N:=by
    simpa only [show (8:ℝ)/2=4 by norm_num] using HQ.2.2
  have hQh:(∫z in ball 0 h,|Q z|^(4:ℝ))≤N:=
    (setIntegral_mono_set hQr.1 (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall (ball_subset_ball hhr))).trans hQr.2
  have Hc:=Hcomp S T north c hpar.1 hpar.2.1 hpar.2.2.2.2.1
    hpar.2.2.2.2.2.1 hpar.2.2.2.2.2.2.1
    0 (by rw [abs_zero];positivity) (by simpa only [hzero,Q,nativeOpenAxisPhysicalPotential] using hQh)
  have hval:∀z∈closedBall (microscopicEuclidean (0,0)) a,|u z|≤D:=fun z hz=>Hc.1 z hz
  have hVm:(∫z in ball (microscopicEuclidean (0,0)) a,|V z|^(4:ℝ))≤N:=by
    rw [nativeOpenAxis_normalPotential_moment,hzero]
    exact (setIntegral_mono_set hQr.1 (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall (ball_subset_ball (by linarith)))).trans hQr.2
  have hVi:IntegrableOn (fun z=>|V z|^(4:ℝ)) (ball (microscopicEuclidean (0,0)) a):=
    continuous_integrableOn_ball ((nativeOpenAxisNormalPotential_smooth S north c).continuous.abs.rpow_const
      (fun _=>Or.inr (by norm_num))) _ _
  have Hgrad:= (HG S T north c m 0 hval hVi hVm).2.2.2
  have hsub:closedBall (0:E₂) (a/2)⊆closedBall (microscopicEuclidean (0,0)) a:=by
    rw [hzero]
    exact closedBall_subset_closedBall (by linarith)
  refine ⟨?_,?_,?_⟩
  · intro z hz hz0
    have hzE:microscopicEuclidean (z 0,z 1)=z:=by
      rw [←euclideanPlane_apply,microscopicEuclidean_leftInv]
    rcases hz0.eq_or_lt with he|hp
    · have hu0:u z=0:=by
        have Hodd:=nativeOpenAxisNormalDensity_odd S north c 0 (z 1)
        have Hz:microscopicEuclidean (0,z 1)=z:=by rw [←he] at hzE;exact hzE
        have H0:nativeOpenAxisNormalDensity S north c z=0:=by
          simp only [neg_zero,Hz] at Hodd
          linarith
        change nativeOpenAxisNormalDensity S north c z/Real.exp m=0
        rw [H0,zero_div]
      simp [←he,hu0]
    · have Hpos:=Hc.2.1 (z 0) (z 1) hp (by rw [hzE];exact hsub hz)
      rw [hzE] at Hpos
      exact ⟨Hpos.1,Hpos.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hz0)⟩
  · intro z hz
    refine ⟨(hval z (hsub hz)).trans (le_max_left _ _),?_⟩
    exact (Hgrad z (by simpa only [hzero] using hz)).trans (le_max_right _ _)
  · intro v hv
    have Htrace:=Hc.2.2 v (hsub hv)
    exact ⟨Htrace.1,Htrace.2.trans (le_max_left _ _)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
