/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerInteriorSmallBall
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerTwistCoercivity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerInteriorSmallBall
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskDriftCutoffEnergy

/-! # Nested small-ball control of the actual corner twist energy

First the actual log-density energy is made small by a logarithmic
capacity cutoff. A second cutoff inside that disk controls the
native twist gradient and the radius-squared target twist energy.
The small radius is uniform over admissible solutions and centers.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem corner_cutoff_weight_integrable {U:Set Plane} {ψ E:Plane→ℝ}
    (hψ:ContDiff ℝ ∞ ψ)(hc:HasCompactSupport ψ)(hSupp:tsupport ψ⊆U)
    (hE:∀ z∈U,ContinuousAt E z):
    Integrable (fun z=>ψ z^2*E z):=by
  refine cutoff_integrable ?_ hc ?_
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz:z∈U
    · exact (hψ.continuous.continuousAt.pow 2).mul (hE z hz)
    · have hn:z∉tsupport ψ:=fun h=>hz (hSupp h)
      apply (show ContinuousAt (fun _:Plane=>(0:ℝ)) z from continuousAt_const).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with w hw
      simp [image_eq_zero_of_notMem_tsupport hw]
  · intro z hz
    simp [image_eq_zero_of_notMem_tsupport hz]

/-- For a compact disk in the actual interior log-corner domain
with a bounded normalized relative twist, the integral of the
true twist energy on a sufficiently small concentric disk is
arbitrarily small. The radius depends only on the outer radius,
twist bound and tolerance, not on the solution or the center. -/
theorem logCorner_interior_twist_smallBall_uniform {R B:ℝ}
    (hR:0<R)(hB:0≤B):
    ∀ε>0,∃r>0,r≤R∧
      ∀ (S:Space)(T:GlobalTwist S)(left north:Bool){r0:ℝ},0<r0→∀c:E₂,
        closedBall c R⊆{z|logCornerMap S.μ left north r0 (euclideanPlane z)∈Exterior}→
        (∀z∈closedBall c R,|logCornerTwistPlane S T left north r0 z|≤B)→
        let K:=closedBall c r
        let E:=fun z=>‖planarGradient (logCornerTwistPlane S T left north r0) z‖^2+
          logCornerTwistEnergyPlane S T left north r0 z
        IntegrableOn E K volume∧(0≤ᵐ[volume.restrict K] E)∧
        (∫z in K,E z)≤ε:=by
  intro ε hε
  let α:=ε/(64*B^2+1)
  have hα:0<α:=by dsimp [α]; positivity
  obtain ⟨C,hC,hSmall⟩:=logCorner_interior_smallBall_energy hR
  obtain ⟨k,hk⟩:=exists_nat_gt (2*C/α)
  have hkSmall:2*C/((k:ℝ)+1)≤α:=by
    rw [div_le_iff₀ (by positivity)]
    have H:2*C<(k:ℝ)*α:=(div_lt_iff₀ hα).mp hk
    nlinarith only [H,hα]
  let a:=R*Real.exp (-((k:ℝ)+1))
  have ha:0<a:=by dsimp [a]; positivity
  have haR:a<R:=by
    exact mul_lt_of_lt_one_right hR (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  let R':=a/2
  have hR':0<R':=by dsimp [R']; positivity
  have hR'a:R'<a:=by dsimp [R']; linarith
  obtain ⟨D,hD,hCut⟩:=uniform_center_capacity_cutoffs hR'
  obtain ⟨n,hn⟩:=exists_nat_gt (D/α)
  have hnSmall:D/((n:ℝ)+1)≤α:=by
    rw [div_le_iff₀ (by positivity)]
    have H:D<(n:ℝ)*α:=(div_lt_iff₀ hα).mp hn
    nlinarith only [H,hα]
  let r:=R'*Real.exp (-((n:ℝ)+1))
  have hr:0<r:=by dsimp [r]; positivity
  have hr':r≤R':=by
    exact mul_le_of_le_one_right hR'.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hrR:r<R:=(hr'.trans_lt hR'a).trans haR
  refine ⟨r,hr,hrR.le,?_⟩
  intro S T left north r0 hr0 c hc hb
  let K:=closedBall c r
  let Ka:=closedBall c a
  let U:=ball c R
  let b:=logCornerTwistPlane S T left north r0
  let f:=logCornerLogDensityPlane S T left north r0
  let V:=logCornerTwistEnergyPlane S T left north r0
  let Q:=fun z:Plane=>logCornerQ S left north r0 (euclideanPlane z)
  let E₀:=fun z=>Q z+‖fderiv ℝ f z‖^2/2
  let E:=fun z=>‖planarGradient b z‖^2+V z
  change IntegrableOn E K volume∧(0≤ᵐ[volume.restrict K] E)∧(∫z in K,E z)≤ε
  obtain ⟨φ,hφ⟩:=hCut c
  let ψ:=φ n
  obtain ⟨hψ,hψc,hSupp,hψ01,hOne,hEnergy⟩:=hφ n
  have hSuppa:tsupport ψ⊆Ka:=hSupp.trans (closedBall_subset_closedBall hR'a.le)
  have hSuppU:tsupport ψ⊆U:=hSupp.trans (closedBall_subset_ball (hR'a.trans haR))
  have hgeom (z:Plane)(hz:z∈U):
      logCornerMap S.μ left north r0 (euclideanPlane z)∈Exterior:=hc (ball_subset_closedBall hz)
  have hfields (z:Plane)(hz:z∈U):=logCornerTwist_fields_smoothAt S T left north r0 (hgeom z hz)
  have hgrad (g:Plane→ℝ) (z:Plane) (hs:ContDiffAt ℝ ∞ g z):
      ContinuousAt (fun w=>‖planarGradient g w‖^2) z:=by
    simp_rw [planarGradient_norm_fderiv]
    exact ((hs.fderiv_right (m:=∞) (by simp)).continuousAt.norm.pow 2)
  have hEc(z:Plane)(hz:z∈U):ContinuousAt E z:=
    (hgrad b z (hfields z hz).1).add (hfields z hz).2.2.continuousAt
  have hEn(z:Plane):0≤E z:=
    add_nonneg (sq_nonneg _) (logCornerTwistEnergyPlane_nonneg S T left north r0 z)
  have hKi:IntegrableOn E K volume:=
    (show ContinuousOn E K from fun z hz=>(hEc z (closedBall_subset_ball hrR hz)).continuousWithinAt).integrableOn_compact
      (isCompact_closedBall _ _)
  let g:=fun z=>ψ z^2*E z
  let gF:=fun z=>ψ z^2*‖planarGradient f z‖^2
  have hgi:Integrable g volume:=corner_cutoff_weight_integrable hψ hψc hSuppU hEc
  have hFi:Integrable gF volume:=corner_cutoff_weight_integrable hψ hψc hSuppU
    (fun z hz=>hgrad f z (hfields z hz).2.1)
  have hEsmall:=hSmall S T left north hr0 c hc k
  change IntegrableOn E₀ Ka volume∧(0≤ᵐ[volume.restrict Ka] E₀)∧
    (∫z in Ka,E₀ z)≤C/((k:ℝ)+1) at hEsmall
  have hQ(z:Plane):0≤Q z:=by
    dsimp [Q,logCornerQ]
    exact (mul_pos (mul_pos (by norm_num) S.Λ_pos) (Real.exp_pos _)).le
  have hFbound:(∫z,gF z)≤α:=by
    calc
      _=∫z in Ka,gF z:=(setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz=>by
        have hzero:ψ z=0:=image_eq_zero_of_notMem_tsupport (fun h=>hz (hSuppa h))
        simp [gF,hzero])).symm
      _≤∫z in Ka,2*E₀ z:=by
        apply setIntegral_mono_on hFi.integrableOn (hEsmall.1.const_mul 2) isClosed_closedBall.measurableSet
        intro z _
        dsimp [gF,E₀]
        rw [planarGradient_norm_fderiv]
        have H:ψ z^2≤1:=by nlinarith only [(hψ01 z).1,(hψ01 z).2,mul_nonneg (hψ01 z).1 (sub_nonneg.mpr (hψ01 z).2)]
        calc
          _≤1*‖fderiv ℝ f z‖^2:=mul_le_mul_of_nonneg_right H (sq_nonneg _)
          _≤2*(Q z+‖fderiv ℝ f z‖^2/2):=by linarith [hQ z]
      _=2*(∫z in Ka,E₀ z):=integral_const_mul _ _
      _≤2*(C/((k:ℝ)+1)):=mul_le_mul_of_nonneg_left hEsmall.2.2 (by norm_num)
      _≤α:=by rw [←mul_div_assoc]; exact hkSmall
  have hCutoff: (∫z,‖planarGradient ψ z‖^2)≤α:=by
    simpa only [planarGradient_norm_fderiv] using hEnergy.trans hnSmall
  have hTest:IsSmoothTestOn U ψ:=⟨hψ,hψc,hSuppU⟩
  have hcoercive:=logCornerAxisTwist_cutoff_energy S T left north r0
    (show IsOpen U from isOpen_ball) hgeom hB
      (fun z hz=>hb z (ball_subset_closedBall hz)) ψ hTest
  change (∫z,g z)≤(32*B^2)*((∫z,‖planarGradient ψ z‖^2)+∫z,gF z) at hcoercive
  have hle:(∫z in K,E z)≤∫z,g z:=by
    calc
      _=∫z in K,g z:=setIntegral_congr_fun isClosed_closedBall.measurableSet
        (fun z hz=>by have H:ψ z=1:=hOne hz; simp [g,H])
      _≤_:=setIntegral_le_integral hgi (Eventually.of_forall fun z=>mul_nonneg (sq_nonneg _) (hEn z))
  refine ⟨hKi,Eventually.of_forall hEn,hle.trans (hcoercive.trans ?_)⟩
  calc
    _≤(32*B^2)*(α+α):=mul_le_mul_of_nonneg_left (add_le_add hCutoff hFbound) (by positivity)
    _≤ε:=by
      dsimp [α]
      have hd:0<64*B^2+1:=by positivity
      rw [show (32*B^2)*(ε/(64*B^2+1)+ε/(64*B^2+1))=(64*B^2*ε)/(64*B^2+1) by ring,
        div_le_iff₀ hd]
      nlinarith only [hε]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
