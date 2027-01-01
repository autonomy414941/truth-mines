/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerTwistSmallBall
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerDifferenceEquations
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerTwistSmallBall
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerInteriorSmallBall
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerDifferenceEquations

/-! # Genuine small-ball energy for a bounded logarithmic difference

The true log-density energy and the radius-squared twist energy
are first made small on two concentric disks. A third logarithmic
capacity cutoff supported inside both disks has arbitrarily small
Dirichlet energy and equals one on a common smaller disk.
The actual difference cutoff identity then bounds its gradient
energy uniformly there. Both outer field bounds are explicit
hypotheses; no atom-exclusion assertion is inferred.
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

/-- The same native relative log difference in packed coordinates. -/
def logCornerDifferencePlane (S:Space)(T:GlobalTwist S)(left north:Bool)
    (r0:ℝ):E₂→ℝ:=logCornerDifference S T left north r0∘euclideanPlane

private theorem corner_gradSq_continuousAt (g:Plane→ℝ)(z:Plane)
    (hs:ContDiffAt ℝ ∞ g z):ContinuousAt (fun w=>‖planarGradient g w‖^2) z:=by
  simp_rw [planarGradient_norm_fderiv]
  exact ((hs.fderiv_right (m:=∞) (by simp)).continuousAt.norm.pow 2)

private theorem cutoff_weight_le_mass {K:Set Plane}{ψ E F:Plane→ℝ}
    (hK:MeasurableSet K)(hSupp:tsupport ψ⊆K)(hψ:∀z,0≤ψ z∧ψ z≤1)
    (hE:∀z∈K,0≤E z)(hEF:∀z∈K,E z≤F z)
    (hi:Integrable (fun z=>ψ z^2*E z) volume)(hFi:IntegrableOn F K volume):
    (∫z,ψ z^2*E z)≤∫z in K,F z:=by
  calc
    _=∫z in K,ψ z^2*E z:=(setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz=>by
      have hzero:ψ z=0:=image_eq_zero_of_notMem_tsupport (fun h=>hz (hSupp h))
      simp [hzero])).symm
    _≤_:=by
      apply setIntegral_mono_on hi.integrableOn hFi hK
      intro z hz
      have H:ψ z^2≤1:=by
        nlinarith only [(hψ z).1,(hψ z).2,mul_nonneg (hψ z).1 (sub_nonneg.mpr (hψ z).2)]
      calc
        _≤1*E z:=mul_le_mul_of_nonneg_right H (hE z hz)
        _≤F z:=by simpa only [one_mul] using hEF z hz

/-- The actual difference admits arbitrarily small ordinary local
gradient energy on a common concentric disk. Radius and outer
bounds are explicit, fixed parameters, independent of the solution,
chart and center. -/
theorem logCorner_interior_difference_smallBall_uniform {R Bdiff Btwist:ℝ}
    (hR:0<R)(hBd:0≤Bdiff)(hBt:0≤Btwist):
    ∀ε>0,∃r>0,r≤R∧
      ∀ (S:Space)(T:GlobalTwist S)(left north:Bool){r0:ℝ},0<r0→∀c:E₂,
        closedBall c R⊆logCornerDifferenceDomain S left north r0→
        (∀z∈closedBall c R,|logCornerDifferencePlane S T left north r0 z|≤Bdiff)→
        (∀z∈closedBall c R,|logCornerTwistPlane S T left north r0 z|≤Btwist)→
        let K:=closedBall c r
        let E:=fun z=>‖planarGradient (logCornerDifferencePlane S T left north r0) z‖^2
        IntegrableOn E K volume∧(∫z in K,E z)≤ε:=by
  intro ε hε
  let C₀:=2*(4*Bdiff^2+Bdiff^2+4*Bdiff+1)
  have hC₀:0≤C₀:=by dsimp [C₀]; positivity
  let α:=ε/(3*C₀+1)
  have hα:0<α:=by dsimp [α]; positivity
  obtain ⟨C,hC,hSmall⟩:=logCorner_interior_smallBall_energy hR
  obtain ⟨k,hk⟩:=exists_nat_gt (2*C/α)
  have hkSmall:2*C/((k:ℝ)+1)≤α:=by
    rw [div_le_iff₀ (by positivity)]
    have H:2*C<(k:ℝ)*α:=(div_lt_iff₀ hα).mp hk
    nlinarith only [H,hα]
  let a:=R*Real.exp (-((k:ℝ)+1))
  have ha:0<a:=by dsimp [a]; positivity
  have haR:a<R:=mul_lt_of_lt_one_right hR
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  obtain ⟨s,hs,hsR,hTwist⟩:=logCorner_interior_twist_smallBall_uniform hR hBt α hα
  let d:=min a s/2
  have hd:0<d:=div_pos (lt_min ha hs) (by norm_num)
  have hda:d<a:=by
    have H:min a s≤a:=min_le_left _ _
    dsimp [d]
    linarith only [H,ha]
  have hds:d<s:=by
    have H:min a s≤s:=min_le_right _ _
    dsimp [d]
    linarith only [H,hs]
  have hdR:d<R:=hda.trans haR
  obtain ⟨D,hD,hCut⟩:=uniform_center_capacity_cutoffs hd
  obtain ⟨n,hn⟩:=exists_nat_gt (D/α)
  have hnSmall:D/((n:ℝ)+1)≤α:=by
    rw [div_le_iff₀ (by positivity)]
    have H:D<(n:ℝ)*α:=(div_lt_iff₀ hα).mp hn
    nlinarith only [H,hα]
  let r:=d*Real.exp (-((n:ℝ)+1))
  have hr:0<r:=by dsimp [r]; positivity
  have hrd:r≤d:=mul_le_of_le_one_right hd.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hrR:r<R:=hrd.trans_lt hdR
  refine ⟨r,hr,hrR.le,?_⟩
  intro S T left north r0 hr0 c hc hbound bbound
  let K:=closedBall c r
  let Ka:=closedBall c a
  let Ks:=closedBall c s
  let U:=ball c R
  let h:=logCornerDifferencePlane S T left north r0
  let b:=logCornerTwistPlane S T left north r0
  let f:=logCornerLogDensityPlane S T left north r0
  let V:=logCornerTwistEnergyPlane S T left north r0
  let Q:=fun z:Plane=>logCornerQ S left north r0 (euclideanPlane z)
  let E₀:=fun z=>Q z+‖fderiv ℝ f z‖^2/2
  let E₁:=fun z=>‖planarGradient b z‖^2+V z
  let E:=fun z=>‖planarGradient h z‖^2
  change IntegrableOn E K volume∧(∫z in K,E z)≤ε
  obtain ⟨φ,hφ⟩:=hCut c
  let ψ:=φ n
  obtain ⟨hψ,hψc,hSupp,hψ01,hOne,hEnergy⟩:=hφ n
  have hSuppa:tsupport ψ⊆Ka:=hSupp.trans (closedBall_subset_closedBall hda.le)
  have hSupps:tsupport ψ⊆Ks:=hSupp.trans (closedBall_subset_closedBall hds.le)
  have hSuppU:tsupport ψ⊆U:=hSupp.trans (closedBall_subset_ball hdR)
  have hgeom(z:Plane)(hz:z∈U):logCornerMap S.μ left north r0 (euclideanPlane z)∈Exterior:=
    hc (ball_subset_closedBall hz)
  have hsmooth(z:Plane)(hz:z∈U):ContDiffAt ℝ ∞ h z:=
    (corner_difference_smooth S T left north r0 (hgeom z hz)).comp z
      euclideanPlane.contDiff.contDiffAt
  have hfields(z:Plane)(hz:z∈U):=logCornerTwist_fields_smoothAt S T left north r0 (hgeom z hz)
  have hEc(z:Plane)(hz:z∈U):ContinuousAt E z:=corner_gradSq_continuousAt h z (hsmooth z hz)
  have hKi:IntegrableOn E K volume:=
    (show ContinuousOn E K from fun z hz=>(hEc z (closedBall_subset_ball hrR hz)).continuousWithinAt).integrableOn_compact
      (isCompact_closedBall _ _)
  let g:=fun z=>ψ z^2*E z
  let gF:=fun z=>ψ z^2*‖planarGradient f z‖^2
  let gV:=fun z=>ψ z^2*V z
  have hgi:Integrable g volume:=corner_cutoff_weight_integrable hψ hψc hSuppU hEc
  have hFi:Integrable gF volume:=corner_cutoff_weight_integrable hψ hψc hSuppU
    (fun z hz=>corner_gradSq_continuousAt f z (hfields z hz).2.1)
  have hVi:Integrable gV volume:=corner_cutoff_weight_integrable hψ hψc hSuppU
    (fun z hz=>(hfields z hz).2.2.continuousAt)
  have hEsmall:=hSmall S T left north hr0 c hc k
  change IntegrableOn E₀ Ka volume∧(0≤ᵐ[volume.restrict Ka] E₀)∧
    (∫z in Ka,E₀ z)≤C/((k:ℝ)+1) at hEsmall
  have hTsmall:=hTwist S T left north hr0 c hc bbound
  change IntegrableOn E₁ Ks volume∧(0≤ᵐ[volume.restrict Ks] E₁)∧
    (∫z in Ks,E₁ z)≤α at hTsmall
  have hQ(z:Plane):0≤Q z:=by
    dsimp [Q,logCornerQ]
    exact (mul_pos (mul_pos (by norm_num) S.Λ_pos) (Real.exp_pos _)).le
  have hFbound:(∫z,gF z)≤α:=by
    calc
      _≤∫z in Ka,2*E₀ z:=cutoff_weight_le_mass isClosed_closedBall.measurableSet hSuppa hψ01
        (fun z _=>sq_nonneg _) (fun z _=>by
          dsimp [E₀]
          rw [planarGradient_norm_fderiv]
          linarith only [hQ z]) hFi (hEsmall.1.const_mul 2)
      _=2*(∫z in Ka,E₀ z):=integral_const_mul _ _
      _≤2*(C/((k:ℝ)+1)):=mul_le_mul_of_nonneg_left hEsmall.2.2 (by norm_num)
      _≤α:=by rw [←mul_div_assoc]; exact hkSmall
  have hVbound:(∫z,gV z)≤α:=by
    calc
      _≤∫z in Ks,E₁ z:=cutoff_weight_le_mass isClosed_closedBall.measurableSet hSupps hψ01
        (fun z _=>logCornerTwistEnergyPlane_nonneg S T left north r0 z)
        (fun z _=>by dsimp [E₁]; linarith only [sq_nonneg ‖planarGradient b z‖])
        hVi hTsmall.1
      _≤α:=hTsmall.2.2
  have hCutoff:(∫z,‖planarGradient ψ z‖^2)≤α:=by
    simpa only [planarGradient_norm_fderiv] using hEnergy.trans hnSmall
  have hTest:IsSmoothTestOn U ψ:=⟨hψ,hψc,hSuppU⟩
  have hcoercive:=logCorner_logDifference_cutoff_energy S T left north r0
    (show IsOpen U from isOpen_ball) hgeom hBd ψ hTest
    (fun z hz=>hbound z (ball_subset_closedBall hz))
  change (∫z,g z)≤C₀*((∫z,‖planarGradient ψ z‖^2)+(∫z,gF z)+∫z,gV z) at hcoercive
  have hle:(∫z in K,E z)≤∫z,g z:=by
    calc
      _=∫z in K,g z:=setIntegral_congr_fun isClosed_closedBall.measurableSet
        (fun z hz=>by have H:ψ z=1:=hOne hz; simp [g,H])
      _≤_:=setIntegral_le_integral hgi (Eventually.of_forall fun z=>mul_nonneg (sq_nonneg _) (sq_nonneg _))
  refine ⟨hKi,hle.trans (hcoercive.trans ?_)⟩
  calc
    _≤C₀*(α+α+α):=mul_le_mul_of_nonneg_left (add_le_add (add_le_add hCutoff hFbound) hVbound) hC₀
    _≤ε:=by
      dsimp [α]
      have hp:0<3*C₀+1:=by positivity
      rw [show C₀*(ε/(3*C₀+1)+ε/(3*C₀+1)+ε/(3*C₀+1))=(3*C₀*ε)/(3*C₀+1) by ring,
        div_le_iff₀ hp]
      nlinarith only [hε]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
