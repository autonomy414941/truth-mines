/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskLogarithmicCapacityCutoff
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerWhitney
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerWhitney
import Mathlib.Tactic

/-! # Small-ball energy from the actual interior corner cutoff identity

The smooth logarithmic cutoffs have one common energy coefficient
for all centers by actual translation. A compact disk inside the
true log-corner exterior admits those cutoffs as genuine tests.
Only the resulting uniform small-ball integral estimate is proved.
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

private theorem uniform_center_capacity_cutoffs {R:ℝ}(hR:0<R):
    ∃ C≥0,∀c:Plane,∃φ:ℕ→Plane→ℝ,∀n,
      ContDiff ℝ ∞ (φ n)∧HasCompactSupport (φ n)∧tsupport (φ n)⊆closedBall c R∧
      (∀z,0≤φ n z∧φ n z≤1)∧
      EqOn (φ n) (fun _=>1) (closedBall c (R*Real.exp (-((n:ℝ)+1))))∧
      (∫z,‖fderiv ℝ (φ n) z‖^2)≤C/((n:ℝ)+1):=by
  obtain ⟨C,hC,ψ,hψ⟩:=exists_logarithmic_capacity_cutoffs hR (0:Plane)
  refine ⟨C,hC,?_⟩
  intro c
  let φ:ℕ→Plane→ℝ:=fun n z=>ψ n (z-c)
  refine ⟨φ,?_⟩
  intro n
  obtain ⟨hs,_,hSupp,hp,hOne,hE⟩:=hψ n
  have hφs:ContDiff ℝ ∞ (φ n):=hs.comp (contDiff_id.sub contDiff_const)
  have hφSupp:tsupport (φ n)⊆closedBall c R:=by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    have h:=hSupp (subset_tsupport (ψ n) (show z-c∈Function.support (ψ n) from hz))
    simpa only [mem_closedBall,dist_eq_norm,sub_zero] using h
  have hφc:HasCompactSupport (φ n):=(isCompact_closedBall c R).of_isClosed_subset isClosed_closure hφSupp
  have henergy:(∫z,‖fderiv ℝ (φ n) z‖^2)=∫z,‖fderiv ℝ (ψ n) z‖^2:=by
    have H(z:Plane):fderiv ℝ (φ n) z=fderiv ℝ (ψ n) (z+(-c)):=by
      change fderiv ℝ (fun w:Plane=>ψ n (w-c)) z=_
      simp_rw [sub_eq_add_neg]
      exact fderiv_comp_add_right (f:=ψ n) (x:=z) (-c)
    simp_rw [H]
    exact (measurePreserving_add_right (volume:Measure Plane) (-c)).integral_comp
      (Homeomorph.addRight (-c)).measurableEmbedding (fun z:Plane=>‖fderiv ℝ (ψ n) z‖^2)
  refine ⟨hφs,hφc,hφSupp,fun z=>hp (z-c),?_,?_⟩
  · intro z hz
    exact hOne (by simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hz)
  · rw [henergy]
    exact hE

/-- On a true compact interior log-corner disk of radius R, the
actual density and logarithmic density-gradient energy on the
exponentially shrinking concentric disks is bounded by C/(n+1).
The constant is common to all solutions, charts and admissible
centers at that fixed radius. -/
theorem logCorner_interior_smallBall_energy {R:ℝ}(hR:0<R):
    ∃ C≥0,∀ (S:Space)(T:GlobalTwist S)(left north:Bool){r0:ℝ},0<r0→∀c:E₂,
      closedBall c R⊆{z|logCornerMap S.μ left north r0 (euclideanPlane z)∈Exterior}→
      ∀n:ℕ,
      let K:=closedBall c (R*Real.exp (-((n:ℝ)+1)))
      let f:=fun z=>Real.log (logCornerR S T left north r0 (euclideanPlane z))
      let Q:=fun z=>logCornerQ S left north r0 (euclideanPlane z)
      let E:=fun z=>Q z+‖fderiv ℝ f z‖^2/2
      IntegrableOn E K volume∧(0≤ᵐ[volume.restrict K] E)∧
      (∫z in K,E z)≤C/((n:ℝ)+1):=by
  obtain ⟨D,hD,HD⟩:=uniform_center_capacity_cutoffs hR
  refine ⟨2*D,by positivity,?_⟩
  intro S T left north r0 hr c hc n
  obtain ⟨χ,hχ⟩:=HD c
  let ψ:=χ n
  obtain ⟨hψ,_,hSupp,_,hOne,hEnergy⟩:=hχ n
  let Ω:Set OrbitPlane:=(logCornerMap S.μ left north r0) ⁻¹' Exterior
  let Ω₂:Set Plane:=euclideanPlane ⁻¹' Ω
  let a:OrbitPlane→ℝ:=fun p=>Real.log (logCornerR S T left north r0 p)
  let Q₀:OrbitPlane→ℝ:=logCornerQ S left north r0
  let f:Plane→ℝ:=a∘euclideanPlane
  let E:Plane→ℝ:=fun z=>Q₀ (euclideanPlane z)+‖fderiv ℝ f z‖^2/2
  let g:Plane→ℝ:=fun z=>ψ z^2*E z
  let K:=closedBall c (R*Real.exp (-((n:ℝ)+1)))
  let φ:OrbitPlane→ℝ:=ψ∘microscopicEuclidean
  have hΩ:IsOpen Ω:=(isOpen_Ioo.prod isOpen_Ioo:IsOpen Exterior).preimage
    (logCornerMap_smooth S.μ left north r0).continuous
  have hΩ₂:IsOpen Ω₂:=hΩ.preimage euclideanPlane.continuous
  have hc':closedBall c R⊆Ω₂:=hc
  have hSuppΩ:tsupport ψ⊆Ω₂:=hSupp.trans hc'
  have ha:ContDiffOn ℝ ∞ a Ω:=actual_logcorner_smooth S T left north r0
  have hf:ContDiffOn ℝ ∞ f Ω₂:=ha.comp euclideanPlane.contDiff.contDiffOn (fun _ h=>h)
  have hφ:ContDiff ℝ ∞ φ:=hψ.comp microscopicEuclidean_smooth
  have hφSupp:tsupport φ⊆microscopicEuclidean ⁻¹' closedBall c R:=by
    apply closure_minimal _ (isClosed_closedBall.preimage microscopicEuclidean_smooth.continuous)
    intro p hp
    exact hSupp (subset_tsupport ψ hp)
  have hcompact:IsCompact (microscopicEuclidean ⁻¹' closedBall c R):=by
    rw [show microscopicEuclidean ⁻¹' closedBall c R=euclideanPlane '' closedBall c R by
      ext p
      constructor
      · intro hp
        exact ⟨microscopicEuclidean p,hp,euclideanPlane_micro p⟩
      · rintro ⟨z,hz,rfl⟩
        change microscopicEuclidean (euclideanPlane z)∈closedBall _ _
        rw [microscopicEuclidean_leftInv]
        exact hz]
    exact (isCompact_closedBall _ _).image euclideanPlane.continuous
  have hφcomp:HasCompactSupport φ:=hcompact.of_isClosed_subset isClosed_closure hφSupp
  have hφsub:tsupport φ⊆Ω:=by
    intro p hp
    have h:=hc' (hφSupp hp)
    change euclideanPlane (microscopicEuclidean p)∈Ω at h
    rwa [euclideanPlane_micro] at h
  have htest:=logCorner_cutoff_energy S T left north hr hφ hφcomp hφsub
  change (∫p,φ p^2*(Q₀ p+1/2*conformalDot 1 a a p))≤2*(∫p,conformalDot 1 φ φ p) at htest
  have hQnonneg(p:OrbitPlane):0≤Q₀ p:=by
    dsimp [Q₀,logCornerQ]
    exact (mul_pos (mul_pos (by norm_num) S.Λ_pos) (Real.exp_pos _)).le
  have hQ:Continuous Q₀:=by
    have hσ:ContDiff ℝ ∞ (logCornerSigma S left north r0):=
      (S.a_smooth.comp (logCornerMap_smooth _ _ _ _)).add (logCorner_logRadius_smooth hr)
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hσ.continuous))
  have hE(p:Plane)(hp:p∈Ω₂):ContinuousAt E p:=by
    have hfd:=((hf.contDiffAt (hΩ₂.mem_nhds hp)).fderiv_right (m:=∞) (by simp)).continuousAt
    exact (hQ.comp euclideanPlane.continuous).continuousAt.add ((hfd.norm.pow 2).div_const 2)
  have hg:Continuous g:=by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz:z∈Ω₂
    · exact (hψ.continuous.continuousAt.pow 2).mul (hE z hz)
    · have hn:z∉tsupport ψ:=fun h=>hz (hSuppΩ h)
      apply (show ContinuousAt (fun _:Plane=>(0:ℝ)) z from continuousAt_const).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with w hw
      have hzero:ψ w=0:=by
        by_contra h
        exact hw (subset_tsupport ψ h)
      simp [g,hzero]
  have hgcomp:HasCompactSupport g:=by
    apply (isCompact_closedBall c R).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    apply hSupp
    apply subset_tsupport
    intro h
    apply hz
    change ψ z=0 at h
    simp [g,h]
  have hgi:Integrable g volume:=hg.integrable_of_hasCompactSupport hgcomp
  have htrans (k:Plane→ℝ):(∫ p:OrbitPlane,k (microscopicEuclidean p))=∫ z:Plane,k z:=
    microscopicMeasureEquiv_preserving.integral_comp microscopicMeasureEquiv.measurableEmbedding k
  have hleft:(fun p=>φ p^2*(Q₀ p+1/2*conformalDot 1 a a p))=
      fun p=>g (microscopicEuclidean p):=by
    funext p
    by_cases hp:φ p=0
    · have hzero:ψ (microscopicEuclidean p)=0:=hp
      simp [g,hp,hzero]
    · have hpΩ:=hφsub (subset_tsupport φ hp)
      have hd:DifferentiableAt ℝ a (euclideanPlane (microscopicEuclidean p)):=by
        rw [euclideanPlane_micro]
        exact (ha.contDiffAt (hΩ.mem_nhds hpΩ)).differentiableAt (by simp)
      have hdot:=plane_flat_dot hd
      change conformalDot 1 a a (euclideanPlane (microscopicEuclidean p))=gradSq f (microscopicEuclidean p) at hdot
      rw [euclideanPlane_micro,←gradientMagnitude_sq_eq_gradSq] at hdot
      change conformalDot 1 a a p=‖fderiv ℝ f (microscopicEuclidean p)‖^2 at hdot
      unfold g E φ
      rw [euclideanPlane_micro,hdot]
      simp only [Function.comp_apply]
      ring
  have hright:(fun p=>conformalDot 1 φ φ p)=fun p=>‖fderiv ℝ ψ (microscopicEuclidean p)‖^2:=by
    funext p
    have hd:=plane_flat_dot (f:=φ) (z:=microscopicEuclidean p) (hφ.differentiable (by simp) _)
    have he:φ∘euclideanPlane=ψ:=funext fun z=>by
      change ψ (microscopicEuclidean (euclideanPlane z))=ψ z
      rw [microscopicEuclidean_leftInv]
    rw [euclideanPlane_micro,he,←gradientMagnitude_sq_eq_gradSq] at hd
    exact hd
  rw [hleft,hright,htrans g,htrans (fun z=>‖fderiv ℝ ψ z‖^2)] at htest
  have hKsub:K⊆closedBall c R:=closedBall_subset_closedBall (by
    have H:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr (show 0≤(n:ℝ)+1 by positivity))
    simpa using mul_le_mul_of_nonneg_left H hR.le)
  have hKi:IntegrableOn E K volume:=
    (show ContinuousOn E K from fun z hz=>(hE z (hc' (hKsub hz))).continuousWithinAt).integrableOn_compact
      (isCompact_closedBall _ _)
  have hEn(z:Plane):0≤E z:=add_nonneg (hQnonneg _) (div_nonneg (sq_nonneg _) (by norm_num))
  have hgn(z:Plane):0≤g z:=mul_nonneg (sq_nonneg _) (hEn z)
  have hle:(∫z in K,E z)≤∫z,g z:=by
    calc
      _=∫z in K,g z:=setIntegral_congr_fun (isClosed_closedBall.measurableSet) (fun z hz=>by
        have H:ψ z=1:=hOne hz
        simp [g,H])
      _≤_:=setIntegral_le_integral hgi (Eventually.of_forall hgn)
  exact ⟨hKi,Eventually.of_forall hEn,hle.trans (htest.trans (by
    change 2*(∫z,‖fderiv ℝ ψ z‖^2)≤2*D/((n:ℝ)+1)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hEnergy (by norm_num)))⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
