/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWhitneyCutoff
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerCutoff

/-! # Native logarithmic-density Whitney comparison

The genuine logarithmic-corner cutoff energy identity gives the
uniform local ball Dirichlet bound: the scaled test equals one on
the triple disk and has fixed planar Dirichlet integral. Apply the
proved Whitney chain on the actual logarithmic half-strip.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def logCornerLogDensityPlane (S:Space)(T:GlobalTwist S)(left north:Bool)(r0:ℝ)(z:Plane):ℝ :=
  Real.log (logCornerR S T left north r0 (euclideanPlane z))

private theorem plane_flat_dot {f:OrbitPlane→ℝ}{z:Plane}
    (hf:DifferentiableAt ℝ f (euclideanPlane z)):
    conformalDot 1 f f (euclideanPlane z)=gradSq (f∘euclideanPlane) z:=by
  unfold gradSq
  simp_rw [plane_partial hf]
  simp only [Fin.sum_univ_two]
  change (1:ℝ)⁻¹^2*(orbD 0 f (euclideanPlane z)*orbD 0 f (euclideanPlane z))+
    orbD 1 f (euclideanPlane z)*orbD 1 f (euclideanPlane z)=_
  ring

private theorem euclideanPlane_micro (p:OrbitPlane):euclideanPlane (microscopicEuclidean p)=p:=by
  rw [←microscopicMeasureEquiv_symm_apply,←microscopicMeasureEquiv_apply]
  exact microscopicMeasureEquiv.symm_apply_apply p

private theorem actual_logcorner_smooth (S:Space)(T:GlobalTwist S)(left north:Bool)(r0:ℝ):
    ContDiffOn ℝ ∞ (fun p=>Real.log (logCornerR S T left north r0 p))
      ((logCornerMap S.μ left north r0) ⁻¹' Exterior):=
  (logCornerR_smooth S T left north r0).contDiffOn.log
    (fun _p hp=>(logCornerR_pos S T left north r0 hp).ne')

private theorem logcorner_strip_inside (S:Space)(left north:Bool){r0:ℝ}
    (hr0:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi):
    whitneyStrip 0 (Real.pi/2)⊆
      euclideanPlane ⁻¹' ((logCornerMap S.μ left north r0) ⁻¹' Exterior):=by
  intro z hz
  exact logCornerMap_interior S.μ_pos hr0 hrx hry left north hz.1.le ⟨hz.2.1,hz.2.2⟩

private theorem continuousAt_gradSq {f:Plane→ℝ}{z:Plane}(hf:ContDiffAt ℝ ∞ f z):
    ContinuousAt (gradSq f) z:=by
  unfold gradSq
  have h (i:Fin 2):ContinuousAt (partialDeriv i f) z :=
    ((hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).continuousAt
  simp only [Fin.sum_univ_two]
  exact ((h 0).pow 2).add ((h 1).pow 2)

/-- The actual Caccioppoli test provides the same scale-free energy
bound on every strictly interior log-corner ball. -/
theorem logCornerWhitney_energy (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr0:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)
    (c:Plane){R:ℝ}(hR:0<R)(hball:ball c (4*R)⊆whitneyStrip 0 (Real.pi/2)):
    diskDirichletEnergy (logCornerLogDensityPlane S T left north r0) c R≤4*whitneyCutoffEnergy:=by
  let Ω: Set OrbitPlane := (logCornerMap S.μ left north r0) ⁻¹' Exterior
  let Ω₂: Set Plane := euclideanPlane ⁻¹' Ω
  let a:OrbitPlane→ℝ := fun p=>Real.log (logCornerR S T left north r0 p)
  let f:Plane→ℝ := logCornerLogDensityPlane S T left north r0
  let Q:OrbitPlane→ℝ := logCornerQ S left north r0
  let ψ:Plane→ℝ := whitneyCutoff c R
  let φ:OrbitPlane→ℝ := ψ∘microscopicEuclidean
  have hΩ:IsOpen Ω:=(isOpen_Ioo.prod isOpen_Ioo : IsOpen Exterior).preimage
    (logCornerMap_smooth S.μ left north r0).continuous
  have hΩ₂:IsOpen Ω₂:=hΩ.preimage euclideanPlane.continuous
  have hball':ball c (4*R)⊆Ω₂:=hball.trans (logcorner_strip_inside S left north hr0 hrx hry)
  have ha:ContDiffOn ℝ ∞ a Ω:=actual_logcorner_smooth S T left north r0
  have hf:ContDiffOn ℝ ∞ f Ω₂:=ha.comp euclideanPlane.contDiff.contDiffOn (fun _ h=>h)
  have hψ:=whitneyCutoff_smooth c R
  have hφ:ContDiff ℝ ∞ φ:=hψ.comp microscopicEuclidean_smooth
  have hSupp:tsupport ψ⊆closedBall c ((7/2)*R):=whitneyCutoff_support c hR
  have hSuppΩ:tsupport ψ⊆Ω₂:=hSupp.trans ((closedBall_subset_ball (by linarith : (7/2)*R<4*R)).trans hball')
  have hφSupp:tsupport φ⊆microscopicEuclidean ⁻¹' closedBall c ((7/2)*R):=by
    apply closure_minimal ?_ (isClosed_closedBall.preimage microscopicEuclidean_smooth.continuous)
    intro p hp
    exact hSupp (subset_tsupport ψ hp)
  have hcompact:IsCompact (microscopicEuclidean ⁻¹' closedBall c ((7/2)*R)):=by
    rw [show microscopicEuclidean ⁻¹' closedBall c ((7/2)*R)=
      euclideanPlane '' closedBall c ((7/2)*R) by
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
  have hφsub':tsupport φ⊆Ω:=by
    intro p hp
    have h:=hball' (closedBall_subset_ball (by linarith : (7/2)*R<4*R) (hφSupp hp))
    simpa [Ω₂,euclideanPlane_micro] using h
  have htest:=logCorner_cutoff_energy S T left north hr0 hφ hφcomp hφsub'
  change (∫ p,φ p^2*(Q p+1/2*conformalDot 1 a a p))≤
    2*∫ p,conformalDot 1 φ φ p at htest
  let g:Plane→ℝ:=fun z=>ψ z^2*(Q (euclideanPlane z)+1/2*gradSq f z)
  have hQnonneg (p:OrbitPlane):0≤Q p:=by
    dsimp [Q,logCornerQ]
    exact (mul_pos (mul_pos (by norm_num) S.Λ_pos) (Real.exp_pos _)).le
  have hQ:Continuous Q:=by
    have hσ:ContDiff ℝ ∞ (logCornerSigma S left north r0):=
      (S.a_smooth.comp (logCornerMap_smooth S.μ left north r0)).add (logCorner_logRadius_smooth hr0)
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hσ.continuous))
  have hg:Continuous g:=by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz:z∈Ω₂
    · have hfg:=continuousAt_gradSq (hf.contDiffAt (hΩ₂.mem_nhds hz))
      exact ((hψ.continuous.continuousAt).pow 2).mul
        ((hQ.comp euclideanPlane.continuous).continuousAt.add (continuousAt_const.mul hfg))
    · have hn:z∉tsupport ψ:=fun h=>hz (hSuppΩ h)
      apply (show ContinuousAt (fun _:Plane=>(0:ℝ)) z from continuousAt_const).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with w hw
      have hzero:ψ w=0:=by
        by_contra h
        exact hw (subset_tsupport ψ h)
      simp [g,hzero]
  have hgcomp:HasCompactSupport g:=by
    apply (isCompact_closedBall c ((7/2)*R)).of_isClosed_subset isClosed_closure
    apply closure_minimal ?_ isClosed_closedBall
    intro z hz
    apply hSupp
    apply subset_tsupport
    intro h
    apply hz
    simp [g,h]
  have hgi:Integrable g volume:=hg.integrable_of_hasCompactSupport hgcomp
  have htrans (k:Plane→ℝ):(∫ p:OrbitPlane,k (microscopicEuclidean p))=∫ z:Plane,k z:=
    microscopicMeasureEquiv_preserving.integral_comp microscopicMeasureEquiv.measurableEmbedding k
  have hleft:(fun p=>φ p^2*(Q p+1/2*conformalDot 1 a a p))=
      fun p=>g (microscopicEuclidean p):=by
    funext p
    by_cases hp:φ p=0
    · have hzero:ψ (microscopicEuclidean p)=0:=hp
      simp [g,hp,hzero]
    · have hpΩ:=hφsub' (subset_tsupport φ hp)
      have hd: DifferentiableAt ℝ a (euclideanPlane (microscopicEuclidean p)):=by
        rw [euclideanPlane_micro]
        exact (ha.contDiffAt (hΩ.mem_nhds hpΩ)).differentiableAt (by simp)
      have hdot:=plane_flat_dot hd
      have he:f=a∘euclideanPlane:=rfl
      rw [←he,euclideanPlane_micro] at hdot
      unfold g φ
      rw [euclideanPlane_micro,hdot]
      rfl
  have hright:(fun p=>conformalDot 1 φ φ p)=fun p=>gradSq ψ (microscopicEuclidean p):=by
    funext p
    have hd:=plane_flat_dot (f:=φ) (z:=microscopicEuclidean p) (hφ.differentiable (by simp) _)
    have he:φ∘euclideanPlane=ψ:=funext fun z=>by
      change ψ (microscopicEuclidean (euclideanPlane z))=ψ z
      rw [microscopicEuclidean_leftInv]
    rwa [euclideanPlane_micro,he] at hd
  rw [hleft,hright,htrans g,htrans (gradSq ψ),whitneyCutoff_energy c hR] at htest
  have hfi:IntegrableOn (gradSq f) (ball c (3*R)):=by
    have hc:ContinuousOn (gradSq f) (closedBall c (3*R)):=by
      intro z hz
      exact (continuousAt_gradSq (hf.contDiffAt (hΩ₂.mem_nhds
        (hball' (closedBall_subset_ball (by linarith : 3*R<4*R) hz))))).continuousWithinAt
    exact (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hn (z:Plane):0≤g z:=by
    dsimp [g]
    exact mul_nonneg (sq_nonneg _) (add_nonneg (hQnonneg _) (mul_nonneg (by norm_num) (by
      unfold gradSq
      exact Finset.sum_nonneg fun _ _=>sq_nonneg _)))
  have hle:(∫ z in ball c (3*R),gradSq f z)≤∫ z:Plane,2*g z:=by
    calc
      _≤∫ z in ball c (3*R),2*g z:=by
        apply setIntegral_mono_on hfi ((hgi.const_mul 2).integrableOn) measurableSet_ball
        intro z hz
        have h1:ψ z=1:=whitneyCutoff_one c hR hz
        dsimp [g]
        rw [h1]
        linarith [hQnonneg (euclideanPlane z)]
      _≤_:=by
        apply setIntegral_le_integral (hgi.const_mul 2)
        exact Filter.Eventually.of_forall fun z=>mul_nonneg (by norm_num) (hn z)
  rw [diskDirichletEnergy_eq_gradSq]
  rw [integral_const_mul] at hle
  exact hle.trans (by linarith)

-- The log-window bound is stated only for the actual interior range
-- of the logarithmic coordinates.
theorem logCornerWhitney_side_mean_bound (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    {r0:ℝ}(hr0:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi):
    ∀t t₀ h,Real.pi/2≤t→Real.pi/2≤t₀→0<h→h≤(Real.pi/2)/4→
      |whitneySideMean (logCornerLogDensityPlane S T left north r0) upper (Real.pi/2) t h-
        whitneySideMean (logCornerLogDensityPlane S T left north r0) upper (Real.pi/2) t₀ ((Real.pi/2)/4)|≤
      whitneyChainConstant (4*whitneyCutoffEnergy)*
        (1+|Real.log (h/(Real.pi/2))|+|t-t₀|/(Real.pi/2)):=by
  have hf:ContDiffOn ℝ ∞ (logCornerLogDensityPlane S T left north r0) (whitneyStrip 0 (Real.pi/2)):=
    ((actual_logcorner_smooth S T left north r0).comp euclideanPlane.contDiff.contDiffOn
      (fun _ h=>h)).mono (logcorner_strip_inside S left north hr0 hrx hry)
  have h:=whitneySideMean_log_bound (E:=4*whitneyCutoffEnergy)
    (logCornerLogDensityPlane S T left north r0) upper (by positivity : 0<Real.pi/2) hf
    (fun c R hR hball=>logCornerWhitney_energy S T left north hr0 hrx hry c hR hball)
  simpa using h

/-- The same universal constant for the actual lower-edge means. -/
theorem logCornerWhitney_mean_bound (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr0:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi):
    ∀t t₀ h,Real.pi/2≤t→Real.pi/2≤t₀→0<h→h≤(Real.pi/2)/4→
      |whitneyMean (logCornerLogDensityPlane S T left north r0) t h-
        whitneyMean (logCornerLogDensityPlane S T left north r0) t₀ ((Real.pi/2)/4)|≤
      whitneyChainConstant (4*whitneyCutoffEnergy)*
        (1+|Real.log (h/(Real.pi/2))|+|t-t₀|/(Real.pi/2)):=
  logCornerWhitney_side_mean_bound S T left north false hr0 hrx hry

/-- Both actual boundary chains compare with a single fixed middle
disk mean, with a universal constant independent of the spacetime,
density scale, center translation, local height, and corner. -/
theorem logCornerWhitney_common_reference_bound (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    {r0:ℝ}(hr0:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi):
    ∀t t₀ h,Real.pi/2≤t→Real.pi/2≤t₀→0<h→h≤(Real.pi/2)/4→
      |whitneySideMean (logCornerLogDensityPlane S T left north r0) upper (Real.pi/2) t h-
        whitneyMean (logCornerLogDensityPlane S T left north r0) t₀ ((Real.pi/2)/4)|≤
      whitneyCommonConstant (4*whitneyCutoffEnergy)*
        (1+|Real.log (h/(Real.pi/2))|+|t-t₀|/(Real.pi/2)):=by
  have hf:ContDiffOn ℝ ∞ (logCornerLogDensityPlane S T left north r0) (whitneyStrip 0 (Real.pi/2)):=
    ((actual_logcorner_smooth S T left north r0).comp euclideanPlane.contDiff.contDiffOn
      (fun _ h=>h)).mono (logcorner_strip_inside S left north hr0 hrx hry)
  have h:=whitneySideMean_common_reference_bound (E:=4*whitneyCutoffEnergy)
    (logCornerLogDensityPlane S T left north r0) upper (by positivity : 0<Real.pi/2) hf
    (fun c R hR hball=>logCornerWhitney_energy S T left north hr0 hrx hry c hR hball)
  simpa using h

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
