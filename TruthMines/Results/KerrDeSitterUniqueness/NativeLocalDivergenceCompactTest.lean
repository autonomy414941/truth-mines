/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFixedBallNewtonRemainder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalWeakSchauder
import Mathlib.Tactic

/-! # Local strong divergence equations imply the actual compact-test equation

Both the scalar and vector fields are extended only on the compact
support of the test by smooth cutoffs. The scalar second Green identity
and the first coordinate Green identities use the actual Euclidean
Laplacian and divergence. The local equation may hold almost everywhere
(for example off a separately established null radial axis); no such
geometry or forcing estimate is asserted here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Laplacian NNReal
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

/-- Actual global first Green identity for a smooth Euclidean vector
field and a compact smooth scalar test. -/
theorem euclidean_coordDiv_compact_test {n:ℕ}{F:Euclidean n→Euclidean n}
    {φ:Euclidean n→ℝ}(hF:ContDiff ℝ ∞ F)
    (hφ:ContDiff ℝ ∞ φ)(hc:HasCompactSupport φ):
    (∫x,coordDiv F x*φ x)= -(∫x,fderiv ℝ φ x (F x)):=by
  have ht:IsC1TestOn (univ:Set (Euclidean n)) φ:=⟨hφ.of_le (by simp),hc,subset_univ _⟩
  have hT:IsSmoothTestOn (univ:Set (Euclidean n)) φ:=⟨hφ,hc,subset_univ _⟩
  have hFi(i:Fin n):ContDiff ℝ ∞ (fun x=>F x i):=
    (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp hF
  have hi(i:Fin n):Integrable (fun x=>partialDeriv i (fun y=>F y i) x*φ x):=
    (((hFi i).continuous_fderiv (by simp)).clm_apply continuous_const).mul hφ.continuous
      |>.integrable_of_hasCompactSupport hc.mul_left
  have hj(i:Fin n):Integrable (fun x=>F x i*partialDeriv i φ x):=
    ((hFi i).continuous.mul (hT.partialDeriv_test i).1.continuous).integrable_of_hasCompactSupport
      (hT.partialDeriv_test i).2.1.mul_left
  have hdiv:(fun x=>coordDiv F x*φ x)=fun x=>∑i:Fin n,partialDeriv i (fun y=>F y i) x*φ x:=by
    funext x;rw [coordDiv_eq_sum_partial (hF.differentiable (by simp) x),Finset.sum_mul]
  have hpair:(fun x=>fderiv ℝ φ x (F x))=fun x=>∑i:Fin n,F x i*partialDeriv i φ x:=
    funext fun x=>directional_eq_sum φ x (F x)
  rw [hdiv,hpair,integral_finsetSum _ (fun i _=>hi i),integral_finsetSum _ (fun i _=>hj i),←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have H:=ht.integral_mul_fderiv (μ:=volume) ((hFi i).of_le (by simp)) (stdBasis i)
  change (∫x,F x i*partialDeriv i φ x)= -(∫x,partialDeriv i (fun y=>F y i) x*φ x) at H
  linarith

private theorem exists_smooth_vector_ball_extension {n:ℕ}{F:Euclidean n→Euclidean n}
    {c:Euclidean n}{r R:ℝ}(hr:0<r)(hrR:r<R)(hF:ContDiffOn ℝ ∞ F (ball c R)):
    ∃G:Euclidean n→Euclidean n,ContDiff ℝ ∞ G ∧ EqOn G F (closedBall c r) ∧
      EqOn (coordDiv G) (coordDiv F) (ball c r):=by
  let χ:ContDiffBump c:=⟨r,(r+R)/2,hr,by linarith⟩
  let G:=fun x:Euclidean n=>χ x • F x
  have he:EqOn G F (closedBall c r):=by
    intro x hx
    simp [G,χ.one_of_mem_closedBall (show x∈closedBall c χ.rIn from hx)]
  refine ⟨G,?_,he,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx:x∈ball c R
    · exact χ.contDiffAt.smul (hF.contDiffAt (isOpen_ball.mem_nhds hx))
    · have hnot:x∉tsupport χ:=by
        rw [χ.tsupport_eq]
        exact fun h=>hx (mem_ball.mpr ((mem_closedBall.mp h).trans_lt (by dsimp [χ];linarith)))
      apply (contDiffAt_const (c:=(0:Euclidean n))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
      have hχ:χ y=0:=by
        by_contra hn
        exact hy (subset_tsupport (χ:Euclidean n→ℝ) hn)
      simp [G,hχ]
  · intro x hx
    have hev:G=ᶠ[𝓝 x] F:=by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact he (ball_subset_closedBall hy)
    exact TruthMines.Core.Topology.BrouwerDegree.divergence_congr_of_eventuallyEq hev

/-- Actual local strong equation on the inner ball, with a.e. validity
allowed, yields the fixed-ball compact-test equation used by the Newton
remainder. The weak test has support in the inner ball, and the original
cutoff domain for the source terms is the larger ball. -/
theorem local_smooth_poisson_divergence_compact_test {n:ℕ}{R:ℝ}(hR:0<R)
    (c:Euclidean n)(w g k:Euclidean n→ℝ)(F:Euclidean n→Euclidean n)
    (hw:ContDiffOn ℝ ∞ w (ball c R))(hF:ContDiffOn ℝ ∞ F (ball c R))
    (hg:IntegrableOn g (ball c R))(hk:IntegrableOn k (ball c R))
    (hEq:∀ᵐ x ∂volume.restrict (ball c (R/2)),Δ w x=g x+k x+coordDiv F x):
    ∀φ,IsSmoothTestOn (ball c (R/2)) φ→
      (∫x,w x*Δ φ x)=(∫y in ball c R,g y*φ y)+(∫y in ball c R,k y*φ y)-
        ∫y in ball c R,fderiv ℝ φ y (F y):=by
  intro φ hφ
  let U:=ball c (R/2)
  let V:=ball c R
  have hUV:U⊆V:=ball_subset_ball (by linarith)
  obtain ⟨a,ha,haEq,haLap⟩:=exists_smooth_ball_extension (r:=3*R/4) (by positivity) (by linarith) hw
  obtain ⟨G,hG,hGEq,hGDiv⟩:=exists_smooth_vector_ball_extension (r:=3*R/4) (by positivity) (by linarith) hF
  have hsub:U⊆ball c (3*R/4):=ball_subset_ball (by linarith)
  have hφL:=euclidean_laplacian_test hφ
  have hφD(x:Euclidean n)(hx:x∉U)(v:Euclidean n):fderiv ℝ φ x v=0:=by
    rw [(show φ=ᶠ[𝓝 x](fun _=>0) by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
        (show x∉tsupport φ from fun h=>hx (hφ.2.2 h))] with y hy
      exact image_eq_zero_of_notMem_tsupport hy).fderiv_eq]
    simp
  have h1:(∫x,w x*Δ φ x)=∫x,a x*Δ φ x:=by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx:x∈U
    · rw [haEq (ball_subset_closedBall (hsub hx))]
    · rw [hφL.eq_zero_of_notMem hx,mul_zero,mul_zero]
  have h2:(∫x,Δ a x*φ x)=∫y in V,Δ a y*φ y:=by
    rw [←integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx:x∈V
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,hφ.eq_zero_of_notMem (fun h=>hx (hUV h)),mul_zero]
  have hEq':∀ᵐ x ∂volume,x∈U→Δ w x=g x+k x+coordDiv F x:=
    (ae_restrict_iff' measurableSet_ball).mp hEq
  have h3:(∫y in V,Δ a y*φ y)=∫y in V,(g y+k y+coordDiv G y)*φ y:=by
    apply integral_congr_ae
    filter_upwards [hEq'.filter_mono (ae_mono Measure.restrict_le_self)] with x h
    by_cases hx:x∈U
    · rw [haLap (hsub hx),h hx,hGDiv (hsub hx)]
    · rw [hφ.eq_zero_of_notMem hx,mul_zero,mul_zero]
  obtain ⟨M,hMb⟩:=hφ.2.1.isCompact.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
  have hφb(x:Euclidean n):‖φ x‖≤max M 0:=by
    by_cases hx:x∈tsupport φ
    · exact (hMb x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero];positivity
  have hgi:IntegrableOn (fun y=>g y*φ y) V:=
    hg.mul_bdd hφ.1.continuous.aestronglyMeasurable (Eventually.of_forall hφb)
  have hki:IntegrableOn (fun y=>k y*φ y) V:=
    hk.mul_bdd hφ.1.continuous.aestronglyMeasurable (Eventually.of_forall hφb)
  have hdc:Continuous (coordDiv G):=by
    rw [show coordDiv G=fun x=>∑i:Fin n,partialDeriv i (fun y=>G y i) x from
      funext fun x=>coordDiv_eq_sum_partial (hG.differentiable (by simp) x)]
    exact continuous_finsetSum _ fun i _=>
      (((EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp hG).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdi:Integrable (fun y=>coordDiv G y*φ y):=(hdc.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left
  have h4:(∫y in V,coordDiv G y*φ y)=∫y,coordDiv G y*φ y:=by
    rw [←integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx:x∈V
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,hφ.eq_zero_of_notMem (fun h=>hx (hUV h)),mul_zero]
  have h5:(∫y,fderiv ℝ φ y (G y))=∫y in V,fderiv ℝ φ y (F y):=by
    rw [←integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx:x∈U
    · rw [hGEq (ball_subset_closedBall (hsub hx)),indicator_of_mem (hUV hx)]
    · rw [hφD x hx (G x)]
      by_cases hx':x∈V
      · rw [indicator_of_mem hx',hφD x hx (F x)]
      · rw [indicator_of_notMem hx']
  calc
    _=∫x,a x*Δ φ x:=h1
    _=∫x,Δ a x*φ x:=
      euclideanWeakSchauder_integral_green_second (ha.of_le (by simp)) (hφ.1.of_le (by simp)) hφ.2.1
    _=∫y in V,Δ a y*φ y:=h2
    _=∫y in V,(g y+k y+coordDiv G y)*φ y:=h3
    _=(∫y in V,g y*φ y)+(∫y in V,k y*φ y)+∫y in V,coordDiv G y*φ y:=by
      simp only [add_mul]
      change (∫y in V,(((fun y=>g y*φ y)+(fun y=>k y*φ y))+(fun y=>coordDiv G y*φ y)) y)=_
      rw [integral_add' (hgi.add hki) hdi.integrableOn,integral_add' hgi hki]
    _=_:=by rw [h4,euclidean_coordDiv_compact_test hG hφ.1 hφ.2.1,h5];ring

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
