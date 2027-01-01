/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanHarmonicMean
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Tactic

/-! # Local Weyl lemma in actual Euclidean coordinates

For a genuinely locally integrable weakly harmonic scalar, compactly
supported smooth convolutions are harmonic on an interior neighborhood.
A fixed radial mean reproduces each of these regularizations. Associativity
of convolution and the native a.e. approximate identity then identify
the original scalar almost everywhere with a single smooth harmonic
representative. No smoothness of the original weak solution is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function ContinuousLinearMap
open scoped Topology ContDiff ENNReal RealInnerProductSpace Laplacian Convolution Pointwise
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

variable {n:ℕ}

section Convolution
variable {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]

/-- The actual Lebesgue convolution with a scalar first factor. -/
def euclideanConvolution (f:Euclidean n→ℝ)(g:Euclidean n→F)(x:Euclidean n):F:=
  ∫ y,f y • g (x-y)

theorem euclideanConvolution_eq (f:Euclidean n→ℝ)(g:Euclidean n→F):
    euclideanConvolution f g=f ⋆[lsmul ℝ ℝ,volume] g:=rfl

theorem euclideanConvolution_smooth {f:Euclidean n→ℝ}{g:Euclidean n→F}
    (hf:LocallyIntegrable f volume)(hg:ContDiff ℝ ∞ g)(hc:HasCompactSupport g):
    ContDiff ℝ ∞ (euclideanConvolution f g):=by
  rw [euclideanConvolution_eq]
  exact hc.contDiff_convolution_right _ hf hg

theorem euclideanConvolution_fderiv {f:Euclidean n→ℝ}{g:Euclidean n→F}
    (hf:LocallyIntegrable f volume)(hg:ContDiff ℝ ∞ g)(hc:HasCompactSupport g):
    fderiv ℝ (euclideanConvolution f g)=euclideanConvolution f (fderiv ℝ g):=by
  funext x
  have h:=hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ (E:=F)) hf (hg.of_le (by simp)) x
  rw [euclideanConvolution_eq,h.fderiv]
  rfl

theorem euclideanConvolution_integrable {f:Euclidean n→ℝ}{g:Euclidean n→F}
    (hf:LocallyIntegrable f volume)(hg:Continuous g)(hc:HasCompactSupport g)(x:Euclidean n):
    Integrable (fun y=>f y • g (x-y)):=
  hc.convolutionExists_right (lsmul ℝ ℝ (E:=F)) hf hg x

end Convolution

theorem euclideanConvolution_scalar_swap (f g:Euclidean n→ℝ):
    euclideanConvolution f g=euclideanConvolution g f:=by
  funext x
  change (f ⋆[lsmul ℝ ℝ,volume] g) x=_
  rw [convolution_lsmul_swap]
  unfold euclideanConvolution
  apply integral_congr_ae
  filter_upwards with y
  simp [smul_eq_mul,mul_comm]

private theorem euclidean_laplacian_trace (f:Euclidean n→ℝ)(x:Euclidean n):
    Δ f x=∑i:Fin n,fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ i):=by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [←bilinearIteratedFDerivTwo_eq_iteratedFDeriv,bilinearIteratedFDerivTwo]

/-- Differentiating the genuine compact-kernel convolution twice in
its smooth factor gives its actual pointwise Laplacian. -/
theorem euclideanConvolution_laplacian {f g:Euclidean n→ℝ}
    (hf:LocallyIntegrable f volume)(hg:ContDiff ℝ ∞ g)(hc:HasCompactSupport g):
    Δ (euclideanConvolution f g)=euclideanConvolution f (Δ g):=by
  have hg₁:ContDiff ℝ ∞ (fderiv ℝ g):=hg.fderiv_right (by simp)
  have hg₂:ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ g)):=hg₁.fderiv_right (by simp)
  funext x
  rw [euclidean_laplacian_trace,euclideanConvolution_fderiv hf hg hc,
    euclideanConvolution_fderiv hf hg₁ (hc.fderiv ℝ)]
  change (∑i:Fin n,euclideanConvolution f (fderiv ℝ (fderiv ℝ g)) x
    (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ i))=
    ∫y,f y • Δ g (x-y)
  simp only [euclidean_laplacian_trace,Finset.smul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    unfold euclideanConvolution
    have hi:=euclideanConvolution_integrable hf hg₂.continuous ((hc.fderiv ℝ).fderiv ℝ) x
    rw [ContinuousLinearMap.integral_apply hi]
    rw [ContinuousLinearMap.integral_apply (hi.apply_continuousLinearMap (EuclideanSpace.basisFun (Fin n) ℝ i))]
    simp only [smul_apply]
  · intro i _
    exact ((euclideanConvolution_integrable hf hg₂.continuous
      ((hc.fderiv ℝ).fderiv ℝ) x).apply_continuousLinearMap
        (EuclideanSpace.basisFun (Fin n) ℝ i)).apply_continuousLinearMap
          (EuclideanSpace.basisFun (Fin n) ℝ i)

/-- The actual Laplacian of a compact smooth test is another such test
on the same open set, with no enlarged support. -/
theorem euclidean_laplacian_test {U:Set (Euclidean n)}{φ:Euclidean n→ℝ}
    (hφ:IsSmoothTestOn U φ):IsSmoothTestOn U (Δ φ):=by
  have h0:IsSmoothTestOn (tsupport φ) φ:=⟨hφ.1,hφ.2.1,Subset.rfl⟩
  have hsub:tsupport (Δ φ)⊆tsupport φ:=by
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra H
    apply hx
    rw [euclidean_laplacian_eq_sum hφ.1]
    exact Finset.sum_eq_zero fun i _=>((h0.partialDeriv_test i).partialDeriv_test i).eq_zero_of_notMem H
  exact ⟨euclidean_laplacian_smooth hφ.1,
    hφ.2.1.of_isClosed_subset isClosed_closure hsub,hsub.trans hφ.2.2⟩

/-- The true distributional harmonic identity turns into the literal
pointwise harmonic equation for compact-kernel regularizations whose
translated support lies in the weak equation domain. -/
theorem euclideanConvolution_weak_harmonic
    {U:Set (Euclidean n)}{f g:Euclidean n→ℝ}(hf:LocallyIntegrable f volume)
    (hweak:∀φ,IsSmoothTestOn U φ→(∫x,f x*Δ φ x)=0)
    (hg:ContDiff ℝ ∞ g){r:ℝ}(hs:tsupport g⊆closedBall (0:Euclidean n) r)
    (x:Euclidean n)(hsub:closedBall x r⊆U):
    Δ (euclideanConvolution f g) x=0:=by
  have hc:HasCompactSupport g:=(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hs
  let φ:=fun y=>g (x-y)
  have hφ:ContDiff ℝ ∞ φ:=hg.comp (contDiff_const.sub contDiff_id)
  have hφs:tsupport φ⊆closedBall x r:=by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have h:=hs (subset_tsupport g hy)
    simpa [mem_closedBall,dist_eq_norm,norm_sub_rev] using h
  have hφc:HasCompactSupport φ:=(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hφs
  have H:=hweak φ ⟨hφ,hφc,hφs.trans hsub⟩
  rw [euclideanConvolution_laplacian hf hg hc]
  unfold euclideanConvolution
  change (∫y,f y*Δ g (x-y))=0
  have E:(fun y=>Δ φ y)=(fun y=>Δ g (x-y)):=
    funext (euclidean_laplacian_reflect_translate hg x)
  simpa only [E] using H

private theorem euclideanConvolution_assoc_smooth
    {f g k:Euclidean n→ℝ}(hf:Integrable f)(hg:Continuous g)(hgc:HasCompactSupport g)
    (hk:Continuous k)(hkc:HasCompactSupport k):
    euclideanConvolution (euclideanConvolution f g) k=euclideanConvolution f (euclideanConvolution g k):=by
  let G:=fun x:Euclidean n=>‖g x‖
  let K:=fun x:Euclidean n=>‖k x‖
  have hG:Continuous G:=hg.norm
  have hK:Continuous K:=hk.norm
  have hGc:HasCompactSupport G:=hgc.norm
  have hKc:HasCompactSupport K:=hkc.norm
  have hGKc:HasCompactSupport (G ⋆[mul ℝ ℝ,volume] K):=by
    apply HasCompactSupport.of_support_subset_isCompact (IsCompact.add hGc hKc)
    exact (support_convolution_subset (mul ℝ ℝ)).trans (Set.add_subset_add subset_closure subset_closure)
  have hGK:Continuous (G ⋆[mul ℝ ℝ,volume] K):=
    hKc.continuous_convolution_right _ hG.locallyIntegrable hK
  funext x
  change ((f ⋆[lsmul ℝ ℝ,volume] g) ⋆[lsmul ℝ ℝ,volume] k) x=
    (f ⋆[lsmul ℝ ℝ,volume] g ⋆[lsmul ℝ ℝ,volume] k) x
  apply convolution_assoc (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ)
    (fun a b c:ℝ=>by simp [smul_eq_mul,mul_assoc]) hf.aestronglyMeasurable
    hg.aestronglyMeasurable hk.aestronglyMeasurable
  · exact Eventually.of_forall (hgc.convolutionExists_right _ hf.locallyIntegrable hg)
  · exact Eventually.of_forall (hKc.convolutionExists_right _ hG.locallyIntegrable hK)
  · exact hGKc.convolutionExists_right _ hf.norm.locallyIntegrable hGK x

private def weakWeylMollifier (n:ℕ)(R:ℝ)(hR:0<R)(j:ℕ):ContDiffBump (0:Euclidean n):=
  stdMollifier (R/((j:ℝ)+1)) (div_pos hR (by positivity))

private theorem weakWeylMollifier_radius (R:ℝ)(hR:0<R)(j:ℕ):
    (weakWeylMollifier n R hR j).rOut≤R:=by
  change R/((j:ℝ)+1)≤R
  exact div_le_self hR.le (by linarith [Nat.cast_nonneg (α:=ℝ) j])

private theorem weakWeylMollifier_radius_limit (R:ℝ)(hR:0<R):
    Tendsto (fun j=>(weakWeylMollifier n R hR j).rOut) atTop (𝓝 0):=by
  have hi:=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  simpa [weakWeylMollifier,stdMollifier,div_eq_mul_inv] using tendsto_const_nhds.mul hi

private theorem euclideanConvolution_normed_eq_mollify (φ:ContDiffBump (0:Euclidean n))
    (f:Euclidean n→ℝ):
    euclideanConvolution f (φ.normed volume)=mollify φ f:=by
  rw [euclideanConvolution_scalar_swap]
  rfl

/-- Local Weyl lemma: an integrable weakly harmonic scalar on a genuine
four-radius ball has an a.e. equal smooth harmonic representative on
the interior ball. No weak first derivative or continuous representative
is assumed. The radius margin is only for compact-support localization.
This includes dimension one as well as all higher finite dimensions. -/
theorem weak_harmonic_local_smooth_representative (hn:0<n)
    {R:ℝ}(hR:0<R)(c:Euclidean n)(u:Euclidean n→ℝ)
    (hu:IntegrableOn u (ball c (4*R)))
    (hweak:∀φ,IsSmoothTestOn (ball c (4*R)) φ→(∫x,u x*Δ φ x)=0):
    ∃v:Euclidean n→ℝ,ContDiff ℝ ∞ v∧
      u=ᵐ[volume.restrict (ball c R)]v∧∀x∈ball c R,Δ v x=0:=by
  let U:=ball c (4*R)
  let f:=U.indicator u
  have hf:Integrable f:=(integrable_indicator_iff measurableSet_ball).mpr hu
  have hweakf:∀φ,IsSmoothTestOn U φ→(∫x,f x*Δ φ x)=0:=by
    intro φ hφ
    rw [←hweak φ hφ]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx:x∈U
    · simp [f,hx]
    · rw [(euclidean_laplacian_test hφ).eq_zero_of_notMem hx,mul_zero,mul_zero]
  let κ:=euclideanRadialKernel (n:=n) R
  have hκs:ContDiff ℝ ∞ κ:=euclideanRadialKernel_smooth R
  have hκc:HasCompactSupport κ:=euclideanRadialKernel_compact hR
  let v:=euclideanConvolution f κ
  have hv:ContDiff ℝ ∞ v:=euclideanConvolution_smooth hf.locallyIntegrable hκs hκc
  have hsub(x:Euclidean n)(hx:x∈ball c (2*R)):closedBall x R⊆U:=by
    intro y hy
    have HD:=dist_triangle y x c
    rw [mem_closedBall] at hy
    rw [mem_ball] at hx
    change dist y c<4*R
    linarith
  have hvLap:∀x∈ball c R,Δ v x=0:=by
    intro x hx
    exact euclideanConvolution_weak_harmonic hf.locallyIntegrable hweakf hκs
      (euclideanRadialKernel_support hR) x (hsub x (ball_subset_ball (by linarith) hx))
  let bump:=weakWeylMollifier n R hR
  let F:=fun j=>euclideanConvolution f ((bump j).normed volume)
  have hFs(j:ℕ):ContDiff ℝ ∞ (F j):=
    euclideanConvolution_smooth hf.locallyIntegrable (bump j).contDiff_normed (bump j).hasCompactSupport_normed
  have hFL(j:ℕ):∀x∈ball c (2*R),Δ (F j) x=0:=by
    intro x hx
    apply euclideanConvolution_weak_harmonic hf.locallyIntegrable hweakf (bump j).contDiff_normed
      (r:=(bump j).rOut) ?_ x
    · exact (closedBall_subset_closedBall (weakWeylMollifier_radius R hR j)).trans (hsub x hx)
    · rw [(bump j).tsupport_normed_eq]
  have hmean(j:ℕ)(x:Euclidean n)(hx:x∈ball c R):
      euclideanConvolution (F j) κ x=F j x:=by
    have hball:ball x R⊆ball c (2*R):=by
      intro y hy
      have HD:=dist_triangle y x c
      rw [mem_ball] at hy hx ⊢
      linarith
    have H:=euclideanRadialKernel_harmonic_mean_at hn hR (hFs j) x
      (fun y hy=>hFL j y (hball hy))
    rw [euclideanConvolution_scalar_swap]
    simpa [euclideanConvolution,smul_eq_mul,mul_comm,κ] using H
  have hAssoc(j:ℕ):
      euclideanConvolution (F j) κ=mollify (bump j) v:=by
    rw [←euclideanConvolution_normed_eq_mollify]
    change euclideanConvolution (euclideanConvolution f ((bump j).normed volume)) κ=
      euclideanConvolution (euclideanConvolution f κ) ((bump j).normed volume)
    rw [euclideanConvolution_assoc_smooth hf (bump j).continuous_normed (bump j).hasCompactSupport_normed
      hκs.continuous hκc,
      euclideanConvolution_assoc_smooth hf hκs.continuous hκc
        (bump j).continuous_normed (bump j).hasCompactSupport_normed,
      euclideanConvolution_scalar_swap ((bump j).normed volume) κ]
  have hlim:=weakWeylMollifier_radius_limit (n:=n) R hR
  have hratio:∀ᶠ j in atTop,(bump j).rOut≤2*(bump j).rIn:=by
    filter_upwards with j
    change R/((j:ℝ)+1)≤2*(R/((j:ℝ)+1)/2)
    linarith
  have hae:=ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ:=volume) hlim hratio hf.locallyIntegrable
  refine ⟨v,hv,?_,hvLap⟩
  filter_upwards [ae_restrict_of_ae hae,ae_restrict_mem measurableSet_ball] with x hx hxb
  have hF:Tendsto (fun j=>F j x) atTop (𝓝 (f x)):=by
    apply hx.congr'
    filter_upwards with j
    exact (congrFun (euclideanConvolution_normed_eq_mollify (bump j) f) x).symm
  have hV:Tendsto (fun j=>mollify (bump j) v x) atTop (𝓝 (v x)):=
    ContDiffBump.convolution_tendsto_right_of_continuous (μ:=volume) hlim hv.continuous x
  have hFV:Tendsto (fun j=>F j x) atTop (𝓝 (v x)):=by
    apply hV.congr'
    filter_upwards with j
    rw [←congrFun (hAssoc j) x,hmean j x hxb]
  have H:=tendsto_nhds_unique hF hFV
  have hxU:x∈U:=ball_subset_ball (by linarith) hxb
  change f x=v x at H
  simpa only [f,indicator_of_mem hxU] using H

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
