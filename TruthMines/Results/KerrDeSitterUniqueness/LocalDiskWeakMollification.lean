/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskMollifiedDerivatives
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! # Mollification of weakly superharmonic locally integrable fields

The derivative identities for the actual compact-kernel convolution
only need local integrability of the first factor. Test the weak
distributional sign against the translated reflected nonnegative
kernel. Translation preserves the given almost-everywhere period.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Metric Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Convolution
open TruthMines.Core.Analysis.EllipticRegularity
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def WeaklySuperharmonic (v:Plane→ℝ):Prop :=
  ∀ φ:Plane→ℝ,IsSmoothTestOn univ φ→(∀x,0≤φ x)→
    (∫ x,v x*Laplacian.laplacian φ x)≤0

section Convolution
variable {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]

theorem diskConvolution_smooth_locallyIntegrable {f:Plane→ℝ}{g:Plane→F}
    (hf:LocallyIntegrable f volume)(hg:ContDiff ℝ ∞ g)(hc:HasCompactSupport g):
    ContDiff ℝ ∞ (diskConvolution f g):=by
  rw [diskConvolution_eq]
  exact hc.contDiff_convolution_right _ hf hg

theorem diskConvolution_fderiv_locallyIntegrable {f:Plane→ℝ}{g:Plane→F}
    (hf:LocallyIntegrable f volume)(hg:ContDiff ℝ ∞ g)(hc:HasCompactSupport g):
    fderiv ℝ (diskConvolution f g)=diskConvolution f (fderiv ℝ g):=by
  funext x
  have h:=hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ (E:=F)) hf (hg.of_le (by simp)) x
  rw [diskConvolution_eq,h.fderiv]
  rfl

theorem diskConvolution_integrable_locallyIntegrable {f:Plane→ℝ}{g:Plane→F}
    (hf:LocallyIntegrable f volume)(hg:Continuous g)(hc:HasCompactSupport g)(x:Plane):
    Integrable (fun y=>f y • g (x-y)) :=
  hc.convolutionExists_right (lsmul ℝ ℝ (E:=F)) hf hg x
end Convolution

theorem diskConvolution_laplacian_locallyIntegrable {f g:Plane→ℝ}
    (hf:LocallyIntegrable f volume)(hg:ContDiff ℝ ∞ g)(hc:HasCompactSupport g):
    Laplacian.laplacian (diskConvolution f g)=diskConvolution f (Laplacian.laplacian g):=by
  have hg₁:ContDiff ℝ ∞ (fderiv ℝ g):=hg.fderiv_right (by simp)
  have hg₂:ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ g)):=hg₁.fderiv_right (by simp)
  funext x
  rw [diskLaplacian_trace,diskConvolution_fderiv_locallyIntegrable hf hg hc,
    diskConvolution_fderiv_locallyIntegrable hf hg₁ (hc.fderiv ℝ)]
  change (∑ i:Fin 2,diskConvolution f (fderiv ℝ (fderiv ℝ g)) x
    (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i))=
      ∫ y,f y • Laplacian.laplacian g (x-y)
  simp only [diskLaplacian_trace,Finset.smul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    unfold diskConvolution
    have hi:=diskConvolution_integrable_locallyIntegrable hf hg₂.continuous ((hc.fderiv ℝ).fderiv ℝ) x
    rw [ContinuousLinearMap.integral_apply hi]
    rw [ContinuousLinearMap.integral_apply (hi.apply_continuousLinearMap (EuclideanSpace.basisFun (Fin 2) ℝ i))]
    simp only [smul_apply]
  · intro i _
    exact ((diskConvolution_integrable_locallyIntegrable hf hg₂.continuous
      ((hc.fderiv ℝ).fderiv ℝ) x).apply_continuousLinearMap
      (EuclideanSpace.basisFun (Fin 2) ℝ i)).apply_continuousLinearMap
      (EuclideanSpace.basisFun (Fin 2) ℝ i)

private theorem laplacian_comp_neg (g:Plane→ℝ)(hg:ContDiff ℝ ∞ g)(y:Plane):
    Laplacian.laplacian (fun z=>g (-z)) y=Laplacian.laplacian g (-y):=by
  let L:Plane→L[ℝ]Plane := -ContinuousLinearMap.id ℝ Plane
  change Laplacian.laplacian (g ∘ (L : Plane→Plane)) y=_
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 2) ℝ),L.iteratedFDeriv_comp_right hg y (i:=2) (by simp)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,L,neg_apply,
    ContinuousLinearMap.id_apply]
  rw [show (![EuclideanSpace.basisFun (Fin 2) ℝ i,EuclideanSpace.basisFun (Fin 2) ℝ i]:
      Fin 2→Plane)=fun _=>EuclideanSpace.basisFun (Fin 2) ℝ i by funext j; fin_cases j <;> rfl]
  have h:= (iteratedFDeriv ℝ 2 g (-y)).map_smul_univ
    (fun _:Fin 2=>(-1:ℝ)) (fun _=>EuclideanSpace.basisFun (Fin 2) ℝ i)
  simpa [Fin.prod_univ_two] using h

private theorem laplacian_reflected_translate (g:Plane→ℝ)(hg:ContDiff ℝ ∞ g)(x y:Plane):
    Laplacian.laplacian (fun z=>g (x-z)) y=Laplacian.laplacian g (x-y):=by
  let h:Plane→ℝ:=fun z=>g (z+x)
  have hh:ContDiff ℝ ∞ h:=hg.comp (contDiff_id.add contDiff_const)
  have he:(fun z=>g (x-z))=(fun z=>h (-z)):=by funext z; simp [h,sub_eq_add_neg,add_comm]
  rw [he,laplacian_comp_neg h hh y]
  unfold h
  rw [laplacian_translate]
  simp [sub_eq_add_neg,add_comm]

/-- The weak distributional inequality implies the pointwise
inequality for the genuine smooth compact-kernel regularization. -/
theorem diskConvolution_weakSuperharmonic {f g:Plane→ℝ}
    (hf:LocallyIntegrable f volume)(hweak:WeaklySuperharmonic f)
    (hg:ContDiff ℝ ∞ g)(hgpos:∀x,0≤g x)
    {R:ℝ}(hs:tsupport g⊆closedBall (0:Plane) R)(z:Plane):
    Laplacian.laplacian (diskConvolution f g) z≤0:=by
  have hc:HasCompactSupport g:=(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hs
  let φ:Plane→ℝ:=fun y=>g (z-y)
  have hφ:ContDiff ℝ ∞ φ:=hg.comp (contDiff_const.sub contDiff_id)
  have hφs:tsupport φ⊆closedBall z R:=by
    apply closure_minimal ?_ isClosed_closedBall
    intro y hy
    have h:=hs (subset_tsupport g hy)
    simpa [mem_closedBall,dist_eq_norm,norm_sub_rev] using h
  have hφc:HasCompactSupport φ:=(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hφs
  have H:=hweak φ ⟨hφ,hφc,subset_univ _⟩ (fun y=>hgpos (z-y))
  rw [diskConvolution_laplacian_locallyIntegrable hf hg hc]
  unfold diskConvolution
  change (∫ y,f y*Laplacian.laplacian g (z-y))≤0
  have he:(fun y=>Laplacian.laplacian φ y)=(fun y=>Laplacian.laplacian g (z-y)):=
    funext (laplacian_reflected_translate g hg z)
  simpa [he] using H

/-- The actual pointwise period of a convolution comes from the
almost-everywhere period of its locally integrable factor. -/
theorem diskConvolution_periodic_of_ae {f g:Plane→ℝ}(p:Plane)
    (hper:∀ᵐ y ∂volume,f (y+p)=f y)(z:Plane):
    diskConvolution f g (z+p)=diskConvolution f g z:=by
  unfold diskConvolution
  have h: (∫ y:Plane,f y • g (z+p-y))=
      ∫ y:Plane,f (y+p) • g (z+p-(y+p)):=
    ((measurePreserving_add_right (volume:Measure Plane) p).integral_comp
      (Homeomorph.addRight p).measurableEmbedding (fun y=>f y • g (z+p-y))).symm
  rw [h]
  apply integral_congr_ae
  filter_upwards [hper] with y hy
  rw [hy,show z+p-(y+p)=z-y by abel]

/-- A normalized genuine smooth bump with shrinking support and fixed
ratio of radii. -/
def cylinderMollifier (P:ℝ)(hP:0<P)(n:ℕ):ContDiffBump (0:Plane):=
  let R:=min 1 P/((n:ℝ)+1)
  have hR:0<R:=div_pos (lt_min zero_lt_one hP) (by positivity)
  ⟨R/2,R,by positivity,by linarith⟩

theorem cylinderMollifier_radius_pos_le (P:ℝ)(hP:0<P)(n:ℕ):
    0<(cylinderMollifier P hP n).rOut ∧
    (cylinderMollifier P hP n).rOut≤1 ∧ (cylinderMollifier P hP n).rOut≤P:=by
  dsimp [cylinderMollifier]
  have h:0<min 1 P:=lt_min zero_lt_one hP
  have hn:0≤(n:ℝ):=Nat.cast_nonneg n
  have hd:1≤(n:ℝ)+1:=by linarith
  exact ⟨by positivity,
    (div_le_self h.le hd).trans (min_le_left _ _),
    (div_le_self h.le hd).trans (min_le_right _ _)⟩

/-- The existing a.e. approximate identity theorem on normalized
genuine bump functions applies to this family for any local L¹ input. -/
theorem cylinderMollifier_ae_tendsto (P:ℝ)(hP:0<P){f:Plane→ℝ}
    (hf:LocallyIntegrable f volume):
    ∀ᵐ x ∂volume,Tendsto (fun n=>diskConvolution f ((cylinderMollifier P hP n).normed volume) x)
      atTop (𝓝 (f x)):=by
  have hR:Tendsto (fun n=>(cylinderMollifier P hP n).rOut) atTop (𝓝 0):=by
    have hi:=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
    simpa [cylinderMollifier,div_eq_mul_inv] using tendsto_const_nhds.mul hi
  have hr : ∀ᶠ n in atTop,(cylinderMollifier P hP n).rOut≤2*(cylinderMollifier P hP n).rIn:=by
    filter_upwards with n
    dsimp [cylinderMollifier]
    linarith
  have h:=ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ:=volume) hR hr hf
  filter_upwards [h] with x hx
  exact hx.congr' (Filter.Eventually.of_forall fun n=>by
    rw [←diskConvolution_eq,diskConvolution_scalar_swap])

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
