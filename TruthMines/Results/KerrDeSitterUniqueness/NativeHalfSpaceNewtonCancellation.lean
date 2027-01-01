/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeNewtonPotentialCutoff
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.LocalDivergence
public import TruthMines.Core.Analysis.EllipticRegularity.Frequency.ConductivityRellich
import Mathlib.Tactic

/-! # Tangential cancellation for a puncture-cutoff Newton kernel on a half-space

The compact spatial cutoff and the actual smooth puncture-cutoff
kernel give a compact vector field in the tangential direction.
Its normal flux is identically zero. Thus the truncated Hessian
integral can be moved onto the derivative of the spatial cutoff,
and is uniformly bounded when that derivative is separated from
the evaluation point. This is the flat-boundary cancellation used
in the one-sided Newton estimate (Viaclovsky, MIT 18.156, Lecture 10,
Lemma 1). No normal-normal estimate or boundary regularity follows
from this chapter alone.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental

/-- The normal coordinate is zero. Compact tangential flux has
zero ordinary integral on the actual Euclidean half-space. -/
theorem halfSpace_tangential_partial_integral_zero {m:ℕ}
    (i:Fin (m+1))(hi:i≠0)(f:E (m+1)→ℝ)
    (hf:ContDiff ℝ ∞ f)(hfc:HasCompactSupport f):
    IntegrableOn (partialDeriv i f) (halfSpaceSet m)∧
      (∫y in halfSpaceSet m,partialDeriv i f y)=0:=by
  let H:=halfSpaceSet m
  let F:=fun y:E (m+1)=>f y • stdBasis i
  have hF:ContDiff ℝ ∞ F:=hf.smul contDiff_const
  have hFsupport:∃K:Set (E (m+1)),IsCompact K∧∀y∈H,y∉K→F y=0:=by
    refine ⟨tsupport f,hfc,?_⟩
    intro y _ hy
    change f y • stdBasis i=0
    rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]
  have hcoord(k:Fin (m+1)):(fun y=>F y k)=if k=i then f else fun _=>0:=by
    funext y
    by_cases h:k=i
    · subst k
      simp [F,stdBasis,EuclideanSpace.single]
    · simp [F,stdBasis,EuclideanSpace.single,h]
  have hdiv(y:E (m+1))(hy:y∈H):
      (∑k:Fin (m+1),fderivWithin ℝ (fun z=>F z k) H y (stdBasis k))=partialDeriv i f y:=by
    rw [Finset.sum_eq_single i]
    · rw [hcoord i,ite_eq_left rfl,((hf.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_halfSpaceSet m y hy)]
      rfl
    · intro k _ hk
      rw [hcoord k,ite_eq_right hk]
      simp
    · simp
  have hbd(y':E m):F (halfSpaceEmbedding m y') 0=0:=by
    have J:=congrFun (hcoord 0) (halfSpaceEmbedding m y')
    simpa [Ne.symm hi] using J
  have hFlux:=integral_halfSpace_divergence_of_hasCompactSupport F
    (hF.of_le (by simp)).contDiffOn hFsupport
  simp only [hbd,integral_zero,neg_zero] at hFlux
  have hIntEq:(∫y in H,∑k:Fin (m+1),fderivWithin ℝ (fun z=>F z k) H y (stdBasis k))=
      ∫y in H,partialDeriv i f y:=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (isClosed_halfSpaceSet m).measurableSet] with y hy
    exact hdiv y hy
  rw [hIntEq] at hFlux
  have ht:IsSmoothTestOn (univ:Set (E (m+1))) f:=⟨hf,hfc,subset_univ _⟩
  exact ⟨(ht.partialDeriv_test i).integrable.integrableOn,hFlux⟩

private theorem halfSpace_partial_comp_sub {n:ℕ}(g:E n→ℝ)(hg:ContDiff ℝ ∞ g)
    (i:Fin n)(x y:E n):
    partialDeriv i (fun w=>g (x-w)) y= -partialDeriv i g (x-y):=by
  have H:=((hg.differentiable (by simp) (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_const (c:=x) y).sub (hasFDerivAt_id y)))
  change fderiv ℝ (g ∘ fun w:E n=>x-w) y (stdBasis i)=_
  rw [H.fderiv]
  simp [partialDeriv]

/-- Actual tangential integration by parts for the smooth truncated
Newton kernel. Both integrands are ordinarily integrable on the
half-space; there is no flat-boundary term when i is tangential. -/
theorem cutGamma_halfSpace_tangential_cancellation {m:ℕ}{ε:ℝ}(hε:0<ε)
    (χ:E (m+1)→ℝ)(hχ:ContDiff ℝ ∞ χ)(hχc:HasCompactSupport χ)
    (i j:Fin (m+1))(hi:i≠0)(x:E (m+1)):
    IntegrableOn (fun y=>χ y*partialDeriv i (partialDeriv j (cutGamma ε)) (x-y)) (halfSpaceSet m)∧
    IntegrableOn (fun y=>partialDeriv i χ y*partialDeriv j (cutGamma ε) (x-y)) (halfSpaceSet m)∧
    (∫y in halfSpaceSet m,χ y*partialDeriv i (partialDeriv j (cutGamma ε)) (x-y))=
      ∫y in halfSpaceSet m,partialDeriv i χ y*partialDeriv j (cutGamma ε) (x-y):=by
  let H:=halfSpaceSet m
  let g:=partialDeriv j (cutGamma (n:=m+1) ε)
  let k:=fun y:E (m+1)=>g (x-y)
  let l:=fun y:E (m+1)=>partialDeriv i g (x-y)
  have hg:ContDiff ℝ ∞ g:=partialDeriv_smooth (cutGamma_smooth hε) j
  have hk:ContDiff ℝ ∞ k:=hg.comp (contDiff_const.sub contDiff_id)
  have hl:ContDiff ℝ ∞ l:=(partialDeriv_smooth hg i).comp (contDiff_const.sub contDiff_id)
  have hT:IsSmoothTestOn (univ:Set (E (m+1))) χ:=⟨hχ,hχc,subset_univ _⟩
  have hA:IntegrableOn (fun y=>partialDeriv i χ y*k y) H:=by
    simpa only [mul_comm] using ((hT.partialDeriv_test i).mul_left_of_contDiff hk).integrable.integrableOn (s:=H)
  have hB:IntegrableOn (fun y=>χ y*l y) H:=by
    simpa only [mul_comm] using (hT.mul_left_of_contDiff hl).integrable.integrableOn (s:=H)
  have hf:ContDiff ℝ ∞ (fun y=>χ y*k y):=hχ.mul hk
  have hfc:HasCompactSupport (fun y=>χ y*k y):=hχc.mul_right
  have hZ:=(halfSpace_tangential_partial_integral_zero i hi _ hf hfc).2
  have heq:partialDeriv i (fun y=>χ y*k y)=fun y=>partialDeriv i χ y*k y-χ y*l y:=by
    funext y
    rw [partialDeriv_mul (hχ.differentiable (by simp) y) (hk.differentiable (by simp) y)]
    have J:partialDeriv i k y= -l y:=halfSpace_partial_comp_sub g hg i x y
    rw [J]
    ring
  rw [heq,integral_sub hA hB] at hZ
  exact ⟨hB,hA,(sub_eq_zero.mp hZ).symm⟩

/-- Uniform bound of the actual truncated tangential Hessian integral
when the derivative of the spatial cutoff is separated from x.
One may replace the derivative of the truncated kernel on the
right by the untruncated first derivative, with equality and
ordinary integrability (the singular point is outside that support). -/
theorem cutGamma_halfSpace_tangential_separated_bound {m:ℕ}(hm:2≤m)
    {ε δ:ℝ}(hε:0<ε)(hδ:0<δ)(hsepε:2*ε<δ)
    (χ:E (m+1)→ℝ)(hχ:ContDiff ℝ ∞ χ)(hχc:HasCompactSupport χ)
    (i j:Fin (m+1))(hi:i≠0)(x:E (m+1))
    (hsep:∀y∈halfSpaceSet m,partialDeriv i χ y≠0→δ≤‖x-y‖):
    IntegrableOn (fun y=>partialDeriv i χ y*partialDeriv j (gamma (m+1)) (x-y)) (halfSpaceSet m)∧
    (∫y in halfSpaceSet m,χ y*partialDeriv i (partialDeriv j (cutGamma ε)) (x-y))=
      (∫y in halfSpaceSet m,partialDeriv i χ y*partialDeriv j (gamma (m+1)) (x-y))∧
    |∫y in halfSpaceSet m,χ y*partialDeriv i (partialDeriv j (cutGamma ε)) (x-y)|≤
      (δ^(1-(m+1:ℕ):ℝ)/euclideanSurfaceMass (m+1))*
        (∫y in halfSpaceSet m,|partialDeriv i χ y|):=by
  let H:=halfSpaceSet m
  let C:=δ^(1-(m+1:ℕ):ℝ)/euclideanSurfaceMass (m+1)
  have hS:0<euclideanSurfaceMass (m+1):=euclideanSurfaceMass_pos (by omega)
  obtain ⟨_,hA,hE⟩:=cutGamma_halfSpace_tangential_cancellation hε χ hχ hχc i j hi x
  have heq(y:E (m+1))(hy:y∈H):
      partialDeriv i χ y*partialDeriv j (cutGamma ε) (x-y)=
        partialDeriv i χ y*partialDeriv j (gamma (m+1)) (x-y):=by
    by_cases hz:partialDeriv i χ y=0
    · simp [hz]
    · have hG:=cutGamma_outer_germ hε (hsepε.trans_le (hsep y hy hz))
      unfold partialDeriv
      rw [hG.fderiv_eq]
  have hae:(fun y=>partialDeriv i χ y*partialDeriv j (cutGamma ε) (x-y))=ᵐ[volume.restrict H]
      fun y=>partialDeriv i χ y*partialDeriv j (gamma (m+1)) (x-y):=
    (ae_restrict_mem (isClosed_halfSpaceSet m).measurableSet).mono fun y hy=>heq y hy
  have hI:IntegrableOn (fun y=>partialDeriv i χ y*partialDeriv j (gamma (m+1)) (x-y)) H:=hA.congr hae
  refine ⟨hI,hE.trans (integral_congr_ae hae),?_⟩
  have hT:IsSmoothTestOn (univ:Set (E (m+1))) χ:=⟨hχ,hχc,subset_univ _⟩
  have hJ:IntegrableOn (fun y=>|partialDeriv i χ y|) H:=
    (hT.partialDeriv_test i).integrable.abs.integrableOn
  have hpoint(y:E (m+1))(hy:y∈H):
      |partialDeriv i χ y*partialDeriv j (gamma (m+1)) (x-y)|≤C*|partialDeriv i χ y|:=by
    by_cases hz:partialDeriv i χ y=0
    · simp [hz]
    · have hd:=hsep y hy hz
      have hn:x-y≠0:=norm_ne_zero_iff.mp (hδ.trans_le hd).ne'
      have hj:|partialDeriv j (gamma (m+1)) (x-y)|≤‖fderiv ℝ (gamma (m+1)) (x-y)‖:=by
        change ‖fderiv ℝ (gamma (m+1)) (x-y) (stdBasis j)‖≤_
        exact ((fderiv ℝ (gamma (m+1)) (x-y)).le_opNorm (stdBasis j)).trans_eq (by rw [norm_stdBasis,mul_one])
      rw [gamma_fderiv_norm (by omega : 3≤m+1) hn] at hj
      have hpow:‖x-y‖^(1-(m+1:ℕ):ℝ)≤δ^(1-(m+1:ℕ):ℝ):=
        Real.rpow_le_rpow_of_nonpos hδ hd (by
          have Hm : (0:ℝ)≤m := Nat.cast_nonneg m
          push_cast
          linarith)
      have HJ:|partialDeriv j (gamma (m+1)) (x-y)|≤C:=
        hj.trans (div_le_div_of_nonneg_right hpow hS.le)
      rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right HJ (abs_nonneg _)
  rw [hE,integral_congr_ae hae]
  calc
    _≤∫y in H,|partialDeriv i χ y*partialDeriv j (gamma (m+1)) (x-y)|:=abs_integral_le_integral_abs
    _≤∫y in H,C*|partialDeriv i χ y|:=setIntegral_mono_on hI.abs (hJ.const_mul C)
      (isClosed_halfSpaceSet m).measurableSet hpoint
    _=_:=integral_const_mul C _

/-- In a fixed inner ball the separation hypothesis is provided by a
spatial cutoff constant one on the larger open ball. The same bound
is uniform in every inner evaluation point and puncture radius
smaller than half the margin. -/
theorem cutGamma_halfSpace_tangential_local_bound {m:ℕ}(hm:2≤m)
    {R:ℝ}(hR:0<R)(c:E (m+1))
    (χ:E (m+1)→ℝ)(hχ:ContDiff ℝ ∞ χ)(hχc:HasCompactSupport χ)
    (hχ1:EqOn χ (fun _=>1) (ball c (2*R)))
    (i j:Fin (m+1))(hi:i≠0):
    ∀ε∈Ioo 0 (R/2),∀x∈closedBall c R,
      |∫y in halfSpaceSet m,χ y*partialDeriv i (partialDeriv j (cutGamma ε)) (x-y)|≤
        (R^(1-(m+1:ℕ):ℝ)/euclideanSurfaceMass (m+1))*(∫y in halfSpaceSet m,|partialDeriv i χ y|):=by
  intro ε hε x hx
  have hsep(y:E (m+1))(_:y∈halfSpaceSet m)(hy:partialDeriv i χ y≠0):R≤‖x-y‖:=by
    have hnot:y∉ball c (2*R):=by
      intro h
      have hG:χ=ᶠ[𝓝 y](fun _=>1):=by
        filter_upwards [isOpen_ball.mem_nhds h] with z hz
        exact hχ1 hz
      apply hy
      unfold partialDeriv
      rw [hG.fderiv_eq,fderiv_const_apply]
      rfl
    have hd:2*R≤dist y c:=not_lt.mp hnot
    have hx':dist x c≤R:=hx
    have J:=dist_triangle y x c
    rw [dist_comm y x,dist_eq_norm x y] at J
    linarith
  exact (cutGamma_halfSpace_tangential_separated_bound hm hε.1 hR (by linarith [hε.2]) χ hχ hχc i j hi x hsep).2.2

end TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
end
