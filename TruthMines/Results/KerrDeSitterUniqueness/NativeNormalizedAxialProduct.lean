/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxialFlatMomentAbsorption
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic

/-! # Exact positive density normalization in the axial product inequality

Use the actual Mathlib gradient of the original scalar density. The
coordinate divergence agrees with conductivity divergence, including
multiplication by a positive normalization constant. No absolute
density lower bound is assumed before normalization.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology ContDiff Laplacian RealInnerProductSpace
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

variable {n:ℕ}

theorem euclidean_nativeGradient_norm (f:Euclidean n→ℝ)(x:Euclidean n):
    ‖gradient f x‖=‖fderiv ℝ f x‖:=
  (InnerProductSpace.toDual ℝ _).symm.norm_map _

theorem euclidean_nativeGradient_coord (f:Euclidean n→ℝ)(x:Euclidean n)(i:Fin n):
    gradient f x i=partialDeriv i f x:=by
  let L:=fderiv ℝ f x
  let v:=gradient f x
  change v i=L (stdBasis i)
  have H:L (stdBasis i)=inner ℝ v (stdBasis i):=by simp [v,gradient,L]
  rw [H,EuclideanSpace.inner_single_right]
  simp

theorem euclidean_nativeGradient_smooth {f:Euclidean n→ℝ}(hf:ContDiff ℝ ∞ f):
    ContDiff ℝ ∞ (gradient f):=by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ (Euclidean n)).symm.toContinuousLinearEquiv.contDiff.comp
    (hf.fderiv_right (m:=∞) (by simp))

theorem euclidean_normalizedGradient_norm {q:Euclidean n→ℝ}(hq:ContDiff ℝ ∞ q)
    {l:ℝ}(hl:0≤l)(x:Euclidean n):
    ‖gradient (fun y=>l*q y) x‖=l*‖fderiv ℝ q x‖:=by
  rw [euclidean_nativeGradient_norm,fderiv_const_mul (hq.differentiable (by simp) x),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg hl]

private theorem euclidean_partial_const_mul (l:ℝ)(i:Fin n){q:Euclidean n→ℝ}
    (hq:ContDiff ℝ ∞ q)(x:Euclidean n):
    partialDeriv i (fun y=>l*q y) x=l*partialDeriv i q x:=by
  unfold partialDeriv
  rw [fderiv_const_mul (hq.differentiable (by simp) x)]
  rfl

theorem coordDiv_scalar_gradient {q v:Euclidean n→ℝ}
    (hq:ContDiff ℝ ∞ q)(hv:ContDiff ℝ ∞ v)(x:Euclidean n):
    coordDiv (fun y=>v y • gradient q y) x=conductivityDiv v q x:=by
  have hW:ContDiff ℝ ∞ (fun y=>v y • gradient q y):=
    hv.smul (euclidean_nativeGradient_smooth hq)
  rw [coordDiv_eq_sum_partial (hW.differentiable (by simp) x),conductivityDiv]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext y
  change v y*gradient q y i=v y*partialDeriv i q y
  rw [euclidean_nativeGradient_coord]

private theorem conductivityDiv_normalized_second (l:ℝ){q v:Euclidean n→ℝ}
    (hq:ContDiff ℝ ∞ q)(hv:ContDiff ℝ ∞ v)(x:Euclidean n):
    conductivityDiv v (fun y=>l*q y) x=l*conductivityDiv v q x:=by
  unfold conductivityDiv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have E:(fun y=>v y*partialDeriv i (fun z=>l*q z) y)=
      fun y=>l*(v y*partialDeriv i q y):=by
    funext y
    rw [euclidean_partial_const_mul l i hq]
    ring
  rw [E,euclidean_partial_const_mul l i (hv.mul (partialDeriv_smooth hq i))]

private theorem conductivityDiv_neg_first (q v:Euclidean n→ℝ)(x:Euclidean n):
    conductivityDiv (fun y=> -v y) q x= -conductivityDiv v q x:=by
  unfold conductivityDiv
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have E:(fun y=> -v y*partialDeriv i q y)=fun y=> -(v y*partialDeriv i q y):=by
    funext y;ring
  rw [E,partialDeriv_neg]

/-- Actual normalized upper and lower product inequalities, using a
nonnegative common source majorant. The twist term is kept nonnegative
rather than estimated. The two quotient extensions need not be chosen
identically: both their absolute values occur in the majorant. -/
theorem normalized_axial_product_inequalities {l:ℝ}(hl:0<l)
    (q v vp V T Hplus Hminus:Euclidean n→ℝ)
    (hq:ContDiff ℝ ∞ q)(hv:ContDiff ℝ ∞ v)(hvp:ContDiff ℝ ∞ vp)
    (D:Set (Euclidean n))
    (h0:∀x∈D,0≤q x∧0≤V x∧0≤T x)
    (hplus:∀x∈D,conductivityDiv vp q x-q x*V x/2-Hplus x≤Δ (fun y=>q y*vp y) x)
    (hminus:∀x∈D,Δ (fun y=>q y*v y) x=conductivityDiv v q x-q x*V x/2-2*q x*T x-Hminus x):
    let qn:=fun y=>l*q y
    let U:=gradient qn
    let g:=fun y=>qn y*V y/2+l*(|Hplus y|+|Hminus y|)
    ContDiff ℝ ∞ qn∧ContDiff ℝ ∞ U∧
    (∀x∈D,0≤g x)∧
    (∀x∈D,coordDiv (fun y=>vp y • U y) x-g x≤Δ (fun y=>qn y*vp y) x)∧
    (∀x∈D,coordDiv (fun y=> (-v y) • U y) x-g x≤Δ (fun y=> -(qn y*v y)) x):=by
  intro qn U g
  have hqn:ContDiff ℝ ∞ qn:=contDiff_const.mul hq
  refine ⟨hqn,euclidean_nativeGradient_smooth hqn,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hqx,hVx,hTx⟩:=h0 x hx
    dsimp [g,qn]
    positivity
  · intro x hx
    have E:(fun y=>qn y*vp y)=l • (fun y=>q y*vp y):=by
      funext y;change (l*q y)*vp y=l*(q y*vp y);ring
    rw [show coordDiv (fun y=>vp y • U y) x=conductivityDiv vp qn x from coordDiv_scalar_gradient hqn hvp x]
    change conductivityDiv vp (fun y=>l*q y) x-g x≤_
    rw [conductivityDiv_normalized_second l hq hvp,E,
      InnerProductSpace.laplacian_smul _ ((hq.mul hvp).contDiffAt.of_le (by simp))]
    have H:=mul_le_mul_of_nonneg_left (hplus x hx) hl.le
    have Habs:=mul_le_mul_of_nonneg_left (le_abs_self (Hplus x)) hl.le
    have Hm:0≤l*|Hminus x|:=by positivity
    change _≤l*Δ (fun y=>q y*vp y) x
    dsimp[g,qn]
    linarith
  · intro x hx
    have E:(fun y=> -(qn y*v y))=(-l) • (fun y=>q y*v y):=by
      funext y;change -((l*q y)*v y)= -l*(q y*v y);ring
    rw [show coordDiv (fun y=> (-v y) • U y) x=conductivityDiv (fun y=> -v y) qn x from
      coordDiv_scalar_gradient hqn hv.neg x,conductivityDiv_neg_first]
    change -(conductivityDiv v (fun y=>l*q y) x)-g x≤_
    rw [conductivityDiv_normalized_second l hq hv,E,
      InnerProductSpace.laplacian_smul _ ((hq.mul hv).contDiffAt.of_le (by simp))]
    change _≤ -l*Δ (fun y=>q y*v y) x
    rw [hminus x hx]
    obtain ⟨hqx,hVx,hTx⟩:=h0 x hx
    have Hq:0≤l*(q x*V x):=by positivity
    have Ht:0≤l*(q x*T x):=by positivity
    have Hm:=mul_le_mul_of_nonneg_left (neg_le_abs (Hminus x)) hl.le
    have Hp:0≤l*|Hplus x|:=by positivity
    dsimp[g,qn]
    linarith

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
