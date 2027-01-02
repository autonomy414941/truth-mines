/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanHarmonicMean
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFlatLiftGradientGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteRegularConstraintJets
import Mathlib.Tactic

/-! Exact reduction of the regular axial product equation to
bounded linear drift. All Laplacians, partials and F-derivatives
are the actual Euclidean operators. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

variable {n:ℕ}

private theorem euclidean_laplacian_product {f g:Euclidean n→ℝ}
    (hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g)(x:Euclidean n):
    Δ (fun y=>f y*g y) x=f x*Δ g x+g x*Δ f x+
      2*(∑i:Fin n,partialDeriv i f x*partialDeriv i g x):=by
  have E(i:Fin n):partialDeriv i (fun y=>f y*g y)=
      fun y=>partialDeriv i f y*g y+f y*partialDeriv i g y:=
    funext fun y=>partialDeriv_mul (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)
  rw [euclidean_laplacian_eq_sum (hf.mul hg),euclidean_laplacian_eq_sum hf,euclidean_laplacian_eq_sum hg]
  calc
    _=∑i:Fin n,(f x*partialDeriv i (partialDeriv i g) x+
        g x*partialDeriv i (partialDeriv i f) x+2*(partialDeriv i f x*partialDeriv i g x)):=by
      apply Finset.sum_congr rfl
      intro i _
      rw [E,partialDeriv_add (((partialDeriv_smooth hf i).mul hg).differentiable (by simp) x)
          ((hf.mul (partialDeriv_smooth hg i)).differentiable (by simp) x),
        partialDeriv_mul ((partialDeriv_smooth hf i).differentiable (by simp) x) (hg.differentiable (by simp) x),
        partialDeriv_mul (hf.differentiable (by simp) x) ((partialDeriv_smooth hg i).differentiable (by simp) x)]
      ring
    _=_:=by simp only [Finset.sum_add_distrib,←Finset.mul_sum]

private theorem euclidean_conductivity_product {q v:Euclidean n→ℝ}
    (qs:ContDiff ℝ ∞ q)(vs:ContDiff ℝ ∞ v)(x:Euclidean n):
    conductivityDiv v q x=v x*Δ q x+∑i:Fin n,partialDeriv i q x*partialDeriv i v x:=by
  unfold conductivityDiv
  simp_rw [partialDeriv_mul (vs.differentiable (by simp) x)
    ((partialDeriv_smooth qs _).differentiable (by simp) x)]
  rw [euclidean_laplacian_eq_sum qs,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The exact, desingularized equation obtained from the product
identity at a point of strictly positive divided density. -/
theorem axialProduct_euclidean_drift_equation {q v:Euclidean n→ℝ}
    (qs:ContDiff ℝ ∞ q)(vs:ContDiff ℝ ∞ v){z:Euclidean n}(hpos:0<q z)
    {Q T N:ℝ}
    (hEq:Δ (fun x=>q x*v x) z=conductivityDiv v q z-q z*Q/2-2*q z*T-N):
    Δ v z=-(∑i:Fin n,partialDeriv i q z*partialDeriv i v z)/q z-
      Q/2-2*T-N/q z:=by
  rw [euclidean_laplacian_product qs vs,euclidean_conductivity_product qs vs] at hEq
  field_simp [hpos.ne']
  linarith

private theorem dual_partial_abs_le {f:Euclidean n→ℝ}(x:Euclidean n)(i:Fin n):
    |partialDeriv i f x|≤‖fderiv ℝ f x‖:=by
  unfold partialDeriv
  simpa only [Real.norm_eq_abs,norm_stdBasis,mul_one] using
    (fderiv ℝ f x).le_opNorm (stdBasis i)

/-- A crude dimension-count bound suffices for the genuine drift
absorption. No further derivative or elliptic estimate is assumed. -/
theorem axialProduct_euclidean_drift_bound {q v:Euclidean n→ℝ}
    (qs:ContDiff ℝ ∞ q)(vs:ContDiff ℝ ∞ v){z:Euclidean n}(hpos:0<q z)
    {B Q T N:ℝ}(hB:0≤B)(hn:n≤4)(hD:‖fderiv ℝ q z‖/q z≤B)
    (hEq:Δ (fun x=>q x*v x) z=conductivityDiv v q z-q z*Q/2-2*q z*T-N):
    |Δ v z|≤(4*B)*‖fderiv ℝ v z‖+(|Q|/2+2*|T|+|N/q z|):=by
  have hDot:|(∑i:Fin n,partialDeriv i q z*partialDeriv i v z)|≤
      (n:ℝ)*(‖fderiv ℝ q z‖*‖fderiv ℝ v z‖):=by
    calc
      _≤∑i:Fin n,|partialDeriv i q z*partialDeriv i v z|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑_i:Fin n,‖fderiv ℝ q z‖*‖fderiv ℝ v z‖:=by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (dual_partial_abs_le z i) (dual_partial_abs_le z i)
          (abs_nonneg _) (norm_nonneg _)
      _=_:=by simp
  have hQ:|(∑i:Fin n,partialDeriv i q z*partialDeriv i v z)/q z|≤
      (4*B)*‖fderiv ℝ v z‖:=by
    rw [abs_div,abs_of_pos hpos]
    calc
      _≤((n:ℝ)*(‖fderiv ℝ q z‖*‖fderiv ℝ v z‖))/q z:=div_le_div_of_nonneg_right hDot hpos.le
      _=(n:ℝ)*(‖fderiv ℝ q z‖/q z)*‖fderiv ℝ v z‖:=by ring
      _≤(n:ℝ)*B*‖fderiv ℝ v z‖:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hD (by positivity)) (norm_nonneg _)
      _≤_:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hB) (norm_nonneg _)
  rw [axialProduct_euclidean_drift_equation qs vs hpos hEq]
  let X:=-(∑i:Fin n,partialDeriv i q z*partialDeriv i v z)/q z
  have ha(a b:ℝ):|a-b|≤|a|+|b|:=by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)
  have hX:|X|≤4*B*‖fderiv ℝ v z‖:=by
    dsimp [X]
    rw [neg_div,abs_neg]
    exact hQ
  have H0:=ha (X-Q/2-2*T) (N/q z)
  have H1:=ha (X-Q/2) (2*T)
  have H2:=ha X (Q/2)
  have HQ:|Q/2|=|Q|/2:=by rw [abs_div,show |(2:ℝ)|=2 by norm_num]
  have HT:|2*T|=2*|T|:=by rw [abs_mul,show |(2:ℝ)|=2 by norm_num]
  rw [HQ] at H2
  rw [HT] at H1
  change |X-Q/2-2*T-N/q z|≤_
  linarith only [hX,H0,H1,H2]

/-- The true signed meridian logarithm derivative, at a positive
value, computed under the actual Euclidean packing. -/
theorem packed_logDensity_partial {q:OrbitPlane→ℝ}(qs:ContDiff ℝ ∞ q)
    (i:Fin 2){p:OrbitPlane}(hp:0<q p):
    partialDeriv i (fun z:E₂=>Real.log (q (euclideanPlane z))) (microscopicEuclidean p)=orbD i q p/q p:=by
  have hd:DifferentiableAt ℝ (fun p=>Real.log (q p)) p:=
    ((qs.differentiable (by simp) p).hasFDerivAt.log hp.ne').differentiableAt
  change partialDeriv i ((fun p=>Real.log (q p))∘euclideanPlane) (microscopicEuclidean p)=_
  rw [plane_partial (by simpa only [microscopicEuclidean_plane] using hd),
    microscopicEuclidean_plane,NativeFiniteConstraint.orbD_log_at (qs.differentiable (by simp) p) hp.ne']

theorem packed_logDensity_norm {q:OrbitPlane→ℝ}(qs:ContDiff ℝ ∞ q)
    {p:OrbitPlane}(hp:0<q p):
    ‖fderiv ℝ (fun z:E₂=>Real.log (q (euclideanPlane z))) (microscopicEuclidean p)‖=
      ‖fderiv ℝ (q∘euclideanPlane) (microscopicEuclidean p)‖/q p:=by
  have hq:ContDiff ℝ ∞ (q∘euclideanPlane):=qs.comp euclideanPlane.contDiff
  have hpos:0<(q∘euclideanPlane) (microscopicEuclidean p):=by simpa only [Function.comp_apply,microscopicEuclidean_plane] using hp
  have H:=((hq.differentiable (by simp) (microscopicEuclidean p)).hasFDerivAt.log hpos.ne')
  change ‖fderiv ℝ (fun z=>Real.log ((q∘euclideanPlane) z)) (microscopicEuclidean p)‖=_
  rw [H.fderiv,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos)]
  simp only [Function.comp_apply,microscopicEuclidean_plane,div_eq_mul_inv,mul_comm]

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
