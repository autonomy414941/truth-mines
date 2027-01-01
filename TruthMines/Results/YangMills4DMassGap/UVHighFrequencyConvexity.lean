/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.UVHessianRemainder
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Conditional high-frequency convexity

The low field is fixed in the genuine coordinate action, and variations
lie in the transverse Fourier subspace. The source assumes the
curvature/Parseval identities for the transverse discrete exterior
derivative and the quadratic domination on that subspace. These
remain explicit hypotheses, with the momentum weights
sum_mu (2 sin(k_mu/2))^2 as in the source. No gauge or holonomy zero
mode is declared strictly positive.
-/

@[expose] public noncomputable section
open Set Filter Finset
open scoped Topology
namespace TruthMines.Results.YangMills4DMassGap.UVRegularity

variable {ι ζ κ:Type*}[DecidableEq ι][Fintype ι][Fintype ζ][Fintype κ]

abbrev Bilin (ι:Type*)[Fintype ι]:=Field ι→L[ℝ]Field ι→L[ℝ]ℝ

def effectiveAction (a:ℝ)(ell:Field ι→L[ℝ]ℝ)(K:Bilin ι)(R:Field ι→ℝ)(X:Field ι):ℝ:=
  a+ell X+(1/2:ℝ)*K X X+R X

omit [DecidableEq ι] in
private theorem quadratic_hasFDerivAt (K:Bilin ι)(hK:∀x y,K x y=K y x)(X:Field ι):
    HasFDerivAt (fun Y=>(1/2:ℝ)*K Y Y) (K X) X:=by
  have H:=((K.hasFDerivAt).clm_apply (hasFDerivAt_id (𝕜:=ℝ) X)).const_smul (1/2:ℝ)
  convert H using 1
  · funext Y;simp [smul_eq_mul]
  · ext Y
    simp [hK X Y,smul_eq_mul]
    ring

omit [DecidableEq ι] in
theorem effectiveAction_derivative (a:ℝ)(ell:Field ι→L[ℝ]ℝ)(K:Bilin ι)
    (hK:∀x y,K x y=K y x){R:Field ι→ℝ}{X:Field ι}(hR:DifferentiableAt ℝ R X):
    fderiv ℝ (effectiveAction a ell K R) X=ell+K X+fderiv ℝ R X:=by
  have h:=(((hasFDerivAt_const a X).add ell.hasFDerivAt).add (quadratic_hasFDerivAt K hK X)).add hR.hasFDerivAt
  have he:effectiveAction a ell K R=((fun _=>a)+(ell:Field ι→ℝ)+(fun Y=>(1/2:ℝ)*K Y Y))+R:=by funext Y;rfl
  rw [he]
  simpa only [zero_add] using h.fderiv

omit [DecidableEq ι] in
theorem effectiveAction_hessian (a:ℝ)(ell:Field ι→L[ℝ]ℝ)(K:Bilin ι)
    (hK:∀x y,K x y=K y x){R:Field ι→ℝ}{O:Set (Field ι)}(hO:IsOpen O)
    (hR:ContDiffOn ℝ 3 R O){X:Field ι}(hX:X∈O):
    fderiv ℝ (fderiv ℝ (effectiveAction a ell K R)) X=K+fderiv ℝ (fderiv ℝ R) X:=by
  have he:fderiv ℝ (effectiveAction a ell K R)=ᶠ[𝓝 X]
      fun Y=>ell+K Y+fderiv ℝ R Y:=by
    filter_upwards [hO.mem_nhds hX] with Y hY
    exact effectiveAction_derivative a ell K hK ((hR.contDiffAt (hO.mem_nhds hY)).differentiableAt (by norm_num))
  rw [he.fderiv_eq]
  have hd:=((hR.contDiffAt (hO.mem_nhds hX)).fderiv_right (m:=2) (by norm_num)).differentiableAt (by norm_num)
  have H:=((hasFDerivAt_const ell X).add K.hasFDerivAt).add hd.hasFDerivAt
  have hf:(fun Y=>ell+K Y+fderiv ℝ R Y)=((fun _=>ell)+(K:Field ι→Field ι→L[ℝ]ℝ))+fderiv ℝ R:=by funext Y;rfl
  rw [hf]
  simpa only [zero_add] using H.fderiv

omit [DecidableEq ι] in
theorem effectiveAction_hessian_congr {A R:Field ι→ℝ}
    (a:ℝ)(ell:Field ι→L[ℝ]ℝ)(K:Bilin ι)
    (hK:∀x y,K x y=K y x){O:Set (Field ι)}(hO:IsOpen O)
    (hR:ContDiffOn ℝ 3 R O)(hA:EqOn A (effectiveAction a ell K R) O)
    {X:Field ι}(hX:X∈O):
    fderiv ℝ (fderiv ℝ A) X=K+fderiv ℝ (fderiv ℝ R) X:=by
  have he:fderiv ℝ A=ᶠ[𝓝 X] fderiv ℝ (effectiveAction a ell K R):=by
    filter_upwards [hO.mem_nhds hX] with Y hY
    have hEY:A=ᶠ[𝓝 Y] effectiveAction a ell K R:=by filter_upwards [hO.mem_nhds hY] with Z hZ;exact hA hZ
    exact hEY.fderiv_eq
  rw [he.fderiv_eq]
  exact effectiveAction_hessian a ell K hK hO hR hX

def momentumSq (k:Fin 4→ℝ):ℝ:=∑ mu,(2*Real.sin (k mu/2))^2

/-- The genuine transverse subspace with all Fourier coefficients
below the selected momentum threshold set to zero. -/
def highSector (transverse:Submodule ℝ (Field ι))
    (fourier:Field ι→ₗ[ℝ](κ→ℂ))(mom:κ→Fin 4→ℝ)(rho:ℝ):Submodule ℝ (Field ι) where
  carrier:={v|v∈transverse ∧ ∀k,momentumSq (mom k)<rho^2→fourier v k=0}
  zero_mem':=by simp
  add_mem':=by
    intro x y hx hy
    exact ⟨transverse.add_mem hx.1 hy.1,fun k hk=>by simp [map_add,hx.2 k hk,hy.2 k hk]⟩
  smul_mem':=by
    intro r v hv
    exact ⟨transverse.smul_mem r hv.1,fun k hk=>by simp [map_smul,hv.2 k hk]⟩

omit [DecidableEq ι] in
theorem highSector_curvature_floor (transverse:Submodule ℝ (Field ι))
    (fourier:Field ι→ₗ[ℝ](κ→ℂ))(d1:Field ι→ₗ[ℝ](Field ζ))
    (mom:κ→Fin 4→ℝ)(rho:ℝ)
    (hParseval:∀v∈transverse,fieldSq v=∑ k,‖fourier v k‖^2)
    (hd1:∀v∈transverse,fieldSq (d1 v)=∑ k,momentumSq (mom k)*‖fourier v k‖^2)
    {v:Field ι}(hv:v∈highSector transverse fourier mom rho):
    rho^2*fieldSq v≤fieldSq (d1 v):=by
  change v∈transverse ∧ ∀k,momentumSq (mom k)<rho^2→fourier v k=0 at hv
  rw [hParseval v hv.1,hd1 v hv.1,mul_sum]
  apply sum_le_sum
  intro k _
  by_cases hk:momentumSq (mom k)<rho^2
  · rw [hv.2 k hk];simp
  · exact mul_le_mul_of_nonneg_right (le_of_not_gt hk) (sq_nonneg _)

/-- Lemma 3.1: native Euclidean operator-square and quadratic-form
bounds from the actual third-derivative summability norm. -/
theorem native_hessian_remainder_bound {R:Field ι→ℝ}{O:Set (Field ι)}
    (hO:IsOpen O)(hR:ContDiffOn ℝ 3 R O)(X:Field ι)
    (hseg:∀ t∈Icc (0:ℝ) 1,t•X∈O){M C:ℝ}(hM:0≤M)(hC:0≤C)
    (hX:∀ k,|X k|≤2*M)(hzero:∀ i j,hessianEntry R 0 i j=0)
    (hthird:∀ t∈Icc (0:ℝ) 1,∀ i,∑ j,∑ k,|thirdEntry R (t•X) i j k|≤C)
    (v:Field ι):
    fieldSq (matrixAction (hessianEntry R X) v)≤(2*M*C)^2*fieldSq v ∧
      |fderiv ℝ (fderiv ℝ R) X v v|≤2*M*C*fieldSq v:=by
  have hx:X∈O:=by simpa only [one_smul] using hseg 1 (by norm_num)
  have hR2:ContDiffAt ℝ 2 R X:=(hR.contDiffAt (hO.mem_nhds hx)).of_le (by norm_num)
  have hsym:=hessianEntry_symm hR2
  have hrow:=hessian_row_bound hO hR X hseg hM hC hX hzero hthird
  exact ⟨symmetric_schur_square_bound _ (by positivity) hsym hrow v,
    by rw [hessian_quadratic R X v hR2]; exact symmetric_schur_quadratic_bound _ (by positivity) hsym hrow v⟩

/-- Theorem 3.2, at the actual high-sector field y+h. The conclusion
is the native second Fréchet derivative in a high-sector direction,
not a covariance or full retained-action contraction. -/
theorem conditional_highFrequency_hessian {A R:Field ι→ℝ}{O:Set (Field ι)}
    (hO:IsOpen O)(hR:ContDiffOn ℝ 3 R O)
    (a:ℝ)(ell:Field ι→L[ℝ]ℝ)(K:Bilin ι)(hK:∀x y,K x y=K y x)
    (hA:EqOn A (effectiveAction a ell K R) O)
    (transverse:Submodule ℝ (Field ι))(fourier:Field ι→ₗ[ℝ](κ→ℂ))
    (d1:Field ι→ₗ[ℝ](Field ζ))(mom:κ→Fin 4→ℝ){rho c M C:ℝ}
    (hc:0≤c)(hM:0≤M)(hC:0≤C)
    (hParseval:∀v∈transverse,fieldSq v=∑ k,‖fourier v k‖^2)
    (hd1:∀v∈transverse,fieldSq (d1 v)=∑ k,momentumSq (mom k)*‖fourier v k‖^2)
    (hquad:∀v∈transverse,c*fieldSq (d1 v)≤K v v)
    (y h:Field ι)(hseg:∀ t∈Icc (0:ℝ) 1,t•(y+h)∈O)
    (hX:∀ k,|(y+h) k|≤2*M)(hzero:∀ i j,hessianEntry R 0 i j=0)
    (hthird:∀ t∈Icc (0:ℝ) 1,∀ i,∑ j,∑ k,|thirdEntry R (t•(y+h)) i j k|≤C)
    {v:Field ι}(hv:v∈highSector transverse fourier mom rho):
    (c*rho^2-2*M*C)*fieldSq v≤fderiv ℝ (fderiv ℝ A) (y+h) v v:=by
  have hx:y+h∈O:=by simpa only [one_smul] using hseg 1 (by norm_num)
  have hRemainder:|fderiv ℝ (fderiv ℝ R) (y+h) v v|≤2*M*C*fieldSq v:=
    (native_hessian_remainder_bound hO hR (y+h) hseg hM hC hX hzero hthird v).2
  have hT:v∈transverse:=hv.1
  have hFloor: c*rho^2*fieldSq v≤K v v:=by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (highSector_curvature_floor transverse fourier d1 mom rho hParseval hd1 hv) hc).trans (hquad v hT)
  rw [effectiveAction_hessian_congr a ell K hK hO hR hA hx]
  simp only [add_apply]
  have hneg:=neg_le_abs (fderiv ℝ (fderiv ℝ R) (y+h) v v)
  linarith

/-- At any sufficiently small Hessian remainder the exact half-floor
follows, independently of the number of field coordinates. -/
theorem half_curvature_floor {eta c rho Hess V:ℝ}(hV:0≤V)
    (h: (c*rho^2-eta)*V≤Hess)(heta:eta≤c*rho^2/2):
    c*rho^2/2*V≤Hess:=(mul_le_mul_of_nonneg_right (by linarith) hV).trans h

end TruthMines.Results.YangMills4DMassGap.UVRegularity
end
