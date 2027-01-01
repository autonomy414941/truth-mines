/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalTargetCoordinates
import Mathlib.Tactic

/-! The actual four-dimensional radial lift, with three radial
coordinates and one meridional coordinate. The existing smooth even
lift controls the radial origin, and the Euclidean trace is computed
in an orthonormal coordinate basis. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff RealInnerProductSpace BigOperators Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def radialProj4 : E₄ →L[ℝ] E₃ :=
  ({toFun:=fun z=>WithLp.toLp 2 ![z 0,z 1,z 2]
    map_add':=by intro x y;ext i;fin_cases i <;> rfl
    map_smul':=by intro c x;ext i;fin_cases i <;> rfl}:E₄→ₗ[ℝ]E₃).toContinuousLinearMap

def radialSplit4 : E₄ →L[ℝ] (E₃×ℝ) :=
  radialProj4.prod (EuclideanSpace.proj (3:Fin 4))

def radialPoint4 (z:E₄) : OrbitPlane := (‖radialProj4 z‖,z 3)

theorem radialProj4_apply (z:E₄)(i:Fin 3):radialProj4 z i=z i.castSucc:=by
  fin_cases i <;> rfl

theorem radialPoint4_continuous : Continuous radialPoint4 :=
  radialProj4.continuous.norm.prodMk (EuclideanSpace.proj (3:Fin 4)).continuous

theorem radialNorm4_sq (z:E₄) : ‖radialProj4 z‖^2=z 0^2+z 1^2+z 2^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp [radialProj4_apply,Real.norm_eq_abs,sq_abs]

theorem radialInner4_basis (z:E₄)(i:Fin 4):
    (innerSL ℝ (radialProj4 z)) (radialProj4 (stdBasis i))=
      if i=3 then 0 else z i:=by
  rw [innerSL_apply_apply,PiLp.inner_apply,Fin.sum_univ_three]
  fin_cases i <;> simp [radialProj4_apply,stdBasis]

def lift4 (f:OrbitPlane→ℝ)(z:E₄):ℝ:=f (radialPoint4 z)

theorem lift4_eq (f:OrbitPlane→ℝ):lift4 f=lift f∘radialSplit4:=rfl

theorem lift4_smooth {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (he:∀x y,f (-x,y)=f (x,y)):ContDiff ℝ ∞ (lift4 f):=by
  rw [lift4_eq]
  exact (even_lift_contDiff fs he).comp radialSplit4.contDiff

/-- The derivative of the smooth lift, including at zero radial norm. -/
theorem lift4_partial {f g:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (hg:∀p,orbD 0 f p=p.1*g p)(i:Fin 4)(z:E₄):
    partialDeriv i (lift4 f) z=
      if i=3 then lift4 (orbD 1 f) z else z i*lift4 g z:=by
  have D:HasFDerivAt (lift4 f)
      ((liftDerivative g (orbD 1 f) (radialSplit4 z)).comp radialSplit4) z:=by
    rw [lift4_eq]
    exact (lift_hasFDerivAt fs hg (radialSplit4 z)).comp z radialSplit4.hasFDerivAt
  unfold partialDeriv
  rw [D.fderiv,ContinuousLinearMap.comp_apply]
  change g (radialPoint4 z)*((innerSL ℝ (radialProj4 z)) (radialProj4 (stdBasis i)))+
      orbD 1 f (radialPoint4 z)*(stdBasis i 3)=_
  rw [radialInner4_basis]
  fin_cases i <;> simp [stdBasis,lift4,mul_comm]

private theorem lift4_coord_product (i j:Fin 4){f:E₄→ℝ}{z:E₄}
    (hf:DifferentiableAt ℝ f z):
    partialDeriv i (fun x=>x j*f x) z=(stdBasis i j)*f z+z j*partialDeriv i f z:=by
  have H:=((EuclideanSpace.proj j).hasFDerivAt (x:=z)).mul hf.hasFDerivAt
  unfold partialDeriv
  change fderiv ℝ ((⇑(EuclideanSpace.proj j : E₄→L[ℝ]ℝ))*f) z (stdBasis i)=_
  rw [H.fderiv]
  simp [mul_comm,add_comm]

theorem lift4_laplacian {f g:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (fe:∀x y,f (-x,y)=f (x,y))(gs:ContDiff ℝ ∞ g)
    (ge:∀x y,g (-x,y)=g (x,y))(hg:∀p,orbD 0 f p=p.1*g p)(z:E₄):
    Δ (lift4 f) z =
      3*g (radialPoint4 z)+(radialPoint4 z).1*orbD 0 g (radialPoint4 z)+
        orbD 1 (orbD 1 f) (radialPoint4 z):=by
  obtain ⟨h,hs,he,hh⟩:=even_normal_derivative_quotient gs ge
  obtain ⟨k,ks,ke,hk⟩:=even_normal_derivative_quotient (orbD_smooth fs 1)
      (even_angular_derivative fs fe)
  have L:Δ (lift4 f) z=∑ i:Fin 4,partialDeriv i (partialDeriv i (lift4 f)) z:=by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (lift4 f) (EuclideanSpace.basisFun (Fin 4) ℝ)]
    have hd:DifferentiableAt ℝ (fderiv ℝ (lift4 f)) z:=
      (((lift4_smooth fs fe).fderiv_right (m:=∞) (by simp)).differentiable (by simp)) z
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedFDeriv_two_apply,EuclideanSpace.basisFun_apply]
    unfold partialDeriv
    rw [fderiv_clm_apply hd (differentiableAt_const (stdBasis i))]
    simp [ContinuousLinearMap.flip_apply]
  have D(i:Fin 4):partialDeriv i (lift4 f)=
      if i=3 then lift4 (orbD 1 f) else fun x=>x i*lift4 g x:=by
    funext x
    rw [lift4_partial fs hg]
    split <;> rfl
  have J(i:Fin 4)(hi:i≠3):partialDeriv i (partialDeriv i (lift4 f)) z=
      g (radialPoint4 z)+z i^2*h (radialPoint4 z):=by
    rw [D,if_neg hi,lift4_coord_product i i ((lift4_smooth gs ge).differentiable (by simp) z),
      lift4_partial gs hh,if_neg hi]
    simp [stdBasis,lift4]
    ring
  have J3:partialDeriv 3 (partialDeriv 3 (lift4 f)) z=orbD 1 (orbD 1 f) (radialPoint4 z):=by
    rw [D,if_pos rfl,lift4_partial (orbD_smooth fs 1) hk,if_pos rfl]
    rfl
  rw [L,Fin.sum_univ_four,J 0 (by decide),J 1 (by decide),J 2 (by decide),J3,hh]
  change _=3*g (radialPoint4 z)+‖radialProj4 z‖*(‖radialProj4 z‖*h (radialPoint4 z))+_
  calc _=3*g (radialPoint4 z)+(z 0^2+z 1^2+z 2^2)*h (radialPoint4 z)+_:=by ring
    _=_:=by rw [←radialNorm4_sq];ring

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
