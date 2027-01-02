/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEvenRadialLift
public import TruthMines.Core.Analysis.EllipticRegularity.Frequency.StrongUniqueContinuation
import Mathlib.Tactic

/-! # Axial lift in the actual Euclidean coordinate basis

The normalized two-dimensional radial factor is transferred to
the first two orthonormal coordinates of Euclidean three-space.
The third coordinate remains the original meridional coordinate.
No smoothness of the norm at the radial origin is presumed.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff RealInnerProductSpace
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

abbrev E₂:=EuclideanSpace ℝ (Fin 2)
abbrev E₃:=EuclideanSpace ℝ (Fin 3)

def radialProj:E₃→L[ℝ]E₂:=
  ({toFun:=fun x=>WithLp.toLp 2 ![x 0,x 1]
    map_add':=by intro x y;ext i;fin_cases i <;> rfl
    map_smul':=by intro c x;ext i;fin_cases i <;> rfl}:E₃→ₗ[ℝ]E₂).toContinuousLinearMap

theorem radialProj_zero (z:E₃):radialProj z 0=z 0:=rfl
theorem radialProj_one (z:E₃):radialProj z 1=z 1:=rfl

def radialSplit:E₃→L[ℝ](E₂×ℝ):=radialProj.prod (EuclideanSpace.proj (2:Fin 3))

def radialPoint (z:E₃):ℝ×ℝ:=(‖radialProj z‖,z 2)

theorem radialPoint_continuous:Continuous radialPoint:=
  radialProj.continuous.norm.prodMk (EuclideanSpace.proj (2:Fin 3)).continuous

theorem radialNorm_sq (z:E₃):‖radialProj z‖^2=(z 0)^2+(z 1)^2:=by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,radialProj_zero,radialProj_one]
  simp [Real.norm_eq_abs,sq_abs]

theorem radialInner_basis (z:E₃)(i:Fin 3):
    (innerSL ℝ (radialProj z)) (radialProj (stdBasis i))=
      if i=2 then 0 else z i:=by
  rw [innerSL_apply_apply,PiLp.inner_apply,Fin.sum_univ_two,radialProj_zero,radialProj_one,
    radialProj_zero,radialProj_one]
  fin_cases i <;> simp [stdBasis]

def lift3 (f:ℝ×ℝ→ℝ)(z:E₃):ℝ:=f (radialPoint z)

theorem lift3_eq (f:ℝ×ℝ→ℝ):lift3 f=lift f∘radialSplit:=rfl

theorem lift3_smooth {f:ℝ×ℝ→ℝ}(fs:ContDiff ℝ ∞ f)(he:∀x y,f (-x,y)=f (x,y)):
    ContDiff ℝ ∞ (lift3 f):=by
  rw [lift3_eq]
  exact (even_lift_contDiff fs he).comp radialSplit.contDiff

theorem radialPoint_hasFDerivAt {z:E₃}(hz:radialProj z≠0):
    HasFDerivAt radialPoint
      ((((‖radialProj z‖⁻¹ • innerSL ℝ (radialProj z))).comp radialProj).prod
         (EuclideanSpace.proj (2:Fin 3))) z:=by
  have H:HasFDerivAt (fun z:E₃=>z 2) (EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 3):E₃→L[ℝ]ℝ) z:=
    (EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 3)).hasFDerivAt
  exact ((hasFDerivAt_norm_away (radialProj z) hz).comp z radialProj.hasFDerivAt).prodMk H

theorem lift3_partial {f:ℝ×ℝ→ℝ}{z:E₃}(hz:radialProj z≠0)
    (hf:DifferentiableAt ℝ f (radialPoint z))(i:Fin 3):
    partialDeriv i (lift3 f) z=
      if i=2 then orbD 1 f (radialPoint z) else
        z i/‖radialProj z‖*orbD 0 f (radialPoint z):=by
  have D:=hf.hasFDerivAt.comp z (radialPoint_hasFDerivAt hz)
  unfold partialDeriv
  change fderiv ℝ (f∘radialPoint) z (stdBasis i)=_
  rw [D.fderiv,ContinuousLinearMap.comp_apply,fderiv_plane_decomp]
  change (‖radialProj z‖⁻¹*((innerSL ℝ (radialProj z)) (radialProj (stdBasis i))))*
      orbD 0 f (radialPoint z)+(stdBasis i 2)*orbD 1 f (radialPoint z)=_
  rw [radialInner_basis z i]
  fin_cases i <;> simp [stdBasis,div_eq_mul_inv,mul_comm]

theorem partial_coordinate_product (i j:Fin 3){f:E₃→ℝ}{z:E₃}(hf:DifferentiableAt ℝ f z):
    partialDeriv i (fun x=>x j*f x) z=(stdBasis i j)*f z+z j*partialDeriv i f z:=by
  have H:=((EuclideanSpace.proj j).hasFDerivAt (x:=z)).mul hf.hasFDerivAt
  unfold partialDeriv
  change fderiv ℝ ((⇑(EuclideanSpace.proj j : E₃→L[ℝ]ℝ))*f) z (stdBasis i)=_
  rw [H.fderiv]
  simp [mul_comm,add_comm]

theorem partial_eq_germ (i:Fin 3){f g:E₃→ℝ}{z:E₃}(h:f=ᶠ[𝓝 z] g):
    partialDeriv i f z=partialDeriv i g z:=by
  unfold partialDeriv
  rw [h.fderiv_eq]

theorem radialAxis_zero_iff (z:E₃):radialProj z=0 ↔ z 0=0∧z 1=0:=by
  constructor
  · intro h
    exact ⟨by rw [←radialProj_zero z,h];rfl,by rw [←radialProj_one z,h];rfl⟩
  · intro h
    ext i
    fin_cases i <;> simp [radialProj_zero,radialProj_one,h.1,h.2]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
