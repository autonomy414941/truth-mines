/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTimeScaleSpace
import all TruthMines.Results.KerrDeSitterUniqueness.EquivariantTransition
import Mathlib.Tactic

/-! A constant difference of actual dragging profiles represents
the genuine rigid corotating frame change, preserving the frozen
equivariant model predicate. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Matrix
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.FrameChange

def linear (b:ℝ):Vec4≃ₗ[ℝ]Vec4 where
  toFun q:=![q 0,q 1-b*q 0,q 2,q 3]
  invFun q:=![q 0,q 1+b*q 0,q 2,q 3]
  left_inv q:=by ext i;fin_cases i <;> simp
  right_inv q:=by ext i;fin_cases i <;> simp
  map_add' p q:=by ext i;fin_cases i <;> simp [mul_add]; ring
  map_smul' c q:=by ext i;fin_cases i <;> simp; ring

def map (b:ℝ):Vec4≃L[ℝ]Vec4:=(linear b).toContinuousLinearEquiv

theorem map_apply (b:ℝ)(q:Vec4):
    map b q=![q 0,q 1-b*q 0,q 2,q 3]:=rfl

theorem map_symm_apply (b:ℝ)(q:Vec4):
    (map b).symm q=map (-b) q:=by
  ext i
  fin_cases i <;> simp [map,linear]

theorem map_exterior (b:ℝ):MapsTo (map b) exteriorRectDomain4 exteriorRectDomain4:=by
  intro q h
  change q 2∈Ioo 0 Real.pi ∧ q 3∈Ioo 0 Real.pi at h
  exact h

theorem map_axial (b:ℝ)(q:Vec4)(θ:ℝ):
    map b (axialShift4 θ q)=axialShift4 θ (map b q):=by
  ext i
  fin_cases i <;> simp [map_apply,axialShift4]; ring

theorem map_time (b:ℝ)(q:Vec4)(τ:ℝ):
    map b (timeShift4 τ q)=timeShift4 τ (axialShift4 (-(b*τ)) (map b q)):=by
  ext i
  fin_cases i <;> simp [map_apply,timeShift4,axialShift4,mul_add]; ring

def J (b:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
  !![1,0,0,0;-b,1,0,0;0,0,1,0;0,0,0,1]

theorem jac_map (b:ℝ)(q:Vec4):jacobianMat4 (map b) q=J b:=by
  ext i j
  change pderiv4 j (fun z=>map b z i) q=_
  have H:HasFDerivAt (fun z:Vec4=>map b z i)
      ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 4=>ℝ) i).comp
        (map b:Vec4→L[ℝ]Vec4)) q:=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 4=>ℝ) i).hasFDerivAt.comp q
      (map b:Vec4→L[ℝ]Vec4).hasFDerivAt
  unfold pderiv4
  rw [H.fderiv,ContinuousLinearMap.comp_apply]
  change (map b (basisVec4 j)) i=J b i j
  fin_cases i <;> fin_cases j <;> simp [map_apply,basisVec4,J]

theorem metric_eq {S R:Space}(b:ℝ)(hμ:S.μ=R.μ)
    (hu:EqOn S.u₀ R.u₀ Exterior)(hv:EqOn S.v₀ R.v₀ Exterior)(ha:EqOn S.a R.a Exterior)
    (hd:∀p∈Exterior,S.drag p=R.drag p+b)(q:Vec4)(hq:q∈exteriorRectDomain4):
    pullbackSym2_4 (map b) R.metric4 q=S.metric4 q:=by
  have hp:((q 2,q 3):OrbitPlane)∈Exterior:=hq
  have E1:=hu hp
  have E2:=hv hp
  have E3:=ha hp
  have E4:=hd _ hp
  unfold pullbackSym2_4
  rw [jac_map]
  ext i j
  unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.metric4
  unfold conformalCircularMetric4 circularMetricSqMat4
  simp only [map_apply,Matrix.cons_val_two,Matrix.cons_val_three]
  rw [hμ,E1,E2,E3,E4]
  fin_cases i <;> fin_cases j <;>
    simp [J,Matrix.mul_apply,Fin.sum_univ_four,Matrix.transpose_apply] <;> ring

/-- A genuine transferred model isometry for actual profiles
differing only by a constant corotating-frame shift. -/
def transferIsometry {S R:Space}{Ω:Set Vec4}{g:Sym2Field4}
    (A:IsEquivariantlyIsometricTo4 R Ω g)(b:ℝ)(hμ:S.μ=R.μ)
    (hu:EqOn S.u₀ R.u₀ Exterior)(hv:EqOn S.v₀ R.v₀ Exterior)(ha:EqOn S.a R.a Exterior)
    (hd:∀p∈Exterior,S.drag p=R.drag p+b):
    IsEquivariantlyIsometricTo4 S Ω g where
  s:=A.s
  B:=A.B+b
  s_pos:=A.s_pos
  Υ:=A.Υ∘map b
  Υ_inv:=(map b).symm∘A.Υ_inv
  Υ_smooth:=fun i=>(A.Υ_smooth i).comp (map b).contDiff.contDiffOn (map_exterior b)
  Υ_inv_smooth:=contDiffOn_pi.mp ((map b).symm.contDiff.contDiffOn.comp
    (contDiffOn_pi.mpr A.Υ_inv_smooth) A.Υ_inv_maps)
  Υ_maps:=A.Υ_maps.comp (map_exterior b)
  Υ_inv_maps:=by
    intro q h
    change (map b).symm (A.Υ_inv q)∈exteriorRectDomain4
    rw [map_symm_apply]
    exact map_exterior (-b) (A.Υ_inv_maps h)
  Υ_left_inv:=by
    intro q h
    change (map b).symm (A.Υ_inv (A.Υ (map b q)))=q
    rw [A.Υ_left_inv _ (map_exterior b h),ContinuousLinearEquiv.symm_apply_apply]
  Υ_right_inv:=by
    intro q h
    change A.Υ (map b ((map b).symm (A.Υ_inv q)))=q
    rw [ContinuousLinearEquiv.apply_symm_apply,A.Υ_right_inv _ h]
  axial_equivariant:=by
    intro θ q h
    change A.Υ (map b (axialShift4 θ q))=_
    rw [map_axial,A.axial_equivariant _ _ (map_exterior b h)]
    rfl
  stationary_equivariant:=by
    intro τ q h
    change A.Υ (map b (timeShift4 τ q))=_
    rw [map_time,A.stationary_equivariant _ _ (Transition.axial_mem _ (map_exterior b h) _),
      A.axial_equivariant _ _ (map_exterior b h)]
    ext i
    fin_cases i <;> simp [Function.comp_apply,timeShift4,axialShift4,add_mul]; ring
  metric_pullback_eq:=by
    intro q h
    have dA:DifferentiableAt ℝ A.Υ (map b q):=
      ((contDiffOn_pi.mpr A.Υ_smooth).contDiffAt (Transition.open_D.mem_nhds (map_exterior b h))).differentiableAt (by simp)
    have E:=Transition.jac_comp (map b).differentiableAt dA
    have E':jacobianMat4 (A.Υ∘map b) q=
        jacobianMat4 A.Υ (map b q)*jacobianMat4 (map b) q:=E
    rw [←metric_eq b hμ hu hv ha hd q h]
    unfold pullbackSym2_4
    rw [E',Matrix.transpose_mul]
    simp only [Function.comp_apply,Matrix.mul_assoc]
    rw [←A.metric_pullback_eq _ (map_exterior b h)]
    unfold pullbackSym2_4
    simp only [Matrix.mul_assoc]

theorem model_of_frame {S R:Space}(b:ℝ)(hμ:S.μ=R.μ)
    (hu:EqOn S.u₀ R.u₀ Exterior)(hv:EqOn S.v₀ R.v₀ Exterior)(ha:EqOn S.a R.a Exterior)
    (hd:∀p∈Exterior,S.drag p=R.drag p+b)(h:IsModel R):IsModel S:=by
  rcases h with ⟨P,⟨A⟩⟩|⟨Q,⟨A⟩⟩
  · exact Or.inl ⟨P,⟨transferIsometry A b hμ hu hv ha hd⟩⟩
  · exact Or.inr ⟨Q,⟨transferIsometry A b hμ hu hv ha hd⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.FrameChange
end
