/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.StaticTypeDModelParameters
public import TruthMines.Results.KerrDeSitterUniqueness.CarterMetricPullback
import Mathlib.Tactic

/-! Genuine equivariant coordinate change, with an actual smooth
inverse on the target open rectangle, for both static branches. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.StaticTypeD
open TypeD

def coordMap (s B:ℝ)(r u:ℝ→ℝ)(q:Vec4):Vec4 :=
  ![s*q 0,q 1-B*q 0,r (q 2),u (q 3)]
def coordInv (s B:ℝ)(r u:ℝ→ℝ)(q:Vec4):Vec4 :=
  ![q 0/s,q 1+B*(q 0/s),Function.invFunOn r (Ioo 0 Real.pi) (q 2),
    Function.invFunOn u (Ioo 0 Real.pi) (q 3)]
def targetRect (a b:ℝ):Set Vec4:={q|q 2∈Ioo a b ∧ |q 3|<1}

theorem cos_bijOn:BijOn Real.cos (Ioo 0 Real.pi) (Ioo (-1) 1):=by
  have h:StrictAntiOn Real.cos (Icc 0 Real.pi):=by
    apply strictAntiOn_of_deriv_neg (convex_Icc (0:ℝ) Real.pi) Real.continuous_cos.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [Real.deriv_cos]
    exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
  have img:Real.cos '' Ioo 0 Real.pi=Ioo (-1) 1:=by
    rw [Real.continuous_cos.continuousOn.image_Ioo_of_strictAntiOn Real.pi_pos.le h,Real.cos_pi,Real.cos_zero]
  exact ⟨fun x hx=>img ▸ mem_image_of_mem _ hx,h.injOn.mono Ioo_subset_Icc_self,fun y hy=>img.symm ▸ hy⟩

theorem coordMap_jacobian (s B:ℝ){r u:ℝ→ℝ}(hr:ContDiff ℝ ∞ r)(hu:ContDiff ℝ ∞ u)(q:Vec4):
    jacobianMat4 (coordMap s B r u) q=Matrix.of
      ![![s,0,0,0],![-B,1,0,0],![0,0,deriv r (q 2),0],![0,0,0,deriv u (q 3)]]:=by
  let proj:=fun i:Fin 4=>ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4=>ℝ) i
  have d(i:Fin 4):HasFDerivAt (fun q:Vec4=>q i) (proj i) q:=(proj i).hasFDerivAt
  have d0:HasFDerivAt (fun z:Vec4=>s*z 0) (s • proj 0) q:=(d 0).const_mul s
  have d1:HasFDerivAt (fun z:Vec4=>z 1-B*z 0) (proj 1-B • proj 0) q:=(d 1).sub ((d 0).const_mul B)
  have d2:HasFDerivAt (fun z:Vec4=>r (z 2)) (deriv r (q 2) • proj 2) q:=by
    change HasFDerivAt (r ∘ fun z:Vec4=>z 2) _ q
    exact ((hr.differentiable (by simp) (q 2)).hasDerivAt).comp_hasFDerivAt q (d 2)
  have d3:HasFDerivAt (fun z:Vec4=>u (z 3)) (deriv u (q 3) • proj 3) q:=by
    change HasFDerivAt (u ∘ fun z:Vec4=>z 3) _ q
    exact ((hu.differentiable (by simp) (q 3)).hasDerivAt).comp_hasFDerivAt q (d 3)
  ext i j
  fin_cases i
  · change fderiv ℝ (fun z:Vec4=>s*z 0) q (basisVec4 j)=_
    rw [d0.fderiv];fin_cases j <;> simp [proj,basisVec4]
  · change fderiv ℝ (fun z:Vec4=>z 1-B*z 0) q (basisVec4 j)=_
    rw [d1.fderiv];fin_cases j <;> simp [proj,basisVec4]
  · change fderiv ℝ (fun z:Vec4=>r (z 2)) q (basisVec4 j)=_
    rw [d2.fderiv];fin_cases j <;> simp [proj,basisVec4]
  · change fderiv ℝ (fun z:Vec4=>u (z 3)) q (basisVec4 j)=_
    rw [d3.fderiv];fin_cases j <;> simp [proj,basisVec4]

theorem static_isometry (S:Space)(s B a b:ℝ)(hs:0<s){r u:ℝ→ℝ}
    (hr:ContDiff ℝ ∞ r)(hu:ContDiff ℝ ∞ u)
    (br:BijOn r (Ioo 0 Real.pi) (Ioo a b))(bu:BijOn u (Ioo 0 Real.pi) (Ioo (-1) 1))
    (nr:∀x∈Ioo 0 Real.pi,deriv r x≠0)(nu:∀x∈Ioo 0 Real.pi,deriv u x≠0)
    (G:Sym2Field4)
    (metric:∀q∈exteriorRectDomain4,pullbackSym2_4 (coordMap s B r u) G q=S.metric4 q):
    Nonempty (IsEquivariantlyIsometricTo4 S (targetRect a b) G):=by
  have ri:=smooth_inverse_on_open_real isOpen_Ioo isOpen_Ioo hr br nr
  have ui:=smooth_inverse_on_open_real isOpen_Ioo isOpen_Ioo hu bu nu
  refine ⟨{
    s := s
    B := B
    s_pos := hs
    Υ := coordMap s B r u
    Υ_inv := coordInv s B r u
    Υ_smooth := ?_
    Υ_inv_smooth := ?_
    Υ_maps := ?_
    Υ_inv_maps := ?_
    Υ_left_inv := ?_
    Υ_right_inv := ?_
    axial_equivariant := ?_
    stationary_equivariant := ?_
    metric_pullback_eq := metric }⟩
  · intro i
    fin_cases i
    · exact (contDiff_const.mul (contDiff_apply ℝ (fun _:Fin 4=>ℝ) (0:Fin 4))).contDiffOn
    · exact ((contDiff_apply ℝ (fun _:Fin 4=>ℝ) (1:Fin 4)).sub
        (contDiff_const.mul (contDiff_apply ℝ (fun _:Fin 4=>ℝ) (0:Fin 4)))).contDiffOn
    · exact (hr.comp (contDiff_apply ℝ (fun _:Fin 4=>ℝ) (2:Fin 4))).contDiffOn
    · exact (hu.comp (contDiff_apply ℝ (fun _:Fin 4=>ℝ) (3:Fin 4))).contDiffOn
  · intro i
    fin_cases i
    · exact ((contDiff_apply ℝ (fun _:Fin 4=>ℝ) (0:Fin 4)).div_const s).contDiffOn
    · exact ((contDiff_apply ℝ (fun _:Fin 4=>ℝ) (1:Fin 4)).add
        (contDiff_const.mul ((contDiff_apply ℝ (fun _:Fin 4=>ℝ) (0:Fin 4)).div_const s))).contDiffOn
    · exact ri.comp (contDiff_apply ℝ (fun _:Fin 4=>ℝ) (2:Fin 4)).contDiffOn (fun q h=>h.1)
    · exact ui.comp (contDiff_apply ℝ (fun _:Fin 4=>ℝ) (3:Fin 4)).contDiffOn (fun q h=>abs_lt.mp h.2)
  · intro q h
    exact ⟨br.mapsTo h.1,abs_lt.mpr (bu.mapsTo h.2)⟩
  · intro q h
    exact ⟨br.surjOn.mapsTo_invFunOn h.1,bu.surjOn.mapsTo_invFunOn (abs_lt.mp h.2)⟩
  · intro q h
    ext i
    fin_cases i
    · change s*q 0/s=q 0;field_simp [hs.ne']
    · change q 1-B*q 0+B*(s*q 0/s)=q 1;field_simp [hs.ne'];ring
    · exact br.injOn.leftInvOn_invFunOn h.1
    · exact bu.injOn.leftInvOn_invFunOn h.2
  · intro q h
    ext i
    fin_cases i
    · change s*(q 0/s)=q 0;field_simp [hs.ne']
    · change q 1+B*(q 0/s)-B*(q 0/s)=q 1;ring
    · exact br.surjOn.rightInvOn_invFunOn h.1
    · exact bu.surjOn.rightInvOn_invFunOn (abs_lt.mp h.2)
  · intro θ q _
    ext i;fin_cases i <;> simp [coordMap,axialShift4]; ring
  · intro τ q _
    ext i;fin_cases i <;> simp [coordMap,axialShift4,timeShift4] <;> ring

end TruthMines.Results.KerrDeSitterUniqueness.StaticTypeD
