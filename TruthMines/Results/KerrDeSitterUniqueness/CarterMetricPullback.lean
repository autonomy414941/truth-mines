module

public import TruthMines.Results.KerrDeSitterUniqueness.CarterOrbitMetric
public import TruthMines.Results.KerrDeSitterUniqueness.CarterJacobian
import Mathlib.Tactic

/-! # The genuine global rotating nonconfluent type-D isometry -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

theorem cyclic_diagonal_matrix_pullback (s β r u m00 m01 m11 gr gu:ℝ):
    let J:Matrix (Fin 4) (Fin 4) ℝ:=Matrix.of
      ![![s,0,0,0],![-β,1,0,0],![0,0,r,0],![0,0,0,u]]
    let G:Matrix (Fin 4) (Fin 4) ℝ:=Matrix.of
      ![![m00,m01,0,0],![m01,m11,0,0],![0,0,gr,0],![0,0,0,gu]]
    J.transpose*G*J=Matrix.of
      ![![s^2*m00-2*s*β*m01+β^2*m11,s*m01-β*m11,0,0],
        ![s*m01-β*m11,m11,0,0],![0,0,r^2*gr,0],![0,0,0,u^2*gu]]:=by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_four] <;> ring

variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)
namespace RotatingCarterModel
variable (H:RotatingCarterModel S P Q)

theorem actual_BL_metric_pullback (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0)
    (q:Vec4)(h:q∈exteriorRectDomain4):
    pullbackSym2_4 (H.toBL S P Q) (kerrDeSitterMetric4 H.model) q=S.metric4 q:=by
  let p:OrbitPlane:=(q 2,q 3)
  have hp':p∈Exterior:=h
  let a:=H.model.a
  let b:=H.latFactor S P Q p
  let X:=H.radialFactor S P Q p
  let R:=H.deltaR S P Q p
  let W:=H.polDelta S P Q p
  let σ:=H.rho2 S P Q p
  let ξ:=H.xi S P Q
  let d:=ξ^2*σ
  let s:=H.timeScale S P Q
  let β:=frameShift S P Q
  let A:=s+a*b*β
  let B:=s+X/a*β
  let m00:=(-R+W)/d
  let m01:=(R*a*b-W*X/a)/d
  let m11:=(-R*(a*b)^2+W*(X/a)^2)/d
  obtain ⟨c0,c1,c2⟩:=H.normalized_actual_cyclic S P Q hD ht hp hJ hT p hp'
  change -S.U p^2+S.V p^2*S.drag p^2=(-R*A^2+W*B^2)/d at c0
  change -S.V p^2*S.drag p=(R*A*a*b-W*B*X/a)/d at c1
  change S.V p^2=m11 at c2
  have ξ0:ξ≠0:=(H.xi_pos S P Q).ne'
  have σ0:σ≠0:=(H.rho2_pos S P Q p ⟨Ioo_subset_Icc_self hp'.1,Ioo_subset_Icc_self hp'.2⟩).ne'
  obtain ⟨e0,e1⟩:=carter_cyclic_pullback (R:=R) (P:=W) (A:=1) (B:= -a*b) (C:=1) (D:= -X/a)
      (s:=s) (β:=β) (u:=A) (v:=B) ξ0 σ0
      (m00:=m00) (m01:=m01) (m11:=m11)
      (by unfold m00 d;ring) (by unfold m01 d;ring) (by unfold m11 d;ring)
      (by unfold A;ring) (by unfold B;ring)
  have C0:s^2*m00-2*s*β*m01+β^2*m11= -S.U p^2+S.V p^2*S.drag p^2:=e0.trans c0.symm
  have C1:s*m01-β*m11= -S.V p^2*S.drag p:=by
    rw [e1,c1]
    ring
  obtain ⟨r,p'⟩:=H.orbit_metric_pullback S P Q hD ht hp hJ hT p hp'
  unfold pullbackSym2_4
  rw [H.toBL_jacobian S P Q q,H.target_metric_matrix S P Q hD ht hp hJ hT q h]
  change _=Matrix.of ![![-S.U p^2+S.V p^2*S.drag p^2,-(S.V p^2*S.drag p),0,0],
      ![-(S.V p^2*S.drag p),S.V p^2,0,0],![0,0,Real.exp (2*S.a p)*S.μ^2,0],![0,0,0,Real.exp (2*S.a p)]]
  rw [cyclic_diagonal_matrix_pullback]
  change Matrix.of ![![s^2*m00-2*s*β*m01+β^2*m11,s*m01-β*m11,0,0],
    ![s*m01-β*m11,m11,0,0],
    ![0,0,(H.α*S.μ*Q.Rx S P p.1)^2*(H.rho2 S P Q p/H.deltaR S P Q p),0],
    ![0,0,0,(H.α*Q.Py S P p.2/H.model.a)^2*(H.rho2 S P Q p/(H.latFactor S P Q p*H.deltaU S P Q p))]]=_
  rw [C0,C1,←c2,r,p']
  simp only [neg_mul]

theorem actual_BL_isometry (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0):
    Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S H.model):=
  ⟨{
    s:=H.timeScale S P Q
    B:=frameShift S P Q
    s_pos:=H.timeScale_pos S P Q hT
    Υ:=H.toBL S P Q
    Υ_inv:=H.fromBL S P Q
    Υ_smooth:=H.toBL_smooth S P Q
    Υ_inv_smooth:=H.fromBL_smooth S P Q hD ht hp hJ hT
    Υ_maps:=H.toBL_maps S P Q hD ht hp hJ hT
    Υ_inv_maps:=H.fromBL_maps S P Q hD ht hp hJ hT
    Υ_left_inv:=H.fromBL_toBL S P Q hD ht hp hJ hT
    Υ_right_inv:=H.toBL_fromBL S P Q hD ht hp hJ hT
    axial_equivariant:=fun θ q _=>H.toBL_axial_equivariant S P Q θ q
    stationary_equivariant:=fun τ q _=>H.toBL_time_equivariant S P Q τ q
    metric_pullback_eq:=H.actual_BL_metric_pullback S P Q hD ht hp hJ hT }⟩

end RotatingCarterModel
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
