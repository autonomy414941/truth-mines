/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RegularLinearizedVariation
import Mathlib.Tactic

/-! # Linearity of the true covariant variation system

The background is kept fixed. The homogeneous covariant
linearized equations are closed under addition of genuinely
smooth regular perturbations, allowing the conformal gauge
variation to be added to a general differential kernel element.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace RegularVariation

def add (L M:RegularVariation):RegularVariation where
  P:=fun p=>L.P p+M.P p
  Z:=fun p=>L.Z p+M.Z p
  s:=fun p=>L.s p+M.s p
  vRad:=fun p=>L.vRad p+M.vRad p
  P_smooth:=L.P_smooth.add M.P_smooth
  Z_smooth:=L.Z_smooth.add M.Z_smooth
  s_smooth:=L.s_smooth.add M.s_smooth
  vRad_smooth:=L.vRad_smooth.add M.vRad_smooth

theorem add_v (L M:RegularVariation): (L.add M).v=fun p=>L.v p+M.v p:=by
  funext p
  unfold add v
  ring

end RegularVariation

theorem laplacian_add_global (μ:ℝ){f g:OrbitPlane→ℝ}
    (fs:ContDiff ℝ ∞ f)(gs:ContDiff ℝ ∞ g)(p:OrbitPlane):
    laplacian μ (fun q=>f q+g q) p=laplacian μ f p+laplacian μ g p:=by
  have E(i:Fin 2):d μ i (fun q=>f q+g q)=fun q=>d μ i f q+d μ i g q:=by
    funext q
    exact d_sumTwo μ i (fs.differentiable (by simp) q) (gs.differentiable (by simp) q)
  have D(i:Fin 2):d μ i (d μ i (fun q=>f q+g q)) p=d μ i (d μ i f) p+d μ i (d μ i g) p:=by
    rw [E i,d_sumTwo μ i ((regularVariation_d_smooth μ i fs).differentiable (by simp) p)
      ((regularVariation_d_smooth μ i gs).differentiable (by simp) p)]
  unfold laplacian divergence
  simp only [Fin.sum_univ_two,D]
  ring

theorem covariantEquations_add (μ:ℝ)(A:TargetBackground)(L M:RegularVariation)
    {U:Set OrbitPlane}(ho:IsOpen U)(rs:ContDiffOn ℝ ∞ A.ρ U)
    (ps:ContDiffOn ℝ ∞ A.p U)(Ys:ContDiffOn ℝ ∞ A.Y U)
    {p:OrbitPlane}(hp:p∈U)
    (hL:EquationsAt μ (L.fields A) p)(hM:EquationsAt μ (M.fields A) p):
    EquationsAt μ ((L.add M).fields A) p:=by
  let X:=L.fields A
  let Y:=M.fields A
  let Z:=(L.add M).fields A
  have Bs(i:Fin 2):ContDiffAt ℝ ∞ (B μ X i) p:=
    targetB_smoothAt μ A i (ps.contDiffAt (ho.mem_nhds hp)) (Ys.contDiffAt (ho.mem_nhds hp))
  have X1(i:Fin 2):ContDiffAt ℝ ∞ (C1 μ X i) p:=
    (regularVariation_d_smooth μ i L.P_smooth).contDiffAt.add
      ((contDiffAt_const.mul (Bs i)).mul L.Z_smooth.contDiffAt)
  have Y1(i:Fin 2):ContDiffAt ℝ ∞ (C1 μ Y i) p:=
    (regularVariation_d_smooth μ i M.P_smooth).contDiffAt.add
      ((contDiffAt_const.mul (Bs i)).mul M.Z_smooth.contDiffAt)
  have X2(i:Fin 2):ContDiffAt ℝ ∞ (C2 μ X i) p:=
    (regularVariation_d_smooth μ i L.Z_smooth).contDiffAt.sub
      ((contDiffAt_const.mul (Bs i)).mul L.P_smooth.contDiffAt)
  have Y2(i:Fin 2):ContDiffAt ℝ ∞ (C2 μ Y i) p:=
    (regularVariation_d_smooth μ i M.Z_smooth).contDiffAt.sub
      ((contDiffAt_const.mul (Bs i)).mul M.P_smooth.contDiffAt)
  have XT(i:Fin 2):ContDiffAt ℝ ∞ (T μ X i) p:=
    ((d_smoothAt μ i (ps.contDiffAt (ho.mem_nhds hp))).mul L.P_smooth.contDiffAt).add
      ((Bs i).mul L.Z_smooth.contDiffAt)
  have YT(i:Fin 2):ContDiffAt ℝ ∞ (T μ Y i) p:=
    ((d_smoothAt μ i (ps.contDiffAt (ho.mem_nhds hp))).mul M.P_smooth.contDiffAt).add
      ((Bs i).mul M.Z_smooth.contDiffAt)
  have D1(i:Fin 2)(q:OrbitPlane):C1 μ Z i q=C1 μ X i q+C1 μ Y i q:=by
    unfold C1
    change d μ i (fun q=>L.P q+M.P q) q+2*B μ X i q*(L.Z q+M.Z q)=_
    rw [d_sumTwo μ i (L.P_smooth.differentiable (by simp) q) (M.P_smooth.differentiable (by simp) q)]
    change _=(d μ i L.P q+2*B μ X i q*L.Z q)+(d μ i M.P q+2*B μ X i q*M.Z q)
    ring
  have D2(i:Fin 2)(q:OrbitPlane):C2 μ Z i q=C2 μ X i q+C2 μ Y i q:=by
    unfold C2
    change d μ i (fun q=>L.Z q+M.Z q) q-2*B μ X i q*(L.P q+M.P q)=_
    rw [d_sumTwo μ i (L.Z_smooth.differentiable (by simp) q) (M.Z_smooth.differentiable (by simp) q)]
    change _=(d μ i L.Z q-2*B μ X i q*L.P q)+(d μ i M.Z q-2*B μ X i q*M.P q)
    ring
  have DW(i:Fin 2)(q:OrbitPlane):W μ Z i q=W μ X i q+W μ Y i q:=by
    unfold W
    change (L.P q+M.P q)*B μ X i q-(L.Z q+M.Z q)*d μ i A.p q=
      L.P q*B μ X i q-L.Z q*d μ i A.p q+(M.P q*B μ X i q-M.Z q*d μ i A.p q)
    ring
  have DT(i:Fin 2)(q:OrbitPlane):T μ Z i q=T μ X i q+T μ Y i q:=by
    unfold T
    change d μ i A.p q*(L.P q+M.P q)+B μ X i q*(L.Z q+M.Z q)=
      d μ i A.p q*L.P q+B μ X i q*L.Z q+(d μ i A.p q*M.P q+B μ X i q*M.Z q)
    ring
  have DR(i:Fin 2)(q:OrbitPlane):R μ Z i q=R μ X i q+R μ Y i q:=by
    unfold R
    change d μ i (L.add M).v q-(L.add M).v q/A.ρ q*d μ i A.ρ q=
      d μ i L.v q-L.v q/A.ρ q*d μ i A.ρ q+(d μ i M.v q-M.v q/A.ρ q*d μ i A.ρ q)
    rw [RegularVariation.add_v,d_sumTwo μ i (L.v_smooth.differentiable (by simp) q)
      (M.v_smooth.differentiable (by simp) q)]
    ring
  have hρd: DifferentiableAt ℝ A.ρ p:=(rs.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
  have productRate (i:Fin 2){f g h:OrbitPlane→ℝ}
      (E:∀q,h q=f q+g q)(fs:DifferentiableAt ℝ f p)(gs:DifferentiableAt ℝ g p):
      d μ i (fun q=>A.ρ q*h q) p=d μ i (fun q=>A.ρ q*f q) p+d μ i (fun q=>A.ρ q*g q) p:=by
    simp_rw [E,mul_add]
    exact d_sumTwo μ i (f:=fun q=>A.ρ q*f q) (g:=fun q=>A.ρ q*g q) (hρd.mul fs) (hρd.mul gs)
  have F1(i:Fin 2):d μ i (fun q=>Z.ρ q*C1 μ Z i q) p=
      d μ i (fun q=>X.ρ q*C1 μ X i q) p+d μ i (fun q=>Y.ρ q*C1 μ Y i q) p:=
    productRate i (D1 i) ((X1 i).differentiableAt (by simp)) ((Y1 i).differentiableAt (by simp))
  have F2(i:Fin 2):d μ i (fun q=>Z.ρ q*C2 μ Z i q) p=
      d μ i (fun q=>X.ρ q*C2 μ X i q) p+d μ i (fun q=>Y.ρ q*C2 μ Y i q) p:=
    productRate i (D2 i) ((X2 i).differentiableAt (by simp)) ((Y2 i).differentiableAt (by simp))
  have FT(i:Fin 2):d μ i (fun q=>Z.ρ q*T μ Z i q) p=
      d μ i (fun q=>X.ρ q*T μ X i q) p+d μ i (fun q=>Y.ρ q*T μ Y i q) p:=
    productRate i (DT i) ((XT i).differentiableAt (by simp)) ((YT i).differentiableAt (by simp))
  have LS:laplacian μ Z.s p=laplacian μ X.s p+laplacian μ Y.s p:=laplacian_add_global μ L.s_smooth M.s_smooth p
  have LV:laplacian μ Z.v p=laplacian μ X.v p+laplacian μ Y.v p:=by
    change laplacian μ (L.add M).v p=_
    rw [RegularVariation.add_v]
    exact laplacian_add_global μ L.v_smooth M.v_smooth p
  have Eρ:Z.ρ=X.ρ:=rfl
  have EρY:Y.ρ=X.ρ:=rfl
  have Ep:Z.p=X.p:=rfl
  have EpY:Y.p=X.p:=rfl
  have EΛ:Z.Λpot=X.Λpot:=rfl
  have EΛY:Y.Λpot=X.Λpot:=rfl
  have EB(i:Fin 2):B μ Z i=B μ X i:=rfl
  have EBY(i:Fin 2):B μ Y i=B μ X i:=rfl
  have E1:Z.P p=X.P p+Y.P p:=rfl
  have E2:Z.Z p=X.Z p+Y.Z p:=rfl
  have E3:Z.s p=X.s p+Y.s p:=rfl
  have E4:Z.v p=X.v p+Y.v p:=congrFun (RegularVariation.add_v L M) p
  change EquationsAt μ Z p
  change EquationsAt μ X p at hL
  change EquationsAt μ Y p at hM
  obtain ⟨L1,L2,L3,L4⟩:=hL
  obtain ⟨M1,M2,M3,M4⟩:=hM
  unfold EquationsAt divergence
  simp only [Fin.sum_univ_two]
  rw [F1 0,F1 1,F2 0,F2 1,FT 0,FT 1]
  simp only [D1,D2,DW,DR,Eρ,Ep,EΛ,EB,E1,E2,E3,E4,LS,LV]
  simp only [Fin.sum_univ_two] at L1 L2 M1 M2
  simp only [divergence,Fin.sum_univ_two] at L3 M3
  simp only [EρY,EpY,EΛY,EBY] at M1 M2 M3 M4
  rw [EρY]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination L1+M1
  · linear_combination L2+M2
  · linear_combination L3+M3
  · linear_combination L4+M4

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
