/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RouthianTargetEquations
import Mathlib.Tactic

/-! # The physical target background equations

The two target frame components are obtained directly from the actual
Routhian Euler--Lagrange equations, including the differentiated
exponential weight in the twist equation. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

variable (μ:ℝ)(A:TargetBackground)

theorem targetEquations_of_routhian {z:OrbitPlane}
    (ρs:ContDiffAt ℝ ∞ A.ρ z)(ps:ContDiffAt ℝ ∞ A.p z)
    (qs:ContDiffAt ℝ ∞ A.q z)(Ys:ContDiffAt ℝ ∞ A.Y z)
    (hK:routhianELk μ A.Λ A.ρ A.q (fun q=>2*A.p q) z=0)
    (hU:routhianELu μ A.Λ A.ρ A.q (fun q=>2*A.p q) A.Y z=0)
    (hY:routhianELY μ A.ρ (fun q=>2*A.p q) A.Y z=0)
    (hC:routhianConstraintC μ A.Λ A.q (fun q=>2*A.p q) A.Y z=0):
    TargetEquationsAt μ A z:=by
  let e:=fun q=>Real.exp (-2*A.p q)
  let u:=fun q=>2*A.p q
  have es:ContDiffAt ℝ ∞ e z:=Real.contDiff_exp.comp_contDiffAt z (contDiffAt_const.mul ps)
  have us:ContDiffAt ℝ ∞ u z:=contDiffAt_const.mul ps
  have pd2:DifferentiableAt ℝ (fun q=> -2*A.p q) z:=(differentiableAt_const (c:=(-2:ℝ))).mul (ps.differentiableAt (by simp))
  have ed(i:Fin 2):d μ i e z= -2*e z*d μ i A.p z:=by
    unfold e
    rw [d_exponential μ i pd2,
      d_scale μ i (-2) (ps.differentiableAt (by simp))]
    ring
  have expu(q:OrbitPlane):Real.exp (-(2*u q))=(e q)^2:=by
    unfold e u
    rw [show -(2*(2*A.p q))=(-2*A.p q)+(-2*A.p q) by ring,Real.exp_add,pow_two]
  have ExpΛ:A.Λ*Real.exp (2*A.q z-u z)=targetPotential A z:=by
    unfold u targetPotential
    congr 2
    ring
  have D(i:Fin 2):d μ i u z=2*d μ i A.p z:=d_scale μ i 2 (ps.differentiableAt (by simp))
  have dotU:conformalDot μ u u z=4*(∑i,(d μ i A.p z)^2):=by
    rw [dot_eq_dsum]
    simp only [Fin.sum_univ_two,D]
    ring
  have dotY:Real.exp (-(2*u z))*conformalDot μ A.Y A.Y z=
      4*(∑i,(targetB μ A i z)^2):=by
    rw [dot_eq_dsum,expu]
    simp only [Fin.sum_univ_two,targetB_eq]
    dsimp [e]
    ring
  have du:conformalDiv μ A.ρ u z=2*targetDivergence μ A z:=by
    rw [div_eq_dsum μ ρs us]
    unfold targetDivergence
    have E(i:Fin 2):(fun q=>A.ρ q*d μ i u q)=fun q=>2*(A.ρ q*d μ i A.p q):=by
      funext q
      have D' : d μ i u q=2*d μ i A.p q:=d_scale_nonzero μ i (by norm_num) A.p q
      rw [D']
      ring
    simp only [Fin.sum_univ_two,E,d_scale μ _ 2
      ((ρs.mul (d_smoothAt μ _ ps)).differentiableAt (by simp))]
    ring
  have Ydiv:conformalDiv μ (fun q=>A.ρ q*Real.exp (-(2*u q))) A.Y z=
      2*e z*((∑i,d μ i (fun q=>A.ρ q*targetB μ A i q) z)-
         2*A.ρ z*(∑i,d μ i A.p z*targetB μ A i z)):=by
    have ws:ContDiffAt ℝ ∞ (fun q=>A.ρ q*Real.exp (-(2*u q))) z:=
      ρs.mul (Real.contDiff_exp.comp_contDiffAt z (contDiffAt_const.mul us |>.neg))
    rw [div_eq_dsum μ ws Ys]
    have E(i:Fin 2):(fun q=>A.ρ q*Real.exp (-(2*u q))*d μ i A.Y q)=
        fun q=>2*(e q*(A.ρ q*targetB μ A i q)):=by
      funext q
      rw [expu,targetB_eq]
      dsimp [e]
      ring
    have D(i:Fin 2):d μ i (fun q=>2*(e q*(A.ρ q*targetB μ A i q))) z=
        2*d μ i e z*(A.ρ z*targetB μ A i z)+
        2*e z*d μ i (fun q=>A.ρ q*targetB μ A i q) z:=by
      rw [d_scale μ i 2 ((es.mul (ρs.mul (targetB_smoothAt μ A i ps Ys))).differentiableAt (by simp)),
        d_product μ i (es.differentiableAt (by simp))
          ((ρs.mul (targetB_smoothAt μ A i ps Ys)).differentiableAt (by simp))]
      ring
    simp only [Fin.sum_univ_two,E,D,ed]
    ring
  have hKr:=hK
  unfold routhianELk at hKr
  change -(conformalLaplacian μ A.ρ z)-2*A.Λ*A.ρ z*Real.exp (2*A.q z-u z)=0 at hKr
  rw [laplacian_eq_dsum μ ρs] at hKr
  have hK':laplacian μ A.ρ z+2*targetPotential A z*A.ρ z=0:=by
    unfold laplacian divergence
    calc _= -( -(∑i,d μ i (d μ i A.ρ) z)-2*A.Λ*A.ρ z*Real.exp (2*A.q z-u z)) :=by
          rw [←ExpΛ]
          ring
      _=0:=by rw [hKr,neg_zero]
  change routhianELu μ A.Λ A.ρ A.q u A.Y z=0 at hU
  unfold routhianELu at hU
  rw [du] at hU
  have hU':targetDivergence μ A z= -A.ρ z*(2*(∑i,(targetB μ A i z)^2)+targetPotential A z):=by
    nlinarith only [hU,ExpΛ,dotY,
      congrArg (fun k:ℝ=>A.ρ z*k) ExpΛ,
      congrArg (fun k:ℝ=>A.ρ z*k) dotY]
  change routhianELY μ A.ρ u A.Y z=0 at hY
  unfold routhianELY at hY
  rw [Ydiv] at hY
  have hY':(∑i,d μ i (fun q=>A.ρ q*targetB μ A i q) z)=
      2*A.ρ z*(∑i,d μ i A.p z*targetB μ A i z):=by
    have P:e z*((∑i,d μ i (fun q=>A.ρ q*targetB μ A i q) z)-
       2*A.ρ z*(∑i,d μ i A.p z*targetB μ A i z))=0:=by linarith only [hY]
    exact sub_eq_zero.mp ((mul_eq_zero.mp P).resolve_left (Real.exp_ne_zero _))
  change routhianConstraintC μ A.Λ A.q u A.Y z=0 at hC
  unfold routhianConstraintC at hC
  rw [laplacian_eq_dsum μ qs,dotU,dotY,ExpΛ] at hC
  have hC':laplacian μ A.q z = -(∑i:Fin 2,((d μ i A.p z)^2+(targetB μ A i z)^2))-targetPotential A z:=by
    unfold laplacian divergence
    simp only [Fin.sum_univ_two] at hC ⊢
    linarith
  exact ⟨hK',hU',hY',hC'⟩

def actualTargetBackground (S:Space)(T:GlobalTwist S):TargetBackground where
  ρ:=(nativeRegularFields S T).rho
  p:=(nativeRegularFields S T).logAxial
  q:=(nativeRegularFields S T).conformalLogField
  Y:=T.Y
  Λ:=S.Λ

theorem actualTargetBackground_equations (S:Space)(T:GlobalTwist S)
    {z:OrbitPlane}(hz:z∈Exterior):
    TargetEquationsAt S.μ (actualTargetBackground S T) z:=by
  let F:=nativeRegularFields S T
  let A:=actualTargetBackground S T
  have hO:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have h:=nativeRegularFields_scalar_eqs S T hz
  dsimp only at h
  have ρs:ContDiffAt ℝ ∞ A.ρ z:=F.rho_smooth.contDiffAt
  have ps:ContDiffAt ℝ ∞ A.p z:=F.logAxial_smoothOn.contDiffAt (hO.mem_nhds hz)
  have qs:ContDiffAt ℝ ∞ A.q z:=F.conformalLogField_smoothOn.contDiffAt (hO.mem_nhds hz)
  have Ys:ContDiffAt ℝ ∞ A.Y z:=T.smooth.contDiffAt
  have uEq:(fun p=>2*A.p p)=F.routhianTargetLog:=rfl
  have YEq:A.Y=F.twist T.J:=(nativeRegularFields_twist S T).symm
  exact targetEquations_of_routhian S.μ A ρs ps qs Ys
    (by rw [uEq];exact h.1)
    (by rw [uEq,YEq];exact h.2.2.1)
    (by rw [uEq,YEq];exact h.2.1)
    (by rw [uEq,YEq];exact h.2.2.2)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
