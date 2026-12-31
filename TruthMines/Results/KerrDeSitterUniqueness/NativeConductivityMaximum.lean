/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Frequency.StrongUniqueContinuation
public import TruthMines.Core.Analysis.EllipticPDE.HopfAndStrongMaximum
import Mathlib.Tactic

/-! # Local extrema of the actual scalar conductivity solution

Normalize the positive scalar coefficient to identity principal
symbol and continuous logarithmic drift. The canonical strong
maximum principle yields local constancy, and the canonical
conductivity unique continuation propagates that constancy.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.EllipticPDE

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

variable {n:ℕ}

def conductivityDrift (a:E n→ℝ)(z:E n):E n:=
  ∑i:Fin n,(partialDeriv i a z/a z)•stdBasis i

def conductivityOperator (a:E n→ℝ):SecondOrderLinearOperator (E n) where
  A _:=LinearMap.id
  b:=conductivityDrift a
  c _:=0

theorem partial_smoothOn {U:Set (E n)}(ho:IsOpen U){a:E n→ℝ}
    (ha:ContDiffOn ℝ ∞ a U)(i:Fin n):ContDiffOn ℝ ∞ (partialDeriv i a) U:=
  ((ha.fderiv_of_isOpen ho (m:=∞) (by simp)).clm_apply contDiffOn_const)

theorem conductivityDrift_continuousOn {U:Set (E n)}(ho:IsOpen U){a:E n→ℝ}
    (ha:ContDiffOn ℝ ∞ a U)(hpos:∀z∈U,0<a z):ContinuousOn (conductivityDrift a) U:=by
  unfold conductivityDrift
  apply continuousOn_finsetSum
  intro i _
  exact (((partial_smoothOn ho ha i).continuousOn.div ha.continuousOn (fun z hz=>(hpos z hz).ne')).smul
    continuousOn_const)

theorem conductivityOperator_eq {a u:E n→ℝ}{z:E n}(as:ContDiffAt ℝ ∞ a z)
    (us:ContDiffAt ℝ ∞ u z)(a0:a z≠0):
    a z*(conductivityOperator a).apply u z=conductivityDiv a u z:=by
  let L:=conductivityOperator a
  have h2(i:Fin n):iteratedFDeriv ℝ 2 u z ![stdBasis i,stdBasis i]=partialDeriv i (partialDeriv i u) z:=by
    rw [iteratedFDeriv_two_apply]
    unfold partialDeriv
    rw [fderiv_clm_apply ((us.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp))
      (differentiableAt_const (stdBasis i))]
    simp
  have hp:L.principalPart u z=∑i,partialDeriv i (partialDeriv i u) z:=by
    rw [L.principalPart_eq_sum_orthonormalBasis _ _ (EuclideanSpace.basisFun (Fin n) ℝ)]
    apply Finset.sum_congr rfl
    intro i _
    rw [EuclideanSpace.basisFun_apply]
    exact h2 i
  have hd:fderiv ℝ u z (L.b z)=∑i,(partialDeriv i a z/a z)*partialDeriv i u z:=by
    change fderiv ℝ u z (∑i:Fin n,(partialDeriv i a z/a z)•stdBasis i)=_
    rw [map_sum]
    simp [map_smul,partialDeriv]
  have hf(i:Fin n):DifferentiableAt ℝ (partialDeriv i u) z:=
    (((us.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp))
  change a z*L.apply u z=_
  unfold SecondOrderLinearOperator.apply conductivityDiv
  rw [hp,hd]
  have cz:L.c z=0:=rfl
  rw [cz,zero_mul,add_zero,mul_add,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [partialDeriv_mul (as.differentiableAt (by simp)) (hf i)]
  field_simp [a0]
  ring

theorem conductivity_localMax_const (hn:2≤n){U:Set (E n)}(ho:IsOpen U)(hc:IsPreconnected U)
    {a u:E n→ℝ}(as:ContDiffOn ℝ ∞ a U)(us:ContDiffOn ℝ ∞ u U)
    (hpos:∀z∈U,0<a z)(hpde:∀z∈U,conductivityDiv a u z=0)
    {p:E n}(hp:p∈U)(hmax:IsLocalMax u p):
    ∀z∈U,u z=u p:=by
  have HU:∀ᶠ z in 𝓝 p,z∈U:=ho.mem_nhds hp
  have HM:∀ᶠ z in 𝓝 p,u z≤u p:=hmax
  have H:∀ᶠ z in 𝓝 p,z∈U∧u z≤u p:=HU.and HM
  obtain ⟨R,hR,hB⟩:=Metric.mem_nhds_iff.mp H
  let V:=Metric.ball p R
  have VU:V⊆U:=fun z hz=>(hB hz).1
  have Vu:∀z∈V,u z≤u p:=fun z hz=>(hB hz).2
  let L:=conductivityOperator a
  have EqOp:∀z∈U,L.apply u z=0:=by
    intro z hz
    have F:=conductivityOperator_eq (as.contDiffAt (ho.mem_nhds hz))
      (us.contDiffAt (ho.mem_nhds hz)) (hpos z hz).ne'
    rw [hpde z hz] at F
    exact (mul_eq_zero.mp F).resolve_left (hpos z hz).ne'
  have LC:∀z∈U,L.c z=0:=fun _ _=>rfl
  have driftC:=conductivityDrift_continuousOn ho as hpos
  have localBounds:∀y:E n,∀r:ℝ,0<r→Metric.closedBall y r⊆V→
      ∃lam Lam B C:ℝ,L.IsUniformlyEllipticOn (Metric.ball y r) lam∧
      L.IsUpperBoundedPrincipalOn (Metric.ball y r) Lam∧
      (∀z∈Metric.ball y r,‖L.b z‖≤B)∧
      (∀z∈Metric.ball y r,L.c z≤0)∧(∀z∈Metric.ball y r,-C≤L.c z):=by
    intro y r hr hcl
    obtain ⟨B,hB⟩:=(isCompact_closedBall y r).exists_bound_of_continuousOn
      (driftC.mono (hcl.trans VU))
    refine ⟨1,1,B,0,?_,?_,fun z hz=>hB z (ball_subset_closedBall hz),?_,?_⟩
    · exact SecondOrderLinearOperator.laplacianOperator_isUniformlyEllipticOn _
    · exact SecondOrderLinearOperator.laplacianOperator_isUpperBoundedPrincipalOn _
    · intro z hz
      exact le_rfl
    · intro z hz
      simp [L,conductivityOperator]
  have pV:p∈V:=mem_ball_self hR
  have const:∀z∈V,u z=u p:=
    strong_maximum_principle_local L isOpen_ball (convex_ball p R).isPreconnected
      ((us.of_le (by simp)).mono VU) localBounds (fun z hz=>(EqOp z (VU hz)).symm.le)
      pV Vu (Or.inr (fun z hz=>LC z (VU hz)))
  have ev:(fun z=>u z-u p)=ᶠ[𝓝 p] (fun _=>0):=by
    filter_upwards [isOpen_ball.mem_nhds pV] with z hz
    exact sub_eq_zero.mpr (const z hz)
  have flat:∀j:ℕ,iteratedFDeriv ℝ j (fun z=>u z-u p) p=0:=by
    intro j
    rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds]
    simp
  exact conductivity_strong_unique_continuation hn ho hc as us hpos hpde hp flat

theorem conductivity_localMin_const (hn:2≤n){U:Set (E n)}(ho:IsOpen U)(hc:IsPreconnected U)
    {a u:E n→ℝ}(as:ContDiffOn ℝ ∞ a U)(us:ContDiffOn ℝ ∞ u U)
    (hpos:∀z∈U,0<a z)(hpde:∀z∈U,conductivityDiv a u z=0)
    {p:E n}(hp:p∈U)(hmin:IsLocalMin u p):
    ∀z∈U,u z=u p:=by
  have negP:∀z∈U,conductivityDiv a (-u) z=0:=by
    intro z hz
    have D(i:Fin n):partialDeriv i (-u)= -partialDeriv i u:=by
      funext x
      unfold partialDeriv
      rw [fderiv_neg]
      rfl
    have G(i:Fin n):(fun x=>a x*partialDeriv i (-u) x)= -(fun x=>a x*partialDeriv i u x):=by
      rw [D i]
      funext x
      simp only [Pi.neg_apply]
      ring
    have E(i:Fin n):partialDeriv i (fun x=>a x*partialDeriv i (-u) x) z=
        -partialDeriv i (fun x=>a x*partialDeriv i u x) z:=by
      rw [G]
      unfold partialDeriv
      rw [fderiv_neg]
      rfl
    unfold conductivityDiv
    simp_rw [E,Finset.sum_neg_distrib]
    change -(conductivityDiv a u z)=0
    rw [hpde z hz,neg_zero]
  have R:=conductivity_localMax_const hn ho hc as us.neg hpos negP hp hmin.neg
  exact fun z hz=>neg_injective (R z hz)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
