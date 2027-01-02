/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeGraphCharacteristicContact
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeFactorization
import Mathlib.Tactic

/-! # Reflected characteristic curves and the actual marginal trial

Reflection of the regular Hamiltonian in (y,p) is an affine
symmetry of the actual four-dimensional ODE. Uniqueness preserves
this symmetry, fixes the polar endpoints, and preserves the even
graph rather than imposing an artificial boundary condition. -/

@[expose] public noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Core.Analysis.ODE

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

def graphCharReflectLinear : GraphCharState→L[ℝ]GraphCharState :=
  ({toFun:=fun q=>(q.1,-q.2.1,q.2.2.1,-q.2.2.2),
    map_add':=by intro a b;ext <;> simp [add_comm],
    map_smul':=by intro c a;ext <;> simp} : GraphCharState→ₗ[ℝ]GraphCharState).toContinuousLinearMap

@[simp] theorem graphCharReflectLinear_apply (q:GraphCharState):
    graphCharReflectLinear q=(q.1,-q.2.1,q.2.2.1,-q.2.2.2):=rfl

def graphCharReflect (a:ℝ)(q:GraphCharState):GraphCharState:=
  (q.1,2*a-q.2.1,q.2.2.1,-q.2.2.2)

private theorem graphCharReflect_deriv (a:ℝ)(q:GraphCharState):
    HasFDerivAt (graphCharReflect a) graphCharReflectLinear q := by
  have e:graphCharReflect a=fun w=>graphCharReflectLinear w+(0,2*a,0,0):=by
    funext w
    ext <;> simp [graphCharReflect,graphCharReflectLinear,sub_eq_add_neg,add_comm]
  rw [e]
  exact graphCharReflectLinear.hasFDerivAt.add_const _

theorem graphCharVector_reflect {H:GraphCharState→ℝ}(hH:ContDiff ℝ ∞ H){a:ℝ}
    (hs:∀q,H (graphCharReflect a q)=H q)(q:GraphCharState):
    graphCharVector H (graphCharReflect a q)=graphCharReflectLinear (graphCharVector H q) := by
  have d:=((hH.differentiable (by simp) (graphCharReflect a q)).hasFDerivAt).comp q
    (graphCharReflect_deriv a q)
  have e:H∘graphCharReflect a=H:=funext hs
  rw [e] at d
  have E: (fderiv ℝ H (graphCharReflect a q)).comp graphCharReflectLinear=fderiv ℝ H q:=d.fderiv.symm
  have EY:=congrArg (fun m:GraphCharState→L[ℝ]ℝ=>m (0,1,0,0)) E
  have EV:=congrArg (fun m:GraphCharState→L[ℝ]ℝ=>m (0,0,1,0)) E
  have EP:=congrArg (fun m:GraphCharState→L[ℝ]ℝ=>m (0,0,0,1)) E
  simp only [ContinuousLinearMap.comp_apply,graphCharReflectLinear_apply] at EY EV EP
  norm_num at EY EV EP
  change fderiv ℝ H (graphCharReflect a q) (0,-1,0,0)=graphCharYPartial H q at EY
  change graphCharVPartial H (graphCharReflect a q)=graphCharVPartial H q at EV
  change fderiv ℝ H (graphCharReflect a q) (0,0,0,-1)=graphCharPPartial H q at EP
  rw [show ((0,-1,0,0):GraphCharState)= -((0,1,0,0):GraphCharState) by ext <;> simp,map_neg] at EY
  rw [show ((0,0,0,-1):GraphCharState)= -((0,0,0,1):GraphCharState) by ext <;> simp,map_neg] at EP
  have ey:graphCharYPartial H (graphCharReflect a q)= -graphCharYPartial H q:=by
    change -graphCharYPartial H (graphCharReflect a q)=_ at EY
    linarith
  have ep:graphCharPPartial H (graphCharReflect a q)= -graphCharPPartial H q:=by
    change -graphCharPPartial H (graphCharReflect a q)=_ at EP
    linarith
  unfold graphCharVector
  rw [hs,ey,EV,ep]
  ext <;> simp [graphCharReflect,graphCharReflectLinear]
  ring

private theorem reflected_deriv_odd {α:ℝ→ℝ}(ha:ContDiff ℝ ∞ α)
    {a:ℝ}(h:∀s,α (2*a-s)=α s)(s:ℝ):deriv α (2*a-s)= -deriv α s:=by
  have D:=((ha.differentiable (by simp) (2*a-s)).hasDerivAt).comp s
    ((hasDerivAt_id s).const_sub (2*a))
  have E:α∘(fun r:ℝ=>2*a-r)=α:=funext h
  rw [E] at D
  have H:=D.unique ((ha.differentiable (by simp) s).hasDerivAt)
  linarith

theorem GraphCharacteristicFamily.reflect
    {H:GraphCharState→ℝ}{α:ℝ→ℝ}{X:OrbitPlane→GraphCharState}{δ:ℝ}
    (F:GraphCharacteristicFamily H α X δ)(hH:ContDiff ℝ ∞ H)(ha:ContDiff ℝ ∞ α)
    {a:ℝ}(hsH:∀q,H (graphCharReflect a q)=H q)(hsα:∀s,α (2*a-s)=α s)
    {s t:ℝ}(hs:s∈Icc (-1) (Real.pi+1))(hs':2*a-s∈Icc (-1) (Real.pi+1))
    (ht:t∈Ioo (-δ) δ):
    X (2*a-s,t)=graphCharReflect a (X (s,t)) := by
  let E:=Ioo (-δ) δ
  let q:=fun r=>X (2*a-s,r)
  let p:=fun r=>graphCharReflect a (X (s,r))
  have h0:(0:ℝ)∈E:=⟨neg_lt_zero.mpr F.time_pos,F.time_pos⟩
  have d1(r:ℝ)(hr:r∈E):HasDerivAt q (graphCharVector H (q r)) r:=
    F.rate (2*a-s,r) ⟨hs',hr⟩
  have d2(r:ℝ)(hr:r∈E):HasDerivAt p (graphCharVector H (p r)) r:=by
    have D:=(graphCharReflect_deriv a (X (s,r))).comp_hasDerivAt r (F.rate (s,r) ⟨hs,hr⟩)
    rw [←graphCharVector_reflect hH hsH] at D
    exact D
  have e:q 0=p 0:=by
    change X (2*a-s,0)=graphCharReflect a (X (s,0))
    rw [F.initial _ hs',F.initial _ hs]
    unfold graphCharInitial graphCharReflect
    rw [hsα,reflected_deriv_odd ha hsα]
  exact (ode_solution_unique_on_Ioo (Ω_E:=univ) isOpen_univ
    ((graphCharVector_smooth hH).contDiffOn.of_le (by simp)) h0
    (fun r hr=>⟨mem_univ _,d1 r hr⟩) (fun r hr=>⟨mem_univ _,d2 r hr⟩) e) ht

/-- In particular the genuinely reflected endpoints do not move off
the axes; their polar slope remains zero throughout the true flow. -/
theorem GraphCharacteristicFamily.reflected_endpoint
    {H:GraphCharState→ℝ}{α:ℝ→ℝ}{X:OrbitPlane→GraphCharState}{δ:ℝ}
    (F:GraphCharacteristicFamily H α X δ)(hH:ContDiff ℝ ∞ H)(ha:ContDiff ℝ ∞ α)
    {a:ℝ}(haI:a∈Icc (-1) (Real.pi+1))(hsH:∀q,H (graphCharReflect a q)=H q)
    (hsα:∀s,α (2*a-s)=α s){t:ℝ}(ht:t∈Ioo (-δ) δ):
    graphCharY X (a,t)=a∧graphCharP X (a,t)=0:=by
  have e:2*a-a=a:=by ring
  have H:=F.reflect hH ha hsH hsα haI (e.symm ▸ haI) ht
  rw [e] at H
  have y:=congrArg (fun q:GraphCharState=>q.2.1) H
  have p:=congrArg (fun q:GraphCharState=>q.2.2.2) H
  change graphCharY X (a,t)=2*a-graphCharY X (a,t) at y
  change graphCharP X (a,t)= -graphCharP X (a,t) at p
  exact ⟨by linarith,by linarith⟩

private theorem meridianDensity_reflectY_odd (S:Space)(x y a:ℝ)(ha:a=0∨a=Real.pi):
    meridianDensity S (x,2*a-y)= -meridianDensity S (x,y) := by
  unfold meridianDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  rcases ha with h|h
  · subst a
    simp only [mul_zero,zero_sub,Real.sin_neg]
    rw [(S.v₀_reflected x y).2.2.1,(S.a_reflected x y).2.2.1]
    ring
  · subst a
    rw [Real.sin_two_pi_sub,(S.v₀_reflected x y).2.2.2,(S.a_reflected x y).2.2.2]
    ring

theorem forwardAreaCoordinate_reflect (S:Space)(x y a:ℝ)(ha:a=0∨a=Real.pi):
    forwardAreaCoordinate S x (2*a-y)=forwardAreaCoordinate S x y := by
  let f:=forwardAreaCoordinate S x
  let g:=fun y=>f (2*a-y)-f y
  have D(r:ℝ):HasDerivAt g 0 r:=by
    have d:=(forwardAreaCoordinate_rate S x (2*a-r)).comp r
      ((hasDerivAt_id r).const_sub (2*a))
    have e:=d.sub (forwardAreaCoordinate_rate S x r)
    have h:=meridianDensity_reflectY_odd S x r a ha
    rw [h] at e
    convert e using 1 <;> first | rfl | ring
  let L:=|y|+|a|+1
  have yI:y∈Ioo (-L) L:=⟨by dsimp [L];linarith [le_abs_self (-y),abs_neg y,abs_nonneg a],
    by dsimp [L];linarith [le_abs_self y,abs_nonneg a]⟩
  have aI:a∈Ioo (-L) L:=⟨by dsimp [L];linarith [le_abs_self (-a),abs_neg a,abs_nonneg y],
    by dsimp [L];linarith [le_abs_self a,abs_nonneg y]⟩
  have E:=eq_of_zero_interval_derivative (fun r _=>D r) yI aI
  change f (2*a-y)-f y=f (2*a-a)-f a at E
  rw [show 2*a-a=a by ring,sub_self] at E
  exact sub_eq_zero.mp E

theorem nativeAreaTrial_reflect (S:Space)(x c a y:ℝ)(ha:a=0∨a=Real.pi):
    nativeAreaTrial S x c (2*a-y)=nativeAreaTrial S x c y:=by
  unfold nativeAreaTrial
  rw [forwardAreaCoordinate_reflect S x y a ha]
  rcases ha with h|h
  · subst a;simp only [mul_zero,zero_sub];rw [(S.a_reflected x y).2.2.1]
  · subst a;rw [(S.a_reflected x y).2.2.2]

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
