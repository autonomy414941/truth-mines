/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Tactic

/-! # Derivative split along the actual high/low inclusion

For a differentiable mixed map which is affine in its high argument
at the reference lower argument, the derivative along a compact
lower-order inclusion differs from the high linear part by a compact
operator. This is the chain rule used for the native bordered system. -/

@[expose] public noncomputable section
open scoped Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderMapCalculus

variable {A B C:Type*}
  [NormedAddCommGroup A][NormedSpace ℝ A]
  [NormedAddCommGroup B][NormedSpace ℝ B]
  [NormedAddCommGroup C][NormedSpace ℝ C]

theorem derivative_of_high_low (G:A×B→C)(L:A→L[ℝ]B)(hL:IsCompactOperator L)
    (u₀:A)(hG:DifferentiableAt ℝ G (u₀,L u₀))(P:A→L[ℝ]C)
    (hP:∀u,G (u,L u₀)-G (0,L u₀)=P u):
    ∃ K:A→L[ℝ]C,IsCompactOperator K∧
      fderiv ℝ (fun u=>G (u,L u)) u₀=P+K:=by
  let D:=fderiv ℝ G (u₀,L u₀)
  let Li:A→L[ℝ](A×B):=ContinuousLinearMap.inl ℝ A B
  let Ri:B→L[ℝ](A×B):=ContinuousLinearMap.inr ℝ A B
  have aff:(fun u=>G (u,L u₀))=(fun u=>P u+G (0,L u₀)):=by
    funext u
    rw [←hP u]
    abel
  have ha:HasFDerivAt (fun u=>G (u,L u₀)) P u₀:=by
    rw [aff]
    have h:=P.hasFDerivAt.add (hasFDerivAt_const (G (0,L u₀)) u₀)
    rw [add_zero] at h
    exact h
  have hin:HasFDerivAt (fun u:A=>(u,L u₀)) Li u₀:=by
    exact (hasFDerivAt_id u₀).prodMk (hasFDerivAt_const (L u₀) u₀)
  have hd:HasFDerivAt (fun u=>G (u,L u₀)) (D.comp Li) u₀:=
    hG.hasFDerivAt.comp u₀ hin
  have eqP:D.comp Li=P:=hd.unique ha
  let K: A→L[ℝ]C:=(D.comp Ri).comp L
  have hk:IsCompactOperator K:=hL.clm_comp (D.comp Ri)
  let T:A→L[ℝ](A×B):=(ContinuousLinearMap.id ℝ A).prod L
  have ht:HasFDerivAt (fun u:A=>(u,L u)) T u₀:=T.hasFDerivAt
  have hf:HasFDerivAt (fun u=>G (u,L u)) (D.comp T) u₀:=hG.hasFDerivAt.comp u₀ ht
  refine ⟨K,hk,?_⟩
  rw [hf.fderiv,←eqP]
  apply ContinuousLinearMap.ext
  intro u
  change D (u,L u)=D (u,0)+D (0,L u)
  rw [←map_add]
  simp

end TruthMines.Results.KerrDeSitterUniqueness.HolderMapCalculus
