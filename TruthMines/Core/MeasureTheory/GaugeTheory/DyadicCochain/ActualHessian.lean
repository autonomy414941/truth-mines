/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.PathHessianBounds
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Identification with the actual Wilson and chordal action Hessians

The jets used in the perturbation inequalities are the second real-time
derivatives of the genuine matrix trace action and of the squared
Hilbert--Schmidt chordal blocking action. No first- or second-variation
quantity is stipulated independently of the action.
-/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath

open TruthMines.Core.LinearAlgebra

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]

def realTraceCLM : Mat J →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.traceLinearMap J ℝ ℂ).toContinuousLinearMap

def adjointRealLin : Mat J →ₗ[ℝ] Mat J where
  toFun := Matrix.conjTranspose
  map_add' := Matrix.conjTranspose_add
  map_smul' := by intro r A; simp

def adjointRealCLM : Mat J →L[ℝ] Mat J := adjointRealLin.toContinuousLinearMap

theorem hasDerivAt_realTrace {f : ℝ→Mat J} {f' : Mat J} {t : ℝ}
    (h : HasDerivAt f f' t) : HasDerivAt (fun z=>(f z).trace.re) f'.trace.re t := by
  exact (realTraceCLM (J:=J)).hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivAt_adjoint {f : ℝ→Mat J} {f' : Mat J} {t : ℝ}
    (h : HasDerivAt f f' t) : HasDerivAt (fun z=>(f z)ᴴ) f'ᴴ t := by
  exact (adjointRealCLM (J:=J)).hasFDerivAt.comp_hasDerivAt t h

omit [DecidableEq J] in
theorem hsNormSq_eq_trace_re (A : Mat J) :
    hsNormSq A = (Aᴴ*A).trace.re := by
  exact (congrArg Complex.re (hsInner_self_eq_hsNormSq A)).symm

omit [DecidableEq J] in
theorem trace_adjoint_swap (A B : Mat J) :
    (Aᴴ*B).trace.re = (Bᴴ*A).trace.re := by
  have h : (Aᴴ*B)ᴴ=Bᴴ*A := by simp
  have hh := congrArg (fun x : Mat J => x.trace.re) h
  rwa [Matrix.trace_conjTranspose,Complex.star_def,Complex.conj_re] at hh

def wilsonPathAction (l : List (Factor J)) (t : ℝ) : ℝ :=
  -(pathJet t l).val.trace.re

theorem deriv_wilsonPathAction (l : List (Factor J)) (t : ℝ) :
    deriv (wilsonPathAction l) t = -(pathJet t l).first.trace.re := by
  exact ((hasDerivAt_realTrace (pathValue_hasDerivAt l t)).neg).deriv

/-- The perturbation estimate for the Wilson jet is about the actual
second derivative of the ordered trace action. -/
theorem wilsonPathHessian_eq_deriv (l : List (Factor J)) :
    wilsonPathHessian l = deriv (deriv (wilsonPathAction l)) 0 := by
  rw [show deriv (wilsonPathAction l) = fun t=>-(pathJet t l).first.trace.re from
    funext (deriv_wilsonPathAction l)]
  have h := ((hasDerivAt_realTrace (pathFirst_hasDerivAt l 0)).neg).deriv
  change deriv (fun t=>-(pathJet t l).first.trace.re) 0 = _ at h
  rw [h,pathJet_zero_eq]
  rfl

def chordalPathAction (w : I→ℝ) (l : I→List (Factor J)) (T : Mat J) (t : ℝ) : ℝ :=
  16*hsNormSq ((meanJet w l t).val-T)

theorem deriv_chordalPathAction (w : I→ℝ) (l : I→List (Factor J))
    (T : Mat J) (t : ℝ) :
    deriv (chordalPathAction w l T) t =
      32*(((meanJet w l t).val-T)ᴴ*(meanJet w l t).first).trace.re := by
  let V := fun z => (meanJet w l z).val-T
  let D := (meanJet w l t).first
  have hV : HasDerivAt V D t := (meanPathValue_hasDerivAt w l t).sub_const T
  have hA := ((hasDerivAt_realTrace ((hasDerivAt_adjoint hV).mul hV)).const_mul (16:ℝ)).deriv
  have hE : chordalPathAction w l T = fun z => 16*((V z)ᴴ*(V z)).trace.re := by
    funext z
    rw [← hsNormSq_eq_trace_re]
    rfl
  change deriv (fun z=>16*((V z)ᴴ*V z).trace.re) t = _ at hA
  rw [hE,hA,Matrix.trace_add,Complex.add_re,trace_adjoint_swap D (V t)]
  change 16*(((V t)ᴴ*D).trace.re+((V t)ᴴ*D).trace.re)=32*((V t)ᴴ*D).trace.re
  ring

/-- The full chordal Hessian, including the nonzero-residual second
variation, is the second derivative of the actual squared-distance
action. -/
theorem chordalPathHessian_eq_deriv (w : I→ℝ) (l : I→List (Factor J)) (T : Mat J) :
    chordalPathHessian w l T = deriv (deriv (chordalPathAction w l T)) 0 := by
  rw [show deriv (chordalPathAction w l T)=fun t =>
    32*(((meanJet w l t).val-T)ᴴ*(meanJet w l t).first).trace.re from
      funext (deriv_chordalPathAction w l T)]
  let V := fun z => (meanJet w l z).val-T
  let D := fun z => (meanJet w l z).first
  have hV : HasDerivAt V (D 0) 0 := (meanPathValue_hasDerivAt w l 0).sub_const T
  have hD : HasDerivAt D (meanJet w l 0).second 0 := meanFirst_hasDerivAt w l 0
  have h := ((hasDerivAt_realTrace ((hasDerivAt_adjoint hV).mul hD)).const_mul (32:ℝ)).deriv
  change chordalPathHessian w l T = deriv (fun t=>32*((V t)ᴴ*D t).trace.re) 0
  change deriv (fun z=>32*((V z)ᴴ*D z).trace.re) 0 = _ at h
  rw [h,Matrix.trace_add,Complex.add_re,←hsNormSq_eq_trace_re]
  unfold V D
  rw [meanJet_zero,←hsLength_sq]
  rfl

end TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath
