/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.PhysicalHessian

/-!
# Literal periodic action and its second derivative

The finite sum of the actual ordered Wilson traces and chordal block
penalties has the proved periodic Hessian as its second derivative.
-/

@[expose] public noncomputable section

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix

namespace TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath

open BalancedCell
open TruthMines.Core.LinearAlgebra

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]

private theorem deriv2_sum (f : I→ℝ→ℝ)
    (h : ∀ i t,DifferentiableAt ℝ (f i) t)
    (h' : ∀ i t,DifferentiableAt ℝ (deriv (f i)) t) :
    deriv (deriv (fun t=>∑ i,f i t)) 0=∑ i,deriv (deriv (f i)) 0 := by
  have h1 (t : ℝ) : deriv (fun t=>∑ i,f i t) t=∑ i,deriv (f i) t :=
    (HasDerivAt.fun_sum (u:=Finset.univ) fun i _=>(h i t).hasDerivAt).deriv
  rw [funext h1]
  exact (HasDerivAt.fun_sum (u:=Finset.univ) fun i _=>(h' i 0).hasDerivAt).deriv

private theorem wilson_differentiable (l : List (Factor J)) (t : ℝ) :
    DifferentiableAt ℝ (wilsonPathAction l) t :=
  ((hasDerivAt_realTrace (pathValue_hasDerivAt l t)).neg).differentiableAt

private theorem wilson_deriv_differentiable (l : List (Factor J)) (t : ℝ) :
    DifferentiableAt ℝ (deriv (wilsonPathAction l)) t := by
  rw [funext (deriv_wilsonPathAction l)]
  exact ((hasDerivAt_realTrace (pathFirst_hasDerivAt l t)).neg).differentiableAt

private theorem chordal_differentiable (w : I→ℝ) (l : I→List (Factor J))
    (T : Mat J) (t : ℝ) :
    DifferentiableAt ℝ (chordalPathAction w l T) t := by
  let V := fun z=>(meanJet w l z).val-T
  have hv := (meanPathValue_hasDerivAt w l t).sub_const T
  have h := ((hasDerivAt_realTrace ((hasDerivAt_adjoint hv).mul hv)).const_mul (16:ℝ)).differentiableAt
  have hh : chordalPathAction w l T=fun z=>16*((V z)ᴴ*V z).trace.re := by
    funext z
    rw [← hsNormSq_eq_trace_re]
    rfl
  rw [hh]
  exact h

private theorem chordal_deriv_differentiable (w : I→ℝ) (l : I→List (Factor J))
    (T : Mat J) (t : ℝ) :
    DifferentiableAt ℝ (deriv (chordalPathAction w l T)) t := by
  rw [funext (deriv_chordalPathAction w l T)]
  have hv := (meanPathValue_hasDerivAt w l t).sub_const T
  have hd := meanFirst_hasDerivAt w l t
  exact ((hasDerivAt_realTrace ((hasDerivAt_adjoint hv).mul hd)).const_mul (32:ℝ)).differentiableAt

variable (K : Fin 4→ℕ) [∀ i,NeZero (K i)] [Nonempty J]

def periodicWilsonAction (U : FineLink K→unitary (Mat J)) (X : FineLink K→Mat J)
    (t : ℝ) : ℝ :=
  ∑ p : Site4D K×PlaquetteRow,wilsonPathAction (wordFactors K U X p.1 (plaquetteRowWord p.2)) t

def periodicBlockingAction (U : FineLink K→unitary (Mat J)) (X : FineLink K→Mat J)
    (T : CoarseLink K→Mat J) (t : ℝ) : ℝ :=
  ∑ e : CoarseLink K,chordalPathAction pathProbability
    (fun p : BlockPath=>wordFactors K U X e.1 (blockingWord p.1 p.2 e.2)) (T e) t

def periodicAction (U : FineLink K→unitary (Mat J)) (X : FineLink K→Mat J)
    (T : CoarseLink K→Mat J) (t : ℝ) : ℝ :=
  periodicWilsonAction K U X t+periodicBlockingAction K U X T t

omit [Nonempty J] in
theorem periodicWilsonAction_second (U : FineLink K→unitary (Mat J)) (X : FineLink K→Mat J) :
    deriv (deriv (periodicWilsonAction K U X)) 0=periodicWilsonHessian K U X := by
  unfold periodicWilsonAction
  rw [deriv2_sum _ (fun i t=>wilson_differentiable _ t) (fun i t=>wilson_deriv_differentiable _ t)]
  simp_rw [← wilsonPathHessian_eq_deriv]
  rw [Fintype.sum_prod_type]
  rfl

omit [Nonempty J] in
theorem periodicBlockingAction_second (U : FineLink K→unitary (Mat J)) (X : FineLink K→Mat J)
    (T : CoarseLink K→Mat J) :
    deriv (deriv (periodicBlockingAction K U X T)) 0=periodicBlockingHessian K U X T := by
  unfold periodicBlockingAction
  rw [deriv2_sum _ (fun i t=>chordal_differentiable _ _ _ t)
    (fun i t=>chordal_deriv_differentiable _ _ _ t)]
  simp_rw [← chordalPathHessian_eq_deriv]
  rw [Fintype.sum_prod_type]
  rfl

omit [Nonempty J] in
theorem periodicAction_second (U : FineLink K→unitary (Mat J)) (X : FineLink K→Mat J)
    (T : CoarseLink K→Mat J) :
    deriv (deriv (periodicAction K U X T)) 0=periodicHessian K U X T := by
  let f : ℝ→ℝ := periodicWilsonAction K U X
  let g : ℝ→ℝ := periodicBlockingAction K U X T
  have hf (t : ℝ) : DifferentiableAt ℝ f t :=
    (HasDerivAt.fun_sum (u:=Finset.univ) fun p _=>(wilson_differentiable
      (wordFactors K U X p.1 (plaquetteRowWord p.2)) t).hasDerivAt).differentiableAt
  have hg (t : ℝ) : DifferentiableAt ℝ g t :=
    (HasDerivAt.fun_sum (u:=Finset.univ) fun e _=>(chordal_differentiable pathProbability
      (fun p : BlockPath=>wordFactors K U X e.1 (blockingWord p.1 p.2 e.2)) (T e) t).hasDerivAt).differentiableAt
  have hf1 (t : ℝ) : deriv f t=∑ p : Site4D K×PlaquetteRow,
      deriv (wilsonPathAction (wordFactors K U X p.1 (plaquetteRowWord p.2))) t :=
    (HasDerivAt.fun_sum (u:=Finset.univ) fun p _=>(wilson_differentiable
      (wordFactors K U X p.1 (plaquetteRowWord p.2)) t).hasDerivAt).deriv
  have hg1 (t : ℝ) : deriv g t=∑ e : CoarseLink K,deriv (chordalPathAction pathProbability
      (fun p : BlockPath=>wordFactors K U X e.1 (blockingWord p.1 p.2 e.2)) (T e)) t :=
    (HasDerivAt.fun_sum (u:=Finset.univ) fun e _=>(chordal_differentiable pathProbability
      (fun p : BlockPath=>wordFactors K U X e.1 (blockingWord p.1 p.2 e.2)) (T e) t).hasDerivAt).deriv
  have hfd : DifferentiableAt ℝ (deriv f) 0 := by
    rw [funext hf1]
    exact (HasDerivAt.fun_sum (u:=Finset.univ) fun p _=>(wilson_deriv_differentiable
      (wordFactors K U X p.1 (plaquetteRowWord p.2)) 0).hasDerivAt).differentiableAt
  have hgd : DifferentiableAt ℝ (deriv g) 0 := by
    rw [funext hg1]
    exact (HasDerivAt.fun_sum (u:=Finset.univ) fun e _=>(chordal_deriv_differentiable pathProbability
      (fun p : BlockPath=>wordFactors K U X e.1 (blockingWord p.1 p.2 e.2)) (T e) 0).hasDerivAt).differentiableAt
  have hsum : deriv (periodicAction K U X T)=fun t=>deriv f t+deriv g t := by
    funext t
    exact ((hf t).hasDerivAt.add (hg t).hasDerivAt).deriv
  rw [hsum]
  have he := (hfd.hasDerivAt.add hgd.hasDerivAt).deriv
  change deriv (fun t=>deriv f t+deriv g t) 0=_ at he
  rw [he]
  exact congrArg₂ (·+·) (periodicWilsonAction_second K U X)
    (periodicBlockingAction_second K U X T)

end TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath
