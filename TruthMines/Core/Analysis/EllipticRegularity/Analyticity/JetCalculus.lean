/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Analyticity.HolderEstimate
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Actual constant-coefficient directional calculus for cutoff jets -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Finset Function
open scoped NNReal ContDiff Laplacian
namespace TruthMines.Core.Analysis.EllipticRegularity.Analyticity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def along (e:E) (f:E→F) (x:E) : F := fderiv ℝ f x e

def plainJet (f:E→F) (n:ℕ) (v:Fin n→E) (x:E) : F := iteratedFDeriv ℝ n f x v

theorem along_smooth {f:E→F} (hf:ContDiff ℝ ∞ f) (e:E) :
    ContDiff ℝ ∞ (along e f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem plainJet_zero (f:E→F) (v:Fin 0→E) : plainJet f 0 v=f := by
  funext x
  simp [plainJet,iteratedFDeriv_zero_apply]

theorem along_plainJet {f:E→F} (hf:ContDiff ℝ ∞ f) {n:ℕ} (v:Fin n→E) (e:E) :
    along e (plainJet f n v) = plainJet f (n+1) (Fin.cons e v) := by
  funext x
  unfold along plainJet
  symm
  simpa only [Fin.tail_cons,Fin.cons_zero] using
    (hf.differentiable_iteratedFDeriv (m:=n) (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n) x).iteratedFDeriv_succ_apply_left'
      (m:=Fin.cons e v)

theorem plainJet_smooth {f:E→F} (hf:ContDiff ℝ ∞ f) (n:ℕ) (v:Fin n→E) :
    ContDiff ℝ ∞ (plainJet f n v) := by
  induction n with
  | zero => rw [plainJet_zero]; exact hf
  | succ n ih =>
    rw [← Fin.cons_self_tail v,← along_plainJet hf]
    exact along_smooth (ih (Fin.tail v)) _

theorem along_add {f g:E→F} (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) (e:E) :
    along e (fun x=>f x+g x)=fun x=>along e f x+along e g x := by
  funext x
  unfold along
  rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem along_smul {a:E→ℝ} {f:E→F} (ha:ContDiff ℝ ∞ a) (hf:ContDiff ℝ ∞ f) (e:E) :
    along e (fun x=>a x • f x)=fun x=>along e a x • f x+a x • along e f x := by
  funext x
  unfold along
  rw [fderiv_fun_smul (ha.differentiable (by simp) x) (hf.differentiable (by simp) x)]
  simp [add_comm]

theorem along_pow {a:E→ℝ} (ha:ContDiff ℝ ∞ a) (e:E) (n:ℕ) :
    along e (fun x=>a x^n)=fun x=>(n:ℝ)*a x^(n-1)*along e a x := by
  funext x
  unfold along
  rw [fderiv_fun_pow n (ha.differentiable (by simp) x)]
  simp [smul_eq_mul,mul_assoc]

theorem along_comm {f:E→F} (hf:ContDiff ℝ ∞ f) (e d:E) :
    along e (along d f) = along d (along e f) := by
  funext x
  have hd := (hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x
  have he := hf.contDiffAt (x:=x)
  have hs := he.isSymmSndFDerivAt (by simp)
  unfold along
  rw [fderiv_clm_apply hd (differentiableAt_const d),fderiv_clm_apply hd (differentiableAt_const e)]
  simpa using hs e d

theorem along_sum {ι:Type*} (s:Finset ι) {f:ι→E→F}
    (hf:∀ i∈s,ContDiff ℝ ∞ (f i)) (e:E) :
    along e (fun x=>∑ i∈s,f i x)=fun x=>∑ i∈s,along e (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => funext x; simp [along]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : ContDiff ℝ ∞ (fun x=>∑ j∈s,f j x) :=
      ContDiff.sum (fun j hj=>hf j (Finset.mem_insert_of_mem hj))
    rw [along_add (hf i (Finset.mem_insert_self i s)) hs,ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj))]

section Laplace
variable {d:ℕ}

/-- The native Euclidean Laplacian is the sum of second directional
derivatives in the standard orthonormal frame. -/
theorem laplace_along {f:EuclideanSpace ℝ (Fin d)→F}
    (hf:ContDiff ℝ ∞ f) :
    Δ f = fun x=>∑ i : Fin d, along (EuclideanSpace.basisFun (Fin d) ℝ i)
      (along (EuclideanSpace.basisFun (Fin d) ℝ i) f) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin d) ℝ)]
  funext x
  apply Finset.sum_congr rfl
  intro i _
  have h := along_plainJet hf (fun _ : Fin 0=>0) (EuclideanSpace.basisFun (Fin d) ℝ i)
  rw [plainJet_zero] at h
  rw [h,along_plainJet hf]
  congr 2
  funext j
  fin_cases j
  rfl

theorem laplace_smooth {f:EuclideanSpace ℝ (Fin d)→F}
    (hf:ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Δ f) := by
  rw [laplace_along hf]
  exact ContDiff.sum fun i _=>along_smooth (along_smooth hf _) _

theorem laplace_along_comm {f:EuclideanSpace ℝ (Fin d)→F}
    (hf:ContDiff ℝ ∞ f) (e:EuclideanSpace ℝ (Fin d)) : Δ (along e f)=along e (Δ f) := by
  rw [laplace_along (along_smooth hf e),laplace_along hf,along_sum _ (fun i _=>along_smooth (along_smooth hf _) _)]
  funext x
  apply Finset.sum_congr rfl
  intro i _
  rw [along_comm hf _ e,along_comm (along_smooth hf _) _ e]

theorem laplace_plainJet {f:EuclideanSpace ℝ (Fin d)→F}
    (hf:ContDiff ℝ ∞ f) (n:ℕ) (v:Fin n→EuclideanSpace ℝ (Fin d)) :
    Δ (plainJet f n v)=plainJet (Δ f) n v := by
  induction n with
  | zero => rw [plainJet_zero,plainJet_zero]
  | succ n ih =>
    rw [← Fin.cons_self_tail v,← along_plainJet hf,laplace_along_comm (plainJet_smooth hf n _),
      ih,along_plainJet (laplace_smooth hf)]

end Laplace

/-- Compactly supported smooth functions have uniform Hölder bounds for
their actual derivative maps of every fixed finite order. -/
theorem compactJet_HBound {f:E→F} (hcomp:HasCompactSupport f)
    (hf:ContDiff ℝ ∞ f) (m:ℕ) :
    ∃ C≥1,∀ j≤m,HBound (iteratedFDeriv ℝ j f) C := by
  obtain ⟨C,hC,hbound⟩ := hcomp.exists_bound_iteratedFDeriv hf (m+1)
  let D:ℝ≥0 := ⟨max 1 C,le_trans zero_le_one (le_max_left _ _)⟩
  have hD : C≤(D:ℝ) := le_max_right _ _
  have hD1 : 1≤(D:ℝ) := le_max_left _ _
  refine ⟨2*(D:ℝ),by linarith,fun j hj=>?_⟩
  have hb : ∀ x,‖iteratedFDeriv ℝ j f x‖≤(D:ℝ) := fun x=>
    (hbound j (by omega) x).trans hD
  have hdj : Differentiable ℝ (iteratedFDeriv ℝ j f) := hf.differentiable_iteratedFDeriv (m:=j) (ENat.natCast_lt_of_coe_top_le_withTop le_rfl j)
  have hL : LipschitzWith D (iteratedFDeriv ℝ j f) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜:=ℝ) hdj
    intro x
    rw [← NNReal.coe_le_coe,coe_nnnorm,fderiv_iteratedFDeriv,Function.comp_apply,LinearIsometryEquiv.norm_map]
    exact (hbound (j+1) (by omega) x).trans hD
  have hh := TruthMines.Core.Analysis.HolderSpaces.BoundedHolder.holderWith_of_lipschitz_bounded hL hb
    (show halfHolder≤1 by norm_num [halfHolder])
  exact HBound.ofHolder (by positivity : 0≤2*(D:ℝ)) (by
    intro x
    exact (hb x).trans (by linarith)) hh

end TruthMines.Core.Analysis.EllipticRegularity.Analyticity
