/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Tactic.Linarith

/-! # Finite reflection-extension coefficients

The finite-order half-space reflection construction is the standard
Vandermonde interpolation proof, as in Tataru's Math 222B (Spring 2023),
section 1.2.1. The moment equations match every mixed derivative, by
actual multilinearity rather than a formal scalar proxy. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

def reflectionNode {k : ℕ} (j : Fin (k+1)) : ℝ := -((j:ℕ):ℝ)-1

theorem reflectionNode_neg {k : ℕ} (j : Fin (k+1)) : reflectionNode j<0 := by
  unfold reflectionNode
  have h : 0≤((j:ℕ):ℝ) := by positivity
  linarith

theorem reflectionNode_injective (k : ℕ) : Function.Injective (reflectionNode (k:=k)) := by
  intro i j h
  apply Fin.ext
  have he : ((i:ℕ):ℝ)=((j:ℕ):ℝ) := by unfold reflectionNode at h; linarith
  exact_mod_cast he

/-- The actual finite square Vandermonde matrix is invertible; solving
its transposed system gives the literal moment equations. -/
theorem reflection_coefficients_exist (k : ℕ) :
    ∃ a : Fin (k+1)→ℝ,∀ m≤k,∑ j : Fin (k+1),a j*(reflectionNode j)^m=1 := by
  let b := reflectionNode (k:=k)
  let A := (Matrix.vandermonde b).transpose
  have hdet : A.det≠0 := by
    rw [Matrix.det_transpose,Matrix.det_vandermonde_ne_zero_iff]
    exact reflectionNode_injective k
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨a,ha⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu (fun _=>1)
  refine ⟨a,fun m hm=>?_⟩
  let i : Fin (k+1) := ⟨m,Nat.lt_succ_of_le hm⟩
  have he := congrFun ha i
  simpa [A,b,i,Matrix.mulVec,dotProduct,Matrix.vandermonde_apply,mul_comm] using he

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every actual multilinear jet of degree at most k is unchanged by
the finite reflected average with moments through degree k. -/
theorem reflection_multilinear_moment {k m : ℕ} (hm : m≤k)
    (a : Fin (k+1)→ℝ)
    (ha : ∀ r≤k,∑ j : Fin (k+1),a j*(reflectionNode j)^r=1)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin m=>E) F) (u v : Fin m→E) :
    ∑ j : Fin (k+1),a j • T (fun i=>u i+reflectionNode j • v i) =
      T (fun i=>u i+v i) := by
  classical
  let M := T.toMultilinearMap
  have hex (c : ℝ) : T (fun i=>u i+c • v i) =
      ∑ s : Finset (Fin m),c^s.card • T (s.piecewise v u) := by
    have hh := M.map_add_univ (fun i=>c • v i) u
    change T ((fun i=>c • v i)+u)=∑ s : Finset (Fin m),T (s.piecewise (fun i=>c • v i) u) at hh
    have hs (s : Finset (Fin m)) : s.piecewise (fun i=>c • v i) u =
        s.piecewise (fun i=>c • (s.piecewise v u i)) (s.piecewise v u) := by
      funext i
      by_cases hi : i∈s <;> simp [Finset.piecewise,hi]
    have he (s : Finset (Fin m)) : T (s.piecewise (fun i=>c • v i) u) =
        c^s.card • T (s.piecewise v u) := by
      rw [hs]
      have h := M.map_piecewise_smul (fun _=>c) (s.piecewise v u) s
      simpa [M] using h
    rw [show (fun i=>u i+c • v i)=(fun i=>c • v i)+u from funext fun i=>add_comm _ _]
    rw [hh]
    exact Finset.sum_congr rfl fun s _=>he s
  calc
    _ = ∑ j : Fin (k+1), a j • ∑ s : Finset (Fin m), (reflectionNode j)^s.card • T (s.piecewise v u) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hex]
    _ = ∑ s : Finset (Fin m), T (s.piecewise v u) := by
      simp only [Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      have hcard : s.card≤k := (Finset.card_le_univ s).trans (by simpa using hm)
      rw [←Finset.sum_smul,ha s.card hcard,one_smul]
    _ = T (fun i=>u i+v i) := by
      simpa using (hex 1).symm

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
