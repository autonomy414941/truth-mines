/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exact three-color chiral projection matrix identities

The explicitly specified four blocks are 4-by-3 matrices. With three
colors, the assembled operator is 12-by-36 and its product with its
transpose is 3 times the 12-dimensional identity. For a unit 9-vector
the four columns of the induced matrix are orthonormal. These are the
dimensions and normalization of the verified finite algebra.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix BigOperators

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo

def chiralBlock (a : Fin 4) : Matrix (Fin 4) (Fin 3) ℝ :=
  ![!![1,0,0;0,0,0;0,0,-1;0,1,0],
    !![0,1,0;0,0,1;0,0,0;-1,0,0],
    !![0,0,1;0,-1,0;1,0,0;0,0,0],
    !![0,0,0;1,0,0;0,1,0;0,0,1]] a

abbrev ChiralOutput := Fin 4 × Fin 3
abbrev ChiralInput := Fin 4 × Fin 3 × Fin 3
abbrev ChiralColor := Fin 3 × Fin 3

def chiralFull : Matrix ChiralOutput ChiralInput ℝ :=
  fun i j => if i.2 = j.2.2 then chiralBlock j.1 i.1 j.2.1 else 0

def chiralEmbedding (u : ChiralColor → ℝ) : Matrix ChiralInput (Fin 4) ℝ :=
  fun i a => if i.1=a then u (i.2.1,i.2.2) else 0

def chiralW (u : ChiralColor → ℝ) : Matrix ChiralOutput (Fin 4) ℝ :=
  fun i a => ∑ j : Fin 3, chiralBlock a i.1 j * u (j,i.2)

theorem chiralBlock_anticomm (a b : Fin 4) :
    (chiralBlock a).transpose*chiralBlock b+
      (chiralBlock b).transpose*chiralBlock a =
      if a=b then (2:ℝ) • (1:Matrix (Fin 3) (Fin 3) ℝ) else 0 := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [chiralBlock,Matrix.mul_apply,Fin.sum_univ_four,Matrix.transpose_apply,Matrix.one_apply]

private theorem chiralBlock_row_gram (i j : Fin 4) :
    (∑ a : Fin 4, ∑ b : Fin 3,chiralBlock a i b*chiralBlock a j b) =
      if i=j then 3 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [chiralBlock,Fin.sum_univ_four,Fin.sum_univ_three]

theorem chiralFull_orth :
    chiralFull*chiralFull.transpose = (3:ℝ) • (1:Matrix ChiralOutput ChiralOutput ℝ) := by
  ext i j
  rcases i with ⟨i,c⟩
  rcases j with ⟨j,d⟩
  simp only [Matrix.mul_apply,Matrix.transpose_apply,chiralFull,Fintype.sum_prod_type,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Prod.mk.injEq]
  by_cases h : c=d
  · subst d
    have hh (a : Fin 4) (b z : Fin 3) :
        (if c=z then chiralBlock a i b else 0)*(if c=z then chiralBlock a j b else 0)=
          if z=c then chiralBlock a i b*chiralBlock a j b else 0 := by
      by_cases hz : z=c
      · subst z; simp
      · simp [hz,Ne.symm hz]
    simp only [hh,Finset.sum_ite_eq',Finset.mem_univ,ite_true,and_true]
    rw [chiralBlock_row_gram]
    split_ifs <;> norm_num
  · have hh (a : Fin 4) (b z : Fin 3) :
        (if c=z then chiralBlock a i b else 0)*(if d=z then chiralBlock a j b else 0)=0 := by
      by_cases hz : c=z
      · subst z
        simp [Ne.symm h]
      · simp [hz]
    simp [hh,h]

theorem chiralW_eq_full (u : ChiralColor → ℝ) :
    chiralW u = chiralFull*chiralEmbedding u := by
  ext i a
  rcases i with ⟨i,c⟩
  simp only [chiralW,Matrix.mul_apply,chiralFull,chiralEmbedding,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hh (b : Fin 4) (z : Fin 3) :
      (if c=z then chiralBlock b i j else 0)*(if b=a then u (j,z) else 0) =
        if b=a then if z=c then chiralBlock a i j*u (j,c) else 0 else 0 := by
    by_cases hb : b=a
    · subst b
      by_cases hz : z=c
      · subst z; simp
      · simp [hz,Ne.symm hz]
    · simp [hb]
  simp [hh]

theorem chiralW_orth (u : ChiralColor → ℝ) (hu : ∑ i, (u i)^2 = 1) :
    (chiralW u).transpose*chiralW u = (1:Matrix (Fin 4) (Fin 4) ℝ) := by
  have hn := hu
  simp [Fintype.sum_prod_type,Fin.sum_univ_three] at hn
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [chiralW,chiralBlock,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,
      Fin.sum_univ_four,Fin.sum_univ_three] <;>
    nlinarith [hn]

/-- The exact rank-four projected chiral quadratic form. -/
theorem chiral_projection_identity (u : ChiralColor → ℝ) (hu : ∑ i, (u i)^2 = 1) :
    (chiralW u).transpose*chiralFull*
      (1-chiralEmbedding u*(chiralEmbedding u).transpose)*
      chiralFull.transpose*chiralW u = (2:ℝ) • (1:Matrix (Fin 4) (Fin 4) ℝ) := by
  let W := chiralW u
  have hW : W = chiralFull*chiralEmbedding u := chiralW_eq_full u
  have hM : chiralFull*(1-chiralEmbedding u*(chiralEmbedding u).transpose)*chiralFull.transpose =
      (3:ℝ) • (1:Matrix ChiralOutput ChiralOutput ℝ)-W*W.transpose := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,chiralFull_orth,hW,Matrix.transpose_mul]
    simp [Matrix.mul_assoc]
  change W.transpose*chiralFull*(1-chiralEmbedding u*(chiralEmbedding u).transpose)*
    chiralFull.transpose*W = _
  calc
    _ = W.transpose*(chiralFull*(1-chiralEmbedding u*(chiralEmbedding u).transpose)*
        chiralFull.transpose)*W := by simp [Matrix.mul_assoc]
    _ = W.transpose*((3:ℝ) • (1:Matrix ChiralOutput ChiralOutput ℝ)-W*W.transpose)*W := by rw [hM]
    _ = (3:ℝ) • (W.transpose*W)-(W.transpose*W)*(W.transpose*W) := by
      simp [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [show W.transpose*W=1 from chiralW_orth u hu]
      simp
      ext i j
      simp [Matrix.smul_apply,Matrix.one_apply]
      split_ifs <;> norm_num

/-- Polynomial remainder used in the vector cubic-variance estimate. -/
theorem cubic_variance_sos (r r₀ U ip : ℝ) :
    3*U*(r^2+r₀^2-2*ip) - (r^3-r₀^3-3*r₀*(ip-r₀^2)) =
      (3*U-r-2*r₀)*(r-r₀)^2+3*(2*U-r₀)*(r*r₀-ip) := by ring

theorem cubic_variance_le (r r₀ U ip : ℝ)
    (hr : r ≤ U) (hr₀ : 0 ≤ r₀) (hrU : r₀ ≤ U) (hip : ip ≤ r*r₀) :
    r^3-r₀^3-3*r₀*(ip-r₀^2) ≤ 3*U*(r^2+r₀^2-2*ip) := by
  have h1 : 0 ≤ (3*U-r-2*r₀)*(r-r₀)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ 3*(2*U-r₀)*(r*r₀-ip) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hip)
  linarith [cubic_variance_sos r r₀ U ip]

end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo
