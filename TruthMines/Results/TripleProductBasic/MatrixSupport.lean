/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Covariance

/-!
# Support in the affine integral model

The determinant of each matrix is a unit and the actual bottom
two rows have integral entries. For rank three these are the
Plücker tests of Lemma 3.8 in the frame of (3.6.4).
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

open IsUltrametricDist

private lemma unitriangular_det (u : Upper v) : u.val.val.det = 1 := by
  have ht : u.val.val.IsUpperTriangular := by
    intro i j h
    have hij : j < i := h
    rw [Upper.lower u hij.le,ite_eq_right hij.ne']
  rw [Matrix.det_of_isUpperTriangular ht]
  exact prod_eq_one (fun i _ => by rw [Upper.lower u le_rfl,ite_eq_left rfl])

private lemma unit_order_det (v : FinPlace K) (x : Base) (i : B) :
    ‖(iwasawaDiagonal v (x.diagonal i)).val.det‖ = 1 := by
  change ‖(Matrix.diagonal (fun j => power v (x.diagonal i j))).det‖ = 1
  rw [Matrix.det_diagonal,norm_prod,Fin.prod_univ_three,norm_power,norm_power,norm_power,
    ← zpow_add₀ v.step_pos.ne',← zpow_add₀ v.step_pos.ne']
  have h : -x.diagonal i 0 + -x.diagonal i 1 + -x.diagonal i 2 = 0 := by
    change - -((x.a i : ℤ) + x.b i) + -(x.a i : ℤ) + -(x.b i : ℤ) = 0
    ring
  rw [h,zpow_zero]

private lemma row_bound {x : Base} {u : Uppers v} (i : B)
    (hy : ‖lastRoot u i * power v (x.b i)‖ ≤ 1) (j : B) (hj : j ≠ 0) (l : B) :
    ‖((u i).val * iwasawaDiagonal v (x.diagonal i)).val j l‖ ≤ 1 := by
  change ‖((u i).val.val * Matrix.diagonal (fun j => power v (x.diagonal i j))) j l‖ ≤ 1
  rw [Matrix.mul_diagonal]
  by_cases h : l ≤ j
  · rw [Upper.lower _ h]
    split
    next h' =>
      subst l
      rw [one_mul,norm_power]
      apply zpow_le_one_of_nonpos₀ v.one_lt_step.le
      have he := (by decide : ∀ j : B, j ≠ 0 → j = 1 ∨ j = 2) j hj
      rcases he with rfl|rfl
      · change -(x.a i : ℤ) ≤ 0
        omega
      · change -(x.b i : ℤ) ≤ 0
        omega
    next => simp
  · have hj' : j = 1 := (by decide : ∀ j l : B, j ≠ 0 → ¬l ≤ j → j = 1) j l hj h
    have hl : l = 2 := (by decide : ∀ j l : B, j ≠ 0 → ¬l ≤ j → l = 2) j l hj h
    subst j l
    exact hy

public lemma Lifts.integral {χ : Scale v} {f : Section v} {F : Bundle v}
    (h : Lifts χ f F) (hf : supported v f) : integralModel v F := by
  intro T κ w d g hn
  obtain ⟨u,m,k,rfl⟩ := frame_exists g
  rw [h,value] at hn
  split at hn
  next he =>
    obtain ⟨_,hd,hy⟩ := hf _ _ _ _ (right_ne_zero_of_mul hn)
    refine ⟨hd,fun i => ?_⟩
    let x := Base.read T κ m
    have hm : m i = x.diagonal i := congrFun he.symm i
    simp only [matrixTuple,hm,Units.val_mul]
    constructor
    · rw [Matrix.det_mul,Matrix.det_mul,unitriangular_det,one_mul,norm_mul,unit_order_det,
        finitePlaceIntegralSubgroup_norm_det v (k i).property,one_mul]
    · intro j hj l
      rw [Matrix.mul_apply]
      apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
      intro a _
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (finitePlaceIntegralEntryNorm v (k i).property a l)).trans
        (row_bound (x := x) (u := u) i (hy i) j hj a)
  next => exact (hn rfl).elim

end TruthMines.Results.TripleProductBasic
