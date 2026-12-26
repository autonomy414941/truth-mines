module

public import TruthMines.Results.LiftComposition.Statement
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A Slater determinant for each sheet of the parallel cover. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {R D : Type} [Fintype R] [Fintype D]

def parallel (R : Type) : Twist R := fun _ _ => false

private def slater [DecidableEq D] (x : D → D) : ℂ :=
  (Matrix.of fun i j => if x i = j then (1 : ℂ) else 0).det

private theorem slater_id (D : Type) [Fintype D] [DecidableEq D] : slater (id : D → D) = 1 := by
  have h : (Matrix.of fun i j : D => if id i = j then (1 : ℂ) else 0) = 1 := by
    ext i j
    simp [Matrix.one_apply]
  rw [slater,h, Matrix.det_one]

private theorem slater_swap [DecidableEq D] (x : D → D) {a b : D} (h : a ≠ b) :
    slater (x ∘ Equiv.swap a b) = -slater x := by
  let A : Matrix D D ℂ := Matrix.of fun i j => if x i = j then 1 else 0
  change (A.submatrix (Equiv.swap a b) id).det = -A.det
  rw [Matrix.det_permute, Equiv.Perm.sign_swap h]
  simp

private def full (R : Type) [Fintype R] : Wave R := fun x =>
  slater (fun i => x (false,i)) * slater (fun i => x (true,i))

omit [Fintype R] in
private theorem sheet_swap (x : Vertex R → Letter R) (s t : Bool) (a b : Letter R) :
    (fun i => (x ∘ Equiv.swap (s,a) (s,b)) (t,i)) =
    if s = t then (fun i => x (t,i)) ∘ Equiv.swap a b else fun i => x (t,i) := by
  split
  · subst t
    funext i
    simp only [Function.comp_apply,Equiv.swap_apply_def,Prod.mk.injEq,true_and]
    split
    · rfl
    split <;> rfl
  rename_i h
  funext i
  simp [Equiv.swap_apply_def,Ne.symm h]

private theorem full_swap (x : Vertex R → Letter R) (s : Bool) {a b : Letter R} (h : a ≠ b) :
    full R (x ∘ Equiv.swap (s,a) (s,b)) = -full R x := by
  cases s <;> unfold full <;> rw [sheet_swap,sheet_swap] <;> simp
  · rw [slater_swap (fun i => x (false,i)) h,neg_mul]
  rw [slater_swap (fun i => x (true,i)) h,mul_neg]

theorem parallel_zero (R : Type) [Fintype R] :
    ∃ w : Wave R, unit w ∧ logical (parallel R) w = 0 := by
  let Y := ∑ x, ‖full R x‖^2
  have hp : 0 < Y := by
    refine sum_pos' (fun _ _ => sq_nonneg _) ⟨Prod.snd,mem_univ _,?_⟩
    change 0 < ‖slater (id : Letter R → Letter R) * slater (id : Letter R → Letter R)‖^2
    simp [slater_id]
  let c := ((Real.sqrt Y)⁻¹ : ℝ)
  let w : Wave R := fun x => ↑c * full R x
  refine ⟨w,?_,?_⟩
  · simp only [unit,w,norm_mul,mul_pow,← Finset.mul_sum,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,c,inv_pow,Real.sq_sqrt hp.le]
    exact inv_mul_cancel₀ hp.ne'
  have h (s : Bool) (i j : Part R) (x : Vertex R → Letter R) :
      w x + w (x ∘ Equiv.swap (left s i) (right (parallel R) s i j)) = 0 := by
    have hh : ((false,i) : Letter R) ≠ (true,j) := by simp
    simp [w,left,right,parallel,full_swap x s hh]
  simp [logical,reject,h]

end TruthMines.Results.LiftComposition
