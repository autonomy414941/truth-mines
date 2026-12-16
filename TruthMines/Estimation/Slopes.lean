module

public import TruthMines.Estimation.Solvable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Slopes of affine multipliers in the solvable radical

Retain the constants in the witnesses. The algebra need not be
defined to contain the identity. -/

@[expose] public noncomputable section

open scoped Classical ContDiff RealInnerProductSpace
open Finset Module LieAlgebra
namespace TruthMines.Estimation

attribute [local instance high] lieRingSelfModule

variable {V : Type*} [Fintype V]

def affine (v : Space V) (c : ℝ) : Smooth V := linear v + c • 1

@[simp] theorem eval_affine (v x : Space V) (c : ℝ) : (affine v c).val x = ⟪v, x⟫ + c := by
  simp [affine]

theorem IsAffine.rep {f : Smooth V} (hf : IsAffine f) : ∃ v c, f = affine v c := by
  obtain ⟨v, c, hv⟩ := hf
  exact ⟨v, c, func_ext fun x => (hv x).trans (eval_affine v x c).symm⟩

theorem affine_add (u v : Space V) (c d : ℝ) :
    affine (u + v) (c + d) = affine u c + affine v d := by
  apply func_ext
  intro x
  simp only [eval_add, eval_affine, inner_add_left]
  ring

theorem affine_sub (u v : Space V) (c d : ℝ) :
    affine (u - v) (c - d) = affine u c - affine v d := by
  apply func_ext
  intro x
  simp only [eval_sub, eval_affine, inner_sub_left]
  ring

theorem affine_smul (v : Space V) (c r : ℝ) :
    affine (r • v) (r * c) = r • affine v c := by
  apply func_ext
  intro x
  simp [real_inner_smul_left, mul_add]

theorem affine_zero (c : ℝ) : affine (0 : Space V) c = c • 1 := by
  apply func_ext
  intro x
  simp

theorem D_affine (v u : Space V) (c : ℝ) :
    D v (affine u c) = ⟪u, v⟫ • 1 := by
  simp [affine, D_linear, D_one]

def slopes (E : Operators V) : Submodule ℝ (Space V) where
  carrier := {u | ∃ (a : E) (c : ℝ), a ∈ radical ℝ E ∧ a.val = mult (affine u c)}
  zero_mem' := by
    refine ⟨0, 0, (radical ℝ E).zero_mem, ?_⟩
    simp [affine_zero]
  add_mem' := by
    rintro u v ⟨a, c, ha, he⟩ ⟨b, d, hb, hf⟩
    refine ⟨a + b, c + d, (radical ℝ E).add_mem ha hb, ?_⟩
    change a.val + b.val = _
    rw [he, hf, affine_add, mult_add]
  smul_mem' := by
    rintro r u ⟨a, c, ha, he⟩
    refine ⟨r • a, r * c, (radical ℝ E).smul_mem _ ha, ?_⟩
    change r • a.val = _
    rw [he, affine_smul, mult_scal]

variable {E : Operators V}

theorem scalar_radical (x : E) (c : ℝ) (hx : x.val = mult (affine 0 c)) :
    x ∈ radical ℝ E := by
  apply center_le_radical
  show ∀ y : E, ⁅y, x⁆ = 0
  intro y
  rw [← lie_skew, neg_eq_zero]
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, hx, affine_zero, mult_const, central]
  rfl

end TruthMines.Estimation
