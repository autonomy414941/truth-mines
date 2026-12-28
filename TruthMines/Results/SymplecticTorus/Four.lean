module

public import TruthMines.Results.SymplecticTorus.Statement
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action


/-- A nonzero vector and its three translates are independent for a pair
of anticommuting complex structures, without a choice of inner product. -/
lemma four_independent {E : Type} [AddCommGroup E] [Module ℝ E]
    (i j : E →ₗ[ℝ] E) (hi : ∀ v, i (i v) = -v) (hj : ∀ v, j (j v) = -v)
    (ha : ∀ v, j (i v) = -i (j v)) {x : E} (hx : x ≠ 0) :
    LinearIndependent ℝ ![x,i x,j x,i (j x)] := by
  apply Fintype.linearIndependent_iff.mpr
  intro l he
  rw [Fin.sum_univ_four] at he
  let y := l 0 • x + l 1 • i x + l 2 • j x + l 3 • i (j x)
  change y = 0 at he
  have h : (l 0 ^ 2 + l 1 ^ 2 + l 2 ^ 2 + l 3 ^ 2) • x = 0 := by
    calc
      _ = l 0 • y - l 1 • i y - l 2 • j y - l 3 • i (j y) := by
        simp only [y, map_add, map_smul, map_neg, hi, hj, ha]
        module
      _ = _ := by simp [he]
  have hn := (smul_eq_zero.mp h).resolve_right hx
  intro k
  apply sq_eq_zero_iff.mp
  have h₀ : l 0 ^ 2 = 0 := by linarith [sq_nonneg (l 0),sq_nonneg (l 1),sq_nonneg (l 2),sq_nonneg (l 3)]
  have h₁ : l 1 ^ 2 = 0 := by linarith [sq_nonneg (l 1),sq_nonneg (l 2),sq_nonneg (l 3)]
  have h₂ : l 2 ^ 2 = 0 := by linarith [sq_nonneg (l 2),sq_nonneg (l 3)]
  have h₃ : l 3 ^ 2 = 0 := by linarith
  fin_cases k <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃

lemma four_le {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (i j : E →ₗ[ℝ] E) (hi : ∀ v, i (i v) = -v) (hj : ∀ v, j (j v) = -v)
    (ha : ∀ v, j (i v) = -i (j v)) {x : E} (hx : x ≠ 0) : 4 ≤ finrank ℝ E := by
  simpa only [Fintype.card_fin] using (four_independent i j hi hj ha hx).fintype_card_le_finrank

end TruthMines.Results.SymplecticTorus.Action
