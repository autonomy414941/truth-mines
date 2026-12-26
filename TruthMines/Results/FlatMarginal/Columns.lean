module

public import TruthMines.Results.FlatMarginal.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Orthonormal column embeddings and their adjoints
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.FlatMarginal

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {I S J E R : Type} [Fintype I] [Fintype S] [Fintype J] [Fintype E] [Fintype R]
variable {η c : ℝ}

theorem vec_sum {A : Type} (s : Finset A) (v : A → Vec R) (r : R) :
    (∑ a ∈ s, v a) r = ∑ a ∈ s, v a r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [sum_insert h, sum_insert h, PiLp.add_apply, ih]

def takeCol (j : J) (x : Vec (S × J)) : Vec S :=
  WithLp.toLp 2 fun s => x (s, j)

theorem sum_place (x : Vec (S × J)) :
    ∑ j : J, place j (takeCol j x) = x := by
  apply PiLp.ext
  intro p
  rw [vec_sum]
  simp [place, takeCol]

theorem norm_place_sq (j : J) (x : Vec S) :
    ‖place j x‖^2 = ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun i _ => ?_
  simp [place, apply_ite]

theorem norm_col_sq (x : Vec (S × J)) :
    ∑ j : J, ‖takeCol j x‖^2 = ‖x‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq, takeCol, Fintype.sum_prod_type]
  rw [sum_comm]

theorem place_inner (j : J) (x : Vec (S × J)) (y : Vec S) :
    ⟪x, place j y⟫_ℂ = ⟪takeCol j x, y⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single j]
  · simp [place, takeCol]
  · intro k _ hk
    simp [place, hk]
  · simp

theorem col_mass (z : Vec (S × J)) (hz : ‖z‖ = 1) :
    ∃ j : J, 1 ≤ (Fintype.card J : ℝ) * ‖takeCol j z‖^2 := by
  by_contra! h
  have hne : (univ : Finset J).Nonempty := by
    by_contra ha
    have h' := norm_col_sq z
    rw [not_nonempty_iff_eq_empty.mp ha, sum_empty, hz] at h'
    norm_num at h'
  have hsum := sum_lt_sum_of_nonempty hne fun i _ => h i
  rw [← mul_sum, norm_col_sq, hz, sum_const, nsmul_eq_mul, card_univ] at hsum
  linarith


end TruthMines.Results.FlatMarginal
