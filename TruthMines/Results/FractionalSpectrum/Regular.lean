module

public import TruthMines.Results.FractionalSpectrum.Pentagon
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quadratic form estimates for constant row sums. -/

@[expose] public noncomputable section

open scoped Classical Matrix
open Finset Matrix
namespace TruthMines.Results.FractionalSpectrum

variable {I : Type} [Fintype I]

theorem form_IdK (x : I → ℝ) : form (IdK I) x = ∑ i, x i ^ 2 := by
  simp [form, IdK, mul_ite, ite_mul, sq]

theorem form_flat (c : ℝ) (x : I → ℝ) : form (flat I c) x = c * (∑ i, x i) ^ 2 := by
  simp only [form, flat, of_apply, sq, sum_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem form_smul (A : Mat I) (x : I → ℝ) (c : ℝ) :
    form (c • A) x = c * form A x := by
  simp only [form, Matrix.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

omit [Fintype I] in
theorem IdK_symm (i j : I) : IdK I i j = IdK I j i := by
  simp [IdK, eq_comm]

theorem variance (I : Type) [Fintype I] [Nonempty I] :
    (IdK I - flat I (1 / Fintype.card I)).PosSemidef := by
  apply psd
  · intro i j
    simp [IdK, flat, eq_comm]
  intro x
  rw [form_sub, form_IdK, form_flat, sub_nonneg, div_mul_eq_mul_div, one_mul]
  have h : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_iff₀ h).mpr
  simpa using sum_mul_sq_le_sq_mul_sq univ x (fun _ => 1)

/-- The upper bound on the quadratic form, allowing signs on entries. -/
theorem regular_upper {A B : Mat I} {r : ℝ}
    (hs : ∀ i j, A i j = A j i) (hs' : ∀ i j, B i j = B j i)
    (hr : ∀ i, ∑ j, B i j = r)
    (le : ∀ i j a b, a * A i j * b ≤ B i j * (a^2 + b^2) / 2) :
    (r • IdK I - A).PosSemidef := by
  apply psd
  · intro i j
    simp only [Matrix.sub_apply,Matrix.smul_apply,hs i j,IdK_symm i j]
  intro x
  rw [form_sub,form_smul,form_IdK,sub_nonneg]
  have left : ∑ i, ∑ j, B i j * x i ^ 2 = r * ∑ i, x i ^ 2 := by
    simp_rw [← sum_mul, hr]
    rw [mul_sum]
  have right : ∑ i, ∑ j, B i j * x j ^ 2 = r * ∑ i, x i ^ 2 := by
    rw [sum_comm]
    convert left using 2
    rename_i i _
    exact sum_congr rfl fun j _ => by rw [hs' i j]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => le i j (x i) (x j)) ?_
  simp only [mul_add, ← sum_div, sum_add_distrib, left, right]
  linarith

theorem regular {A : Mat I} {r : ℝ}
    (hs : ∀ i j, A i j = A j i) (hp : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, ∑ j, A i j = r) : Sandwich A (r • IdK I) := by
  constructor
  · apply regular_upper hs hs hr
    intro i j a b
    nlinarith [mul_nonneg (hp i j) (sq_nonneg (a-b))]
  · rw [← sub_neg_eq_add]
    apply regular_upper (by intro i j; simp only [Matrix.neg_apply, hs i j]) hs hr
    intro i j a b
    rw [Matrix.neg_apply]
    nlinarith [mul_nonneg (hp i j) (sq_nonneg (a+b))]

theorem neighbors_eq (i j : Site) : neighbors i j = neighbors j i := by
  simp [neighbors, Near, or_comm]

theorem neighbors_pos (i j : Site) : 0 ≤ neighbors i j := by
  simp [neighbors]
  split <;> norm_num

theorem neighbors_row (i : Site) : ∑ j, neighbors i j = 2 := by
  simp only [neighbors,of_apply,sum_boole]
  norm_cast
  revert i
  decide

theorem neighbors_bound : Sandwich neighbors ((2 : ℝ) • IdK Site) :=
  regular neighbors_eq neighbors_pos neighbors_row

theorem tensor_IdK (I : Type) (n : ℕ) : tensor (IdK I) n = IdK _ := by
  ext x y
  simp [tensor, IdK, prod_boole, funext_iff]

end TruthMines.Results.FractionalSpectrum
