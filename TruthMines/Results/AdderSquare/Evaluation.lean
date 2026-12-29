module

public import TruthMines.Results.AdderSquare.Phase

/-!
# Phase evaluation and a lower bound for binary words
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderSquare

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder

variable {α : Type} [Fintype α] {n : ℕ}

def evaluate (B : Bool → α → ℂ) (f : (Fin n → α) → ℝ) (w : Word n) : ℂ :=
  ∑ u, (f u : ℂ) * ∏ j, B (w j) (u j)

private theorem sum_complex (f : (Fin (n+1) → α) → ℂ) :
    ∑ w, f w = ∑ b : α, ∑ u : Fin n → α, f (Fin.cons b u) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) ↦ α)) f, Fintype.sum_prod_type]
  rfl

theorem evaluate_cons (B : Bool → α → ℂ) (f : (Fin (n+1) → α) → ℝ)
    (b : Bool) (w : Word n) :
    evaluate B f (Fin.cons b w) =
      ∑ u : Fin n → α, (∑ k, B b k * (f (Fin.cons k u) : ℂ)) * ∏ j, B (w j) (u j) := by
  rw [evaluate, sum_complex, sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_mul]
  apply sum_congr rfl
  intro k _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

namespace Param

variable (v : Param)

private theorem input_cons (f : Word (n+1) → ℝ) (b : Bool) (w : Word n) :
    evaluate v.bit f (Fin.cons b w) =
      evaluate v.bit (fun u ↦ f (Fin.cons true u)) w +
      v.z b * evaluate v.bit (fun u ↦ f (Fin.cons false u)) w := by
  rw [evaluate_cons, evaluate, evaluate, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  rw [Fintype.sum_bool]
  simp [bit, add_mul, mul_assoc]

private theorem input_add (f g : Word n → ℝ) (w : Word n) :
    evaluate v.bit (fun u ↦ f u + g u) w = evaluate v.bit f w + evaluate v.bit g w := by
  simp only [evaluate, Complex.ofReal_add, add_mul, sum_add_distrib]

/-- At each coordinate the symmetric component has multiplier d and the
antisymmetric one has nonnegative multiplier 1−d. -/
theorem input_bound (f : Word n → ℝ) :
    v.d ^ n * (∑ u, f u)^2 ≤ (signs n).mean (fun w ↦ ‖evaluate v.bit f w‖^2) := by
  induction n with
  | zero =>
    simp [evaluate, Word, Complex.norm_real]
  | succ n ih =>
    let g (u : Word n) := f (Fin.cons true u) + f (Fin.cons false u)
    have he : ∑ u, f u = ∑ u, g u := by
      rw [BinaryAdder.sum_cons, Fintype.sum_bool, ← sum_add_distrib]
    rw [he, pow_succ', mul_assoc, signs_cons]
    refine (mul_le_mul_of_nonneg_left (ih g) v.d_pos.le).trans ?_
    rw [← (signs n).mul]
    apply Law.mono
    intro w _
    rw [input_cons, input_cons]
    unfold g
    rw [input_add]
    exact v.binary_energy _ _

end Param

end TruthMines.Results.AdderSquare
