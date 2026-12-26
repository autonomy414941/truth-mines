module

public import TruthMines.Results.AdderSquare.Operator
public import TruthMines.Core.InformationTheory.BinaryAdder

/-!
# Applying the real operator bound to rows
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderSquare

open Finset Function Real
open scoped Classical

open TruthMines.Core.Analysis.ReverseMinkowski
open TruthMines.Core.InformationTheory.BinaryAdder

namespace Param

variable (v : Param) {Ω : Type} [Fintype Ω]

def size (f : Ω → ℝ) := lp v.a (fun x ↦ |f x|)

theorem size_nonneg (f : Ω → ℝ) : 0 ≤ v.size f := lp_nonneg _ (fun _ ↦ abs_nonneg _)

theorem size_power (f : Ω → ℝ) : v.size f ^ v.a = ∑ x, |f x|^v.a :=
  lp_power v.a_pos (fun _ ↦ abs_nonneg _)

theorem size_two (f : Ω → ℝ) :
    v.size f ^ 2 = lp (v.a/2) (fun x ↦ f x ^ 2) := by
  have hh : 0 ≤ ∑ x, |f x|^v.a := by positivity
  simp only [size, lp, sq_power, ← rpow_mul_natCast hh, Nat.cast_ofNat]
  rw [inv_div, div_eq_mul_inv, mul_comm (2:ℝ)]

private theorem row_ineq (f g : Ω → ℝ) :
    v.size f^2 + v.size g^2 ≤ lp (v.a/2) (fun x ↦ f x^2 + g x^2) := by
  rw [size_two, size_two]
  rcases v.a_le.eq_or_lt with he|hl
  · simp [he, lp, sum_add_distrib]
  let F (i : Bool) (x : Ω) := if i then f x^2 else g x^2
  have hn (i x) : 0 ≤ F i x := by unfold F; split <;> positivity
  have h := reverse_minkowski (half_pos v.a_pos) (by linarith) F hn (fun _ ↦ 1)
    (fun _ ↦ zero_le_one)
  simpa only [Fintype.sum_bool, mul_one, one_mul, show F true = fun x ↦ f x^2 from rfl,
    show F false = fun x ↦ g x^2 from rfl] using h

/-- After applying the one-coordinate transform, use reverse Minkowski
to put the squared row norms back together. -/
theorem rows {n : ℕ} (f : Output 2 (n+1) → ℝ) :
    v.size (fun s : Output 2 n ↦ v.realPart (fun k ↦ f (Fin.cons k s)))^2 +
    v.size (fun s : Output 2 n ↦ v.imagPart (fun k ↦ f (Fin.cons k s)))^2 ≤
      v.C^2 * v.size f^2 := by
  let G (s : Output 2 n) (k : Fin 3) := f (Fin.cons k s)
  let A (s) := v.realPart (G s)
  let B (s) := v.imagPart (G s)
  have he : lp (v.a/2) (fun s ↦ v.size (G s)^2) = v.size f^2 := by
    rw [size_two v f]
    simp only [lp, sq_power, abs_of_nonneg (v.size_nonneg _), v.size_power]
    rw [sum_cons (fun x : Output 2 (n+1) ↦ |f x| ^ v.a), sum_comm]
  have h : lp (v.a/2) (fun x ↦ A x^2 + B x^2) ≤
      lp (v.a/2) (fun s ↦ v.C^2 * v.size (G s)^2) := by
    have ha := v.a_pos
    exact rpow_le_rpow (by positivity)
      (sum_le_sum (fun s _ ↦ rpow_le_rpow (by positivity) (v.operator (G s)) (by positivity)))
      (by positivity)
  rw [lp_scale (half_pos v.a_pos) (fun _ ↦ sq_nonneg _) (sq_nonneg _), he] at h
  exact (v.row_ineq A B).trans h

end Param

end TruthMines.Results.AdderSquare
