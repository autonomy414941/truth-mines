module

public import TruthMines.ManyAdder.Words

/-!
# Tilting one coordinate and summing it out
-/

@[expose] public section

noncomputable section

namespace TruthMines.ManyAdder

open Finset Function Real
open scoped Classical

variable {h n : ℕ}

def tilt (p : Weights h (n+1)) (x y : ℝ) : Weights h n :=
  fun i u ↦ ∑ b : Bool, (if b then x else y) * p i (Fin.cons b u)

theorem term_count (b : Word h) (x y : ℝ) :
    term (count b) x y = ∏ i, if b i then x else y := by
  have he := card_filter_add_card_filter_not (s := univ) (fun i ↦ b i = true)
  rw [card_univ, Fintype.card_fin] at he
  rw [prod_ite, prod_const, prod_const, term, count]
  dsimp
  congr 2
  omega

/-- Each slice is indexed by the first count. Adding the slices with
homogeneous weights gives a convolution in one fewer coordinate. -/
theorem sum_slices (p : Weights h (n+1)) (s : Output h n) (x y : ℝ) :
    ∑ k : Count h, term k x y * mass p (Fin.cons k s) = mass (tilt p x y) s := by
  simp only [mass_cons, mul_sum, mul_ite, mul_zero, ite_and]
  rw [sum_comm]
  have he (b : Word h) :
      ∑ k : Count h, ∑ u : Inputs h n, (if count b = k then
        if output u = s then term k x y * (∏ i, p i (Fin.cons (b i) (u i))) else 0 else 0) =
      ∑ u : Inputs h n, if output u = s then term (count b) x y *
        (∏ i, p i (Fin.cons (b i) (u i))) else 0 := by
    rw [sum_comm]
    simp
  simp only [he]
  rw [sum_comm, mass]
  apply sum_congr rfl
  intro u _
  by_cases hu : output u = s
  · simp only [hu, ite_true, tilt, Fintype.prod_sum, prod_mul_distrib, term_count]
  · simp [hu]

def chance (p : Weights h (n+1)) (i : Fin h) : ℝ :=
  ∑ u : Word n, p i (Fin.cons true u)

variable {p : Weights h (n+1)}

private theorem sum_branches (hp : Valid p) (i : Fin h) :
    chance p i + ∑ u : Word n, p i (Fin.cons false u) = 1 := by
  have he := hp.2 i
  rwa [sum_cons, Fintype.sum_bool] at he

theorem chance_nonneg (hp : Valid p) (i : Fin h) : 0 ≤ chance p i :=
  sum_nonneg fun _ _ ↦ hp.1 _ _

theorem chance_le (hp : Valid p) (i : Fin h) : chance p i ≤ 1 :=
  (le_add_of_nonneg_right (sum_nonneg (s := univ)
    (fun u : Word n ↦ fun _ ↦ hp.1 i (Fin.cons false u)))).trans_eq (sum_branches hp i)

theorem tilt_total (hp : Valid p) (i : Fin h) (x y : ℝ) :
    ∑ u, tilt p x y i u = chance p i * x + (1 - chance p i) * y := by
  simp only [tilt, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, sum_add_distrib,
    ← mul_sum]
  have he := sum_branches hp i
  unfold chance at *
  linear_combination y * he

theorem tilt_nonneg (hp : Valid p) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (i : Fin h) (u : Word n) : 0 ≤ tilt p x y i u := by
  apply sum_nonneg
  intro b _
  exact mul_nonneg (by split <;> positivity) (hp.1 _ _)

theorem tilt_pos (hp : Valid p) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (i : Fin h) : 0 < ∑ u, tilt p x y i u := by
  rw [tilt_total hp]
  rcases (chance_nonneg hp i).eq_or_lt with he|he
  · simpa [← he] using hy
  exact add_pos_of_pos_of_nonneg (mul_pos he hx)
    (mul_nonneg (sub_nonneg.mpr (chance_le hp i)) hy.le)

end TruthMines.ManyAdder
