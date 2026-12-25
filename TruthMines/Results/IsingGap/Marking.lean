module

public import TruthMines.Results.IsingGap.Paths
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Marking an extra edge

For fixed i, sum over all possible second endpoints j with weights
tanh J_ij. A simple path visits i at most once. We can charge the
extra weight to either the incoming or the outgoing step there, at
cost 1/36 each, independently of the vertex degree. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {J : Bonds V} {w : V → ℝ} {E : History V} {i x y : V}

private def budget (i x : V) : ℝ :=
  1 / 1024 + (if i = x then 1 / 36 else 2 / 36)

private theorem charge (hJ : Ferromagnetic J) {p : V} {b c a : ℝ}
    {g : V → ℝ} (hb : 0 ≤ b) (ha : 36 * strength J i p ≤ a)
    (hu : ∑ j, strength J i j * g j ≤ c * b) :
    ∑ j, strength J i j * (a * g j + if j = p then b else 0) ≤
      (c + 1 / 36) * (a * b) := by
  have hn : 0 ≤ a := by linarith [hJ.strength_nonneg i p]
  simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte,
    mul_left_comm (strength J i _) a, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left hu hn, mul_le_mul_of_nonneg_right ha hb]

omit [Fintype V] in
private theorem extra (J : Bonds V) (E : History V) (x y i j : V) :
    factor J (insert (i, j) E) x y ≤ factor J E x y + 1 := by
  unfold factor
  split_ifs <;> linarith

omit [Fintype V] in
private theorem same (J : Bonds V) (E : History V) (x y i j : V)
    (h : x ≠ i ∨ y ≠ j) (h' : y ≠ i ∨ x ≠ j) :
    factor J (insert (i, j) E) x y = factor J E x y := by
  have he : linked (insert (i, j) E) x y ↔ linked E x y := by
    simp only [linked, mem_insert, Prod.mk.injEq]
    tauto
  simp only [factor, he]

private theorem mark_step (hJ : Ferromagnetic J) (hw : ∀ i, 0 < w i)
    (hrow : (∑ j, strength J i j) ≤ 1 / 1024)
    {R : Finset V} (hx : x ∉ R) (hy : y ∈ R) (E : History V) (n : ℕ)
    (ih : (∑ j, strength J i j * paths J w (insert (i, j) E) n (R.erase y) y) ≤
      budget i y * paths J w E n (R.erase y) y) :
    (∑ j, strength J i j * (factor J (insert (i, j) E) x y *
      paths J w (insert (i, j) E) n (R.erase y) y)) ≤
      budget i x * (factor J E x y * paths J w E n (R.erase y) y) := by
  let b := paths J w E n (R.erase y) y
  let g := fun j => paths J w (insert (i, j) E) n (R.erase y) y
  have hb : 0 ≤ b := (paths_pos hJ hw ..).le
  have hxy : x ≠ y := by rintro rfl; contradiction
  by_cases hi : i = x
  · have he (j : V) : g j = b := by
      unfold g b
      rw [hi]
      exact (paths_ignore J w E n _ y x j hxy (fun c => hx (mem_of_mem_erase c))).1
    have hu : ∑ j, strength J i j * g j ≤ 1 / 1024 * b := by
      simp only [he, ← sum_mul]
      exact mul_le_mul_of_nonneg_right hrow hb
    rw [budget, ite_eq_left hi]
    have ha : 36 * strength J i y ≤ factor J E x y := by rw [hi]; exact factor_unmarked ..
    refine le_trans (sum_le_sum ?_) (charge hJ hb ha hu)
    intro j _
    apply mul_le_mul_of_nonneg_left _ (hJ.strength_nonneg _ _)
    change factor _ _ _ _ * g j ≤ _
    by_cases hj : j = y
    · rw [ite_eq_left hj, he]
      linarith [mul_le_mul_of_nonneg_right (extra J E x y i j) hb]
    · rw [ite_eq_right hj, add_zero, same J E x y i j (.inr (Ne.symm hj))
        (.inl (by rw [hi]; exact Ne.symm hxy))]
  by_cases hi' : i = y
  · have ha : 36 * strength J i x ≤ factor J E x y := by
      rw [hi', show strength J y x = strength J x y by unfold strength; rw [hJ.symm]]
      exact factor_unmarked ..
    rw [show budget i x = budget i y + 1 / 36 by simp [budget, Ne.symm hxy, hi']; ring]
    change (∑ j, strength J i j * g j) ≤ budget i y * b at ih
    refine le_trans (sum_le_sum ?_) (charge hJ hb ha ih)
    intro j _
    apply mul_le_mul_of_nonneg_left _ (hJ.strength_nonneg _ _)
    change factor _ _ _ _ * g j ≤ _
    by_cases hj : j = x
    · have he : g j = b := by
        unfold g b
        rw [hj]
        exact (paths_ignore J w E n _ y x i hxy (fun c => hx (mem_of_mem_erase c))).2
      rw [ite_eq_left hj, he]
      linarith [mul_le_mul_of_nonneg_right (extra J E x y i j) hb]
    · rw [ite_eq_right hj, add_zero, same J E x y i j (.inl (Ne.symm hi)) (.inr (Ne.symm hj))]
  have he (j : V) := same J E x y i j (.inl (Ne.symm hi)) (.inl (Ne.symm hi'))
  rw [show budget i x = budget i y by simp [budget, hi, hi']]
  simp only [he, mul_left_comm (strength J i _) (factor J E x y), ← mul_sum]
  rw [mul_left_comm (budget i y)]
  exact mul_le_mul_of_nonneg_left ih (factor_lower hJ ..)


theorem paths_mark (hJ : Ferromagnetic J) (hw : ∀ i, 0 < w i)
    (hrow : (∑ j, strength J i j) ≤ 1 / 1024)
    (E : History V) (n : ℕ) {R : Finset V} (hx : x ∉ R) :
    (∑ j, strength J i j * paths J w (insert (i, j) E) n R x) ≤ 1 / 17 * paths J w E n R x := by
  have hb (z : V) : 1 / 1024 ≤ budget i z ∧ budget i z ≤ 1 / 17 := by
    unfold budget
    split <;> norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb x).2 (paths_pos hJ hw ..).le)
  induction n generalizing R x with
  | zero =>
    simp only [paths, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow.trans (hb x).1) (hw x).le
  | succ n ih =>
    simp only [paths, mul_add, sum_add_distrib, ← sum_mul, mul_sum]
    rw [sum_comm (s := univ) (t := R)]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (hrow.trans (hb x).1) (hw x).le
    · exact sum_le_sum fun y hy => mark_step hJ hw hrow hx hy E n (ih (notMem_erase y R))

end TruthMines.Results.IsingGap
