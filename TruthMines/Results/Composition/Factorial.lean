module

public import TruthMines.Results.Composition.Histograms

/-!
# Logarithmic bounds for the sizes of multinomial fibers
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.Composition

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

variable {q s : ℕ}

def lf (n : ℕ) := log (n.factorial:ℝ)

theorem log_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : x*(log y-log x) ≤ y-x := by
  have hh := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at hh
  field_simp at hh
  linarith

theorem factorial_bounds (n : ℕ) (hn : 1 ≤ n) :
    n*log n - n + 1 ≤ lf n ∧ lf n ≤ n*log n - n + 1 + log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [lf]
  | succ k hk ih =>
    have hp : (0:ℝ) < k := by exact_mod_cast hk
    have hu : (0:ℝ) < k+1 := by positivity
    have he : lf (k+1) = lf k + log ((k:ℝ)+1) := by
      unfold lf
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
        log_mul hu.ne' (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne',add_comm]
    rw [he]
    push_cast
    constructor
    · linarith [log_ratio hp hu,ih.1]
    · linarith [log_ratio hu hp,ih.2]

theorem fiber_log {u : Fin q → ℕ} (ht : ∑ j, u j = s) :
    log ((fiber s u).card:ℝ) = lf s - ∑ j, lf (u j) := by
  have he : ((fiber s u).card:ℝ) * ∏ j, ((u j).factorial:ℝ) = (s.factorial:ℝ) := by
    exact_mod_cast fiber_size u ht
  have hp (j) (_ : j ∈ univ) : (0:ℝ) < (u j).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply eq_sub_of_add_eq
  unfold lf
  rw [← log_prod (fun j hj ↦ (hp j hj).ne'),← log_mul (Nat.cast_pos.mpr (fiber_pos ht)).ne'
    (prod_pos hp).ne',he]

theorem sum_labels {w : Fin s → Fin q} {u : Fin q → ℕ} (hw : tally w = u)
    (r : Fin q → ℝ) : ∑ i, r (w i) = ∑ c, u c * r c := by
  rw [← hw]
  simp only [tally,Nat.cast_sum,sum_mul]
  rw [sum_comm (f := fun c i ↦ ((if w i = c then 1 else 0 : ℕ):ℝ) * r c)]
  simp

theorem length_labels {w : Fin s → Fin q} {u : Fin q → ℕ} (hw : tally w = u) :
    ∑ i, (w i).val = ∑ c, u c * c.val := by
  exact_mod_cast sum_labels hw (fun i ↦ (i.val:ℝ))

end TruthMines.Results.Composition
