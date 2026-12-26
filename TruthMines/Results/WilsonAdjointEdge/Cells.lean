module
public import TruthMines.Results.WilsonAdjointEdge.Level
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Energy control on almost all active cells and selection of an amplitude threshold. -/

open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice

abbrev Errors := Grid → Fin 4 → ℝ

def total (s : Finset Grid) (e : Errors) :=
  ∑ i, ∑ z ∈ edges s i, e z i

def starCost (e : Errors) (z : Grid) := ∑ w ∈ corners 0, ∑ i, e (z+w) i

structure Control (s : Finset Grid) (g : Grid → ℝ) (e : Errors) (Q : ℝ) : Prop where
  support : Outside s g
  nn : ∀ z, 0 ≤ g z
  unit : sizeSq s g = 1
  outside : ∀ i z, z ∉ edges s i → e z i = 0
  diff : ∀ z i, (g (z+step i) - g z)^2 ≤ e z i
  bound : total s e ≤ Q

variable {s : Finset Grid} {g : Grid → ℝ} {e : Errors} {t δ Q r : ℝ}

namespace Control

theorem pos (h : Control s g e Q) (z : Grid) (i : Fin 4) : 0 ≤ e z i :=
  (sq_nonneg _).trans (h.diff z i)

theorem free_le (h : Control s g e Q) : free s g ≤ Q :=
  le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun z _ => h.diff z i) h.bound

theorem star_le (h : Control s g e Q) (u : Finset Grid) :
    (∑ z ∈ u, starCost e z) ≤ 16 * Q := by
  unfold starCost
  rw [Finset.sum_comm]
  have hh (w : Grid) : (∑ z ∈ u, ∑ i, e (z+w) i) ≤ Q := by
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun i _ => sum_shift_le (e := fun z => e z i)
      (fun z => h.pos z i) (h.outside i) u w).trans h.bound
  exact (Finset.sum_le_sum (s := corners 0) fun w _ => hh w).trans (by simp [corners_card])

theorem star_ge (h : Control s g e Q) {y z : Grid} (hy : y ∈ corners z) (i : Fin 4) :
    e y i ≤ starCost e z := by
  have ha (b : Grid) : 0 ≤ ∑ j, e (z+b) j := Finset.sum_nonneg fun _ _ => h.pos _ _
  apply le_trans _ (Finset.single_le_sum (fun b _ => ha b) (corner_diff.mp hy))
  rw [add_sub_cancel]
  exact Finset.single_le_sum (f := fun j => e y j) (fun _ _ => h.pos _ _) (Finset.mem_univ i)

theorem star_osc (h : Control s g e Q) {z y : Grid} (hy : y ∈ corners z)
    (hr : 0 < r) (hs : starCost e z ≤ r^2) : |g y - g z| ≤ 4*r := by
  apply corner_bound hy g hr.le
  intro w hw i
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr.le]
  exact Real.sqrt_le_sqrt ((h.diff w i).trans ((h.star_ge hw i).trans hs))

theorem few_bad (h : Control s g e Q) (u : Finset Grid) (hr : 0 < r) :
    (u.card : ℝ) ≤ (u.filter fun z => starCost e z ≤ r^2).card + 16 * Q / r^2 := by
  let b := u.filter fun z => ¬ starCost e z ≤ r^2
  have h1 : (b.card : ℝ) * r^2 ≤ 16*Q := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun z hz => (lt_of_not_ge (Finset.mem_filter.mp hz).2).le
      ).trans (h.star_le b)
  have h2 := (le_div_iff₀ (by positivity : 0 < r^2)).mpr h1
  have hh : ((u.filter fun z => starCost e z ≤ r^2).card : ℝ) + b.card = u.card := by
    rw [← Nat.cast_add]
    exact congrArg (Nat.cast : ℕ → ℝ) (Finset.card_filter_add_card_filter_not (s := u)
      (fun z => starCost e z ≤ r^(2:ℕ)))
  linarith

end Control

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
