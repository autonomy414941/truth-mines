module

public import TruthMines.Results.DiscreteCircle.Hull
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

/-!
# Square fillings with prescribed boundary multiplicity

An integral chain is a list of oriented squares, with repetitions
allowed. Equality of signed edge counts is tested against every
antisymmetric integer weight. In particular one can test on any
single oriented edge by assigning it +1, its reverse −1 and all
other edges zero.

A rational chain can be specified by a positive common denominator m
and an integral chain with boundary m times the rim. Its cost is the
number of squares divided by m. Reversal absorbs negative signs.
-/

@[expose] public section

namespace TruthMines.Results.DiscreteCircle


variable {n m k a b : ℕ}

theorem Possible.add (h : Possible n m a) (g : Possible n k b) :
    Possible n (m+k) (a+b) := by
  obtain ⟨Q, ⟨hq, hQ⟩, rfl⟩ := h
  obtain ⟨R, ⟨hr, hR⟩, rfl⟩ := g
  refine ⟨Q ++ R, ⟨?_, ?_⟩, List.length_append⟩
  · intro q hq'
    exact (List.mem_append.mp hq').elim (hq q) (hr q)
  · intro w hw
    rw [total, List.map_append, List.sum_append, ← total, ← total, hQ w hw, hR w hw]
    simp [add_mul]

theorem Possible.empty (n : ℕ) : Possible n 0 0 := by
  refine ⟨[], ⟨by simp, ?_⟩, rfl⟩
  simp [total]

theorem Possible.copies (r : ℕ) (h : Possible n m a) : Possible n (r*m) (r*a) := by
  induction r with
  | zero => simp [Possible.empty]
  | succ r ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact ih.add h

/-- A bound on the circulation around every valid square gives
a lower bound on any filling. -/
theorem Possible.dual (h : Possible n m a) {w : Weight} (hw : Skew w)
    (D : ℤ) (hc : ∀ q : Square, q.valid n → q.value w ≤ D) :
    (m : ℤ) * rim w n ≤ a * D := by
  obtain ⟨Q, ⟨hq, hQ⟩, rfl⟩ := h
  rw [← hQ w hw]
  clear hQ
  induction Q with
  | nil => simp [total]
  | cons q Q ih =>
    have hv := hc q (hq _ List.mem_cons_self)
    have ht := ih (fun r hr ↦ hq _ (List.mem_cons_of_mem q hr))
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul] at ht ⊢
    omega

end TruthMines.Results.DiscreteCircle
