module

public import TruthMines.Results.DiscreteCircle.Chains
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Moving between cycle lengths

Prepend a zero bit to a filling. To recover the larger rim, insert
one strip of n squares along the first half of the old rim per copy
of the cycle. This leaves the saving over the triangular number
unchanged. We can propagate upper bounds forward and lower bounds
backward.
-/

@[expose] public section

namespace TruthMines.Results.DiscreteCircle

private def stretch (q : Square) : Square := ⟨2*q.a, 2*q.b, 2*q.c, 2*q.d⟩

private def cell (i : ℕ) : Square :=
  ⟨2*rise i, 2*rise i+1, 2*rise (i+1)+1, 2*rise (i+1)⟩

private def strip (n : ℕ) := (List.range n).map cell

private def low (w : Weight) : Weight := fun x y ↦ w (2*x) (2*y)

private def high (w : Weight) : Weight := fun x y ↦ w (2*x+1) (2*y+1)

variable {n m a : ℕ} {w : Weight}

private theorem valid_strip (q : Square) (h : q ∈ strip n) : q.valid (n+1) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  have he := rise_adj (List.mem_range.mp hi)
  exact ⟨cross he.1, he.odd, (cross he.2.1).symm, he.even.symm⟩

private theorem telescoping (hw : Skew w) (n : ℕ) :
    total w (strip n) =
      w 0 1 + segment (high w) rise n + w (2*rise n+1) (2*rise n) - segment (low w) rise n := by
  induction n with
  | zero =>
    simp [total, strip, segment, hw 1 0]
  | succ n ih =>
    simp only [total, strip, segment, List.range_succ, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at ih ⊢
    simp only [cell, Square.value, high, low] at ih ⊢
    rw [hw (2*rise n) (2*rise n+1), hw (2*rise (n+1)) (2*rise n)]
    omega

private theorem rim_step (hw : Skew w) (n : ℕ) :
    rim w (n+1) = rim (low w) n + total w (strip n) := by
  rw [telescoping hw]
  unfold rim segment
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
    fall_succ, fall_zero, rise_succ, rise_zero, Nat.mul_zero, zero_add, low, high]
  ring

private theorem repeated (n m : ℕ) :
    ∃ R : List Square, (∀ q ∈ R, q.valid (n+1)) ∧ R.length = m*n ∧
      ∀ w, total w R = m * total w (strip n) := by
  induction m with
  | zero => exact ⟨[], by simp [total]⟩
  | succ m ih =>
    obtain ⟨R, hv, hl, ht⟩ := ih
    refine ⟨R ++ strip n, ?_, ?_, ?_⟩
    · intro q hq
      exact (List.mem_append.mp hq).elim (hv q) (valid_strip q)
    · simp [strip, hl, Nat.succ_mul]
    · intro w
      rw [total, List.map_append, List.sum_append, ← total, ← total, ht]
      simp [add_mul]

theorem Possible.step (h : Possible n m a) : Possible (n+1) m (a + m*n) := by
  obtain ⟨Q, ⟨hQ, he⟩, rfl⟩ := h
  obtain ⟨R, hv, hl, ht⟩ := repeated n m
  refine ⟨Q.map stretch ++ R, ⟨?_, ?_⟩, by simp [hl]⟩
  · intro q hq
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      obtain ⟨u, v, s, t⟩ := hQ _ hr
      exact ⟨u.even, v.even, s.even, t.even⟩
    · exact hv _ h
  · intro w hw
    have hlw : Skew (low w) := fun _ _ ↦ hw _ _
    rw [total, List.map_append, List.sum_append, List.map_map]
    change total (low w) Q + total w R = _
    rw [he _ hlw, ht, rim_step hw, mul_add]

theorem triangular_succ (n : ℕ) : (n+1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

theorem standard (n : ℕ) : Possible n 1 (n.choose 2) := by
  induction n with
  | zero =>
    refine ⟨[], ⟨by simp, ?_⟩, rfl⟩
    simp [rim, segment, total]
  | succ n ih =>
    simpa [triangular_succ] using ih.step

end TruthMines.Results.DiscreteCircle
