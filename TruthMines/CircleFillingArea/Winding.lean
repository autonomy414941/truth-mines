module

public import TruthMines.CircleFillingArea.RimLattice
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Ring

/-!
# Winding of three colors on a square filling

Regard the colors as the vertices of a triangle. When neighbors have
different colors the signed change around a four-cycle vanishes. Summing
over a grid cancels its interior edges. The signed chain hypothesis then
cancels the changes on the old sides, even if faces overlap.
-/

@[expose] public noncomputable section

open Finset

namespace TruthMines.CircleFillingArea.Rectangles.Lattice

variable {n t i : ℕ}

def turn (a b : Fin 3) : ℤ := ((b.val : ℤ) + 4 - a.val) % 3 - 1

lemma turn_rev (a b : Fin 3) : turn a b = -turn b a := by
  unfold turn
  omega

private lemma turn_two {a b c : Fin 3} (h : a ≠ b) (g : b ≠ c) :
    turn a b + turn b c = -2 * turn a c := by
  unfold turn
  omega

def winding (p : ℕ → Fin 3) (m : ℕ) : ℤ :=
  ∑ i ∈ range m, turn (p i) (p (i+1))

lemma winding_add (p : ℕ → Fin 3) (m n : ℕ) :
    winding p (m+n) = winding p m + winding (fun j ↦ p (m+j)) n := by
  simp only [winding, sum_range_add, Nat.add_assoc]

lemma winding_congr {p q : ℕ → Fin 3} (h : ∀ i ≤ n, p i = q i) :
    winding p n = winding q n := by
  apply sum_congr rfl
  intro i hi
  rw [h i (mem_range.mp hi).le, h _ (mem_range.mp hi)]

lemma winding_parity {p : ℕ → Fin 3} (h : ∀ i < n, p i ≠ p (i+1)) :
    winding p n % 2 = (n : ℤ) % 2 := by
  induction n with
  | zero => simp [winding]
  | succ n ih =>
    specialize ih fun i hi ↦ h i (by omega)
    have hu := h n (Nat.lt_succ_self _)
    have hm : turn (p n) (p (n+1)) = 1 ∨ turn (p n) (p (n+1)) = -1 := by
      unfold turn
      omega
    rw [winding, sum_range_succ, ← winding]
    omega

private lemma winding_blocks (p : ℕ → Fin 3) (n t : ℕ) :
    winding p (t*n) = ∑ i ∈ range n, winding (fun j ↦ p (t*i+j)) t := by
  induction n with
  | zero => simp [winding]
  | succ n ih => rw [Nat.mul_succ, winding_add, ih, sum_range_succ]

private lemma square_winding (c : ℕ → ℕ → Fin 3)
    (hx : ∀ i < t, ∀ j ≤ t, c i j ≠ c (i+1) j)
    (hy : ∀ i ≤ t, ∀ j < t, c i j ≠ c i (j+1)) :
    winding (fun i ↦ c i 0) t - winding (fun i ↦ c i t) t =
      winding (c 0) t - winding (c t) t := by
  let X (i j : ℕ) := turn (c i j) (c (i+1) j)
  let Y (j i : ℕ) := turn (c i j) (c i (j+1))
  have hg (i : ℕ) (hi : i < t) (j : ℕ) (hj : j < t) :
      X i j - X i (j+1) = Y j i - Y j (i+1) := by
    have ha := turn_two (hx i hi j hj.le) (hy (i+1) hi j hj)
    have hb := turn_two (hy i hi.le j hj) (hx i hi (j+1) hj)
    unfold X Y
    omega
  calc
    _ = ∑ i ∈ range t, ∑ j ∈ range t, (X i j - X i (j+1)) := by
      simp only [sum_range_sub']
      simp only [sum_sub_distrib, X, winding]
    _ = ∑ i ∈ range t, ∑ j ∈ range t, (Y j i - Y j (i+1)) := by
      exact sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦
        hg i (mem_range.mp hi) j (mem_range.mp hj)
    _ = _ := by
      rw [sum_comm]
      simp only [sum_range_sub']
      simp only [sum_sub_distrib, Y, winding]

private def change (c : Point n → Fin 3) (t : ℕ) (x y : Word n) : ℤ :=
  winding (c ∘ side t x y) t

private lemma change_reverse (ht : t % 2 = 0) (c : Point n → Fin 3) (x y : Word n) :
    change c t y x = -change c t x y := by
  unfold change winding
  rw [← sum_range_reflect _ t, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  simp only [Function.comp_apply]
  rw [show t-1-i = t-(i+1) by omega, show t-(i+1)+1 = t-i by omega,
    side_reverse ht (show i+1 ≤ t by omega), side_reverse ht hi'.le, turn_rev]

private def test (c : Point n → Fin 3) (t : ℕ) (x y : Word n) : ℝ :=
  (change c t x y : ℝ) / 2

private lemma edge_test (ht : t % 2 = 0) (c : Point n → Fin 3) (x y : Word n) :
    edge x y (test c t) = (change c t x y : ℝ) := by
  rw [edge, test, test, change_reverse ht c x y, Int.cast_neg]
  ring

private lemma rim_test (ht : t % 2 = 0) {q : Quad (Word n)} (hq : q.unit)
    {c : Point n → Fin 3}
    (hx : ∀ i < t, ∀ j ≤ t, c (grid t q i j) ≠ c (grid t q (i+1) j))
    (hy : ∀ i ≤ t, ∀ j < t, c (grid t q i j) ≠ c (grid t q i (j+1))) :
    q.rim (test c t) = 0 := by
  have h := square_winding (fun i j ↦ c (grid t q i j)) hx hy
  simp only [grid_bottom hq, grid_top hq, grid_left hq, grid_right hq] at h
  change change c t q.a q.b - change c t q.d q.c =
    change c t q.a q.d - change c t q.b q.c at h
  simp only [Quad.rim, Pi.add_apply, Pi.sub_apply, edge_test ht]
  exact_mod_cast (show change c t q.a q.b + change c t q.b q.c -
    change c t q.d q.c - change c t q.a q.d = 0 by omega)

/-- A coloring need only be proper on the indicated square grids. -/
theorem rim_winding_zero {N : ℕ} (ht : t % 2 = 0) (Q : Fin N → Quad (Word n))
    (hq : ∀ k, (Q k).unit) (hz : (∑ k, (Q k).rim) = path (cycleWord n) (2*n))
    {c : Point n → Fin 3}
    (hx : ∀ k i, i < t → ∀ j ≤ t, c (grid t (Q k) i j) ≠ c (grid t (Q k) (i+1) j))
    (hy : ∀ k i, i ≤ t → ∀ j < t, c (grid t (Q k) i j) ≠ c (grid t (Q k) i (j+1))) :
    winding (c ∘ rimPoint t n) (2*(t*n)) = 0 := by
  have h : path (cycleWord n) (2*n) (test c t) = 0 := by
    rw [← hz, Finset.sum_apply]
    exact sum_eq_zero fun k _ ↦ rim_test ht (hq k) (hx k) (hy k)
  simp only [path, Finset.sum_apply, edge_test ht] at h
  have he : ∑ i ∈ range (2*n), change c t (cycleWord n i) (cycleWord n (i+1)) = 0 := by
    rw [← Int.cast_sum] at h
    exact_mod_cast h
  rw [Nat.mul_left_comm, winding_blocks, ← he]
  exact sum_congr rfl fun i hi ↦ winding_congr fun j hj ↦ by
    simp only [Function.comp_apply, rim_side (mem_range.mp hi) hj]

end TruthMines.CircleFillingArea.Rectangles.Lattice
