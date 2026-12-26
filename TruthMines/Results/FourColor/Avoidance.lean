module

public import TruthMines.Results.FourColor.Cylinder
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Criticality and two-sided boundary conditions

Fix i. The weight of an interval avoiding i has second difference equal
to (1 − 4p(i)) times the weight. Positivity on arbitrarily long intervals
forces p(i) ≤ 1/4 and hence equality for all four colors. With a fixed
word on one side, the avoidance weights are now affine in the length.
Taking slopes on both sides gives the nonnegativity in `boundary_nonneg`.
Its equality case for words omitting i is the key additional constraint.
-/

@[expose] public section


namespace TruthMines.Results.FourColor

open Finset
noncomputable section

private theorem slope_nonneg {a b : ℝ} (h : ∀ n : ℕ, 0 ≤ a + n * b) : 0 ≤ b := by
  by_contra! hb
  obtain ⟨n, hn⟩ := exists_nat_gt (a / -b)
  have := (div_lt_iff₀ (neg_pos.mpr hb)).mp hn
  linarith [h n]

private theorem concave_bound (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hu : a 0 = 1)
    (t : ℝ) (hd : ∀ n, a (n+2) - 2 * a (n+1) + a n = (1 - 2 * t) * a n) :
    t ≤ 1/2 := by
  by_contra! ht
  have hc : 1 - 2 * t < 0 := by linarith
  let d (n : ℕ) := a (n+1) - a n
  have dec (n) : d (n+1) ≤ d n := by
    unfold d
    linarith [hd n, mul_nonpos_of_nonpos_of_nonneg hc.le (ha n)]
  have pos (n) : 0 ≤ d n := by
    have le (k : ℕ) : d (n+k) ≤ d n := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (dec _).trans ih
    apply slope_nonneg (a := a n)
    intro k
    apply (ha (n+k)).trans
    induction k with
    | zero => simp
    | succ k ih =>
      have := le k
      unfold d at *
      push_cast
      rw [← Nat.add_assoc]
      linarith
  have lower (n) : 1 ≤ a n := by
    induction n with
    | zero => exact hu.ge
    | succ n ih => exact ih.trans (sub_nonneg.mp (pos n))
  apply hc.not_ge
  apply slope_nonneg (a := d 0)
  intro n
  apply (pos n).trans
  induction n with
  | zero => simp
  | succ n ih =>
    unfold d at *
    push_cast
    linarith [hd n, mul_nonpos_of_nonpos_of_nonneg hc.le (sub_nonneg.mpr (lower n))]

variable {p : List Color → ℝ}

def avoid (p : List Color → ℝ) (i : Color) : Op p := total p - letter p i

def edge (p : List Color → ℝ) (i : Color) : Op p := 1 - letter p i

theorem avoid_sum (i : Color) :
    avoid p i = ∑ j ∈ univ.erase i, letter p j :=
  (sum_erase_eq_sub (mem_univ i)).symm

namespace OneDependent

variable (h : OneDependent p)

theorem split_left (X : Op p) : h.val (total p * X) = 2 * h.val X := by
  simpa using h.split 1 X

theorem split_right (X : Op p) : h.val (X * total p) = 2 * h.val X := by
  simpa using h.split X 1

theorem avoid_nonneg (i : Color) (X Y : Op p)
    (hp : ∀ w, 0 ≤ h.val (X * word p w * Y)) (n : ℕ) :
    0 ≤ h.val (X * avoid p i ^ n * Y) := by
  induction n generalizing X with
  | zero => simpa using hp []
  | succ n ih =>
    rw [pow_succ', ← mul_assoc, avoid_sum, mul_sum, sum_mul, sum_mul, map_sum]
    refine sum_nonneg fun j _ => ?_
    rw [← avoid_sum]
    apply ih
    intro w
    simpa only [word_cons, mul_assoc] using hp (j :: w)

theorem letter_bound (i : Color) : h.val (letter p i) ≤ 1/2 := by
  apply concave_bound (fun n => h.val (avoid p i ^ n))
  · intro n
    simpa using h.avoid_nonneg i 1 1 (by intro w; simpa using h.weight_nonneg w) n
  · simp
  · intro n
    have calc_op : avoid p i ^ (n + 2) =
        total p * avoid p i ^ (n + 1) - letter p i * total p * avoid p i ^ n := by
      rw [pow_succ' _ (n+1), pow_succ' _ n]
      unfold avoid
      simp only [sub_mul, mul_sub, ← mul_assoc, letter_square, sub_zero]
      exact sub_right_comm _ _ _
    rw [calc_op, map_sub, h.split_left, h.split]
    ring

theorem half (i : Color) : h.val (letter p i) = 1/2 := by
  apply le_antisymm (h.letter_bound i)
  by_contra! hi
  have s := sum_lt_sum (s := univ) (fun j _ => h.letter_bound j) ⟨i, mem_univ i, hi⟩
  have ht : h.val (total p) = 2 := by simpa using h.split_left 1
  rw [← map_sum, ← show total p = ∑ j : Color, letter p j from rfl, ht, Fin.sum_univ_four] at s
  norm_num at s

@[simp] theorem edge_half (i : Color) : h.val (edge p i) = 1/2 := by
  rw [edge, map_sub, h.val_one, h.half]
  norm_num

theorem edge_left (i : Color) (X : Op p) :
    h.val (edge p i * avoid p i * X) = h.val (edge p i * X) := by
  have e : edge p i * letter p i = letter p i := by
    rw [edge, sub_mul, one_mul, letter_square, sub_zero]
  rw [avoid, mul_sub, sub_mul, map_sub, h.split, h.edge_half, e]
  rw [edge, sub_mul, one_mul, map_sub]
  ring

theorem edge_right (i : Color) (X : Op p) :
    h.val (X * avoid p i * edge p i) = h.val (X * edge p i) := by
  have e : letter p i * edge p i = letter p i := by
    rw [edge, mul_sub, mul_one, letter_square, sub_zero]
  rw [avoid, mul_sub, sub_mul, map_sub, h.split, h.edge_half, mul_assoc X, e]
  rw [edge, mul_sub, mul_one, map_sub]
  ring

theorem affine_left (i : Color) (X : Op p) (n : ℕ) :
    h.val (avoid p i ^ n * X) = h.val X + n * h.val (edge p i * X) := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    have t : h.val (avoid p i * X) = h.val X + h.val (edge p i * X) := by
      rw [avoid, edge, sub_mul, sub_mul, map_sub, map_sub, h.split_left, one_mul]
      ring
    rw [pow_succ, mul_assoc, ih, t, ← mul_assoc, h.edge_left]
    push_cast
    ring

theorem affine_right (i : Color) (X : Op p) (n : ℕ) :
    h.val (X * avoid p i ^ n) = h.val X + n * h.val (X * edge p i) := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    have t : h.val (X * avoid p i) = h.val X + h.val (X * edge p i) := by
      rw [avoid, edge, mul_sub, mul_sub, map_sub, map_sub, h.split_right, mul_one]
      ring
    rw [pow_succ', ← mul_assoc, ih, t, h.edge_right]
    push_cast
    ring

theorem left_nonneg (i : Color) (w : List Color) : 0 ≤ h.val (edge p i * word p w) := by
  apply slope_nonneg (a := h.val (word p w))
  intro n
  rw [← h.affine_left]
  simpa using h.avoid_nonneg i 1 (word p w) (by
    intro v
    simpa only [one_mul, ← word_append, val_word] using h.weight_nonneg (v ++ w)) n

theorem boundary_nonneg (i : Color) (w : List Color) :
    0 ≤ h.val (edge p i * word p w * edge p i) := by
  apply slope_nonneg (a := h.val (edge p i * word p w))
  intro n
  rw [← h.affine_right]
  simpa using h.avoid_nonneg i (edge p i * word p w) 1 (by
    intro v
    simpa only [mul_one, word_append, mul_assoc] using h.left_nonneg i (w ++ v)) n

/-- All the nonnegative boundary terms add up to zero when one sums over
the colors other than i. Thus *each* of the terms is zero. -/
theorem boundary (i : Color) (w : List Color) (hw : i ∉ w) :
    h.val (edge p i * word p w * edge p i) = 0 := by
  induction w with
  | nil =>
    simp only [word_nil, mul_one, edge, mul_sub, sub_mul, one_mul, mul_one,
      letter_square, sub_zero, map_sub, h.val_one, h.half]
    norm_num
  | cons j w ih =>
    simp only [List.mem_cons, not_or] at hw
    have s := h.edge_left i (word p w * edge p i)
    rw [← mul_assoc (edge p i) (word p w), ih hw.2, avoid_sum, mul_sum,
      sum_mul, map_sum] at s
    have eq : ∑ k ∈ univ.erase i, h.val (edge p i * word p (k :: w) * edge p i) = 0 := by
      simpa only [word_cons, mul_assoc] using s
    exact (sum_eq_zero_iff_of_nonneg (fun k _ => h.boundary_nonneg i (k :: w))).mp
      eq j (mem_erase.mpr ⟨Ne.symm hw.1, mem_univ _⟩)

end OneDependent
end
end TruthMines.Results.FourColor
