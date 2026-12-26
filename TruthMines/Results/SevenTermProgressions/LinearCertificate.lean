module

public import TruthMines.Results.SevenTermProgressions.Basic
import Mathlib.Tactic.NormNum

/-!
# A finite certificate for the seven-position linear test

The weights are from Lewis, *Periodic components*, section on linear
tests at shorter lengths. Instead of enumerating vertices of the polygons,
we certify each cost by two of the margin inequalities. This works even
for the extra binary carry patterns in our enumeration that cannot occur
in an actual row.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.SevenTermProgressions.LinearTest

/-- Mirror the first four rows and the first five columns. -/
def knot (i r : ℕ) : ℤ :=
  match min i (6-i), min r (9-r) with
  | 0, 0 => 10
  | 0, 1 => 6
  | 0, 2 => 3
  | 0, 3 => 1
  | 1, 0 => 8
  | 1, 1 => 8
  | 1, 2 => 6
  | 1, 3 => 2
  | 2, 0 => -8
  | 2, 1 => -8
  | 2, 2 => -5
  | 2, 3 => 1
  | 3, 0 => -20
  | 3, 1 => -12
  | 3, 2 => -8
  | 3, 3 => -8
  | _, _ => 0

def slope (i r : ℕ) : ℤ := knot i (r+1) - knot i r

/-- The first i bits of the mask encode the carries by the i-th position. -/
def carry (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => k%2 + carry (k/2) i

def cell (a b k i : ℕ) : ℕ := a + i*b + carry k i

def label (a b k i : ℕ) : ℕ := cell a b k i % 12

def half (a b k i : ℕ) : ℕ := cell a b k i / 2

def sum7 (f : ℕ → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

theorem sum7_eq (f : ℕ → ℤ) : sum7 f = ∑ i ∈ range 7, f i := by
  norm_num [sum7, sum_range_succ]

/-- The cost is U times the initial remainder plus V times the step
remainder plus W times the period. -/
def U (a b k : ℕ) : ℤ := sum7 fun i => slope i (label a b k i)

def V (a b k : ℕ) : ℤ := sum7 fun i => i * slope i (label a b k i)

def W (a b k : ℕ) : ℤ :=
  sum7 fun i => knot i (label a b k i) - slope i (label a b k i) * carry k i

def affine (a b k : ℕ) : Bool :=
  (List.range 7).all fun i =>
    half a b k i + i * half a b k 0 == half a b k 0 + i * half a b k 1

/-- For i < j, multiply the cost by j-i to write it as
A times remainder i plus B times remainder j plus a multiple of the
period. Negative coefficients use the upper margin. -/
def pair (k : ℕ) (u v w : ℤ) (i j : ℕ) : Bool :=
  let A := j*u-v
  let B := v-i*u
  (A != 0 || B != 0) &&
    decide (0 ≤ ((j : ℤ) - i)*w + A*carry k i + B*carry k j + min A 0 + min B 0)

private def pairs : List (ℕ × ℕ) :=
  [(0,6), (2,4), (1,3), (2,6), (0,4), (0,5), (4,6), (0,2),
   (3,6), (1,6), (1,5), (0,3), (3,5), (1,4), (2,5)]

private def test (a b k : ℕ) : Bool :=
  !((List.range 7).all fun i => label a b k i < 9) ||
  let u := U a b k
  let v := V a b k
  let w := W a b k
  (u == 0 && v == 0 && w == 0 && affine a b k) ||
    pairs.any fun p => pair k u v w p.1 p.2

set_option maxHeartbeats 6400000 in
private theorem check : ((List.range 64).all fun k => (List.range 9).all fun a =>
    (List.range 12).all fun b => test a b k) = true := by
  decide +kernel

theorem certificate {a b k : ℕ} (ha : a < 9) (hb : b < 12) (hk : k < 64)
    (hl : ∀ i < 7, label a b k i < 9) :
    (U a b k = 0 ∧ V a b k = 0 ∧ W a b k = 0 ∧ affine a b k = true) ∨
    (∃ i j : ℕ, i < j ∧ j < 7 ∧ pair k (U a b k) (V a b k) (W a b k) i j = true) := by
  have H := check
  simp only [List.all_eq_true, List.mem_range] at H
  have h := H k hk a ha b hb
  have valid : ((List.range 7).all fun i => label a b k i < 9) = true := by simpa using hl
  simp [test, valid, and_assoc] at h
  rcases h with h | ⟨i,j,hp,he⟩
  · exact Or.inl h
  · have hh : (pairs.all fun z => z.1 < z.2 && z.2 < 7) = true := by decide +kernel
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hh
    exact Or.inr ⟨i,j,(hh (i,j) hp).1,(hh (i,j) hp).2,he⟩

end TruthMines.Results.SevenTermProgressions.LinearTest
