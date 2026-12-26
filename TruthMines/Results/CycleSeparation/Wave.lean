module

public import TruthMines.Results.CycleSeparation.Orthogonal
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TruthMines.Results.CircularTheta.Angles
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The trigonometric kernel for a cycle

Weights c + cos(2πj/n) give a kernel supported at displacements
0 and ±1. The computation uses finite cosine orthogonality.
-/

@[expose] public noncomputable section

open Finset SimpleGraph Real
open scoped Classical
open TruthMines.Core.Combinatorics
namespace TruthMines.Results.CycleSeparation

open TruthMines.Results.CircularTheta

namespace Wave

variable {n : ℕ}

def weight (n : ℕ) (c : ℝ) (j : Fin n × Bool) : ℝ := c + W n j.1.val

def feature (j : Fin n × Bool) (x : Fin n) : ℝ :=
  let t := (2 * π * x.val / n) * j.1.val
  if j.2 then sin t else cos t

def diff (x y : Fin n) : ℤ := x.val - (y.val : ℤ)

private theorem pair (c : ℝ) (j : Fin n) (x y : Fin n) :
    (∑ b, weight n c (j,b) * feature (j,b) x * feature (j,b) y) =
      (c + W n j.val) * W n (diff x y * j.val) := by
  rw [Fintype.sum_bool, W_alt n (diff x y * j.val)]
  have he : 2 * π * ((↑(diff x y * j.val)) : ℝ) / n =
      2 * π * x.val / n * j.val - 2 * π * y.val / n * j.val := by
    unfold diff
    push_cast
    ring
  rw [he, Real.cos_sub]
  simp only [feature,weight,ite_true,Bool.false_eq_true,ite_false]
  ring

private theorem product (c : ℝ) (d : ℤ) (j : ℕ) :
    (c + W n j) * W n (d*j) =
      c * W n (d*j) + W n ((d+1)*j)/2 + W n ((d-1)*j)/2 := by
  have h := W_W n (d*j) j
  rw [add_mul (a := d),sub_mul (a := d),one_mul]
  linarith

theorem formula (hn : 1 < n) (c : ℝ) (x y : Fin n)
    (lo : (diff x y - 1) % n ≠ 0) (hi : (diff x y + 1) % n ≠ 0) :
    kernel (weight n c) feature x y =
      if diff x y % n = 0 then n*c else 0 := by
  rw [kernel, Fintype.sum_prod_type]
  simp_rw [pair]
  rw [Fin.sum_univ_eq_sum_range
    (fun j => (c + W n j) * W n (diff x y * j)) n]
  simp_rw [product,div_eq_mul_inv]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, ← sum_mul,
    sum_W (by omega : 0 < n), sum_W (by omega : 0 < n),
    sum_W (by omega : 0 < n)]
  simp only [hi,lo,↓reduceIte]
  split <;> ring

private theorem delta (x y : Fin n) :
    ((x-y).val : ℤ) ≡ diff x y [ZMOD n] := by
  rw [Fin.val_sub,Int.natCast_emod]
  refine (Int.mod_modEq _ _).trans ?_
  rw [Int.natCast_add, Int.natCast_sub y.isLt.le]
  have h := (Int.modulus_modEq_zero (n := (n : ℤ))).add_right (diff x y)
  rw [zero_add] at h
  convert h using 1
  unfold diff
  ring

private theorem off (hn : 1 < n) (x y : Fin n) (h : (diff x y-1)%n = 0) :
    (x-y).val = 1 := by
  have eq : diff x y - 1 ≡ 0 [ZMOD n] := by simp [Int.ModEq,h]
  have h1 := eq.add_right 1
  rw [sub_add_cancel,zero_add] at h1
  have ht := (x-y).isLt
  have z := modEq_small ((delta x y).trans h1) (by omega) (by omega) (by omega) (by omega)
  omega

theorem away (hn : 1 < n) (c : ℝ) (x y : Fin n)
    (ne : x ≠ y) (na : ¬(cycleGraph n).Adj x y) :
    kernel (weight n c) feature x y = 0 := by
  have nz : diff x y % n ≠ 0 := by
    intro eq
    have h : diff x y ≡ 0 [ZMOD n] := by simp [Int.ModEq,eq]
    have h1 := h.add_right (y.val : ℤ)
    rw [diff,sub_add_cancel,zero_add] at h1
    have z := modEq_small h1 (by omega) (by omega) (by omega) (by omega)
    exact ne (Fin.ext (by omega))
  rw [cycleGraph_adj'] at na
  rw [formula hn c x y (fun h => na (.inl (off hn x y h))) ?_]
  · simp [nz]
  intro eq
  apply na
  apply Or.inr
  apply off hn
  rw [show diff y x-1 = -(diff x y+1) by unfold diff; ring]
  have z : diff x y+1 ≡ 0 [ZMOD n] := by simp [Int.ModEq,eq]
  simpa [Int.ModEq] using z.neg

theorem diagonal (hn : 1 < n) (c : ℝ) (x : Fin n) :
    kernel (weight n c) feature x x = n*c := by
  have h : (1 : ℤ) % n ≠ 0 := by
    rw [Int.emod_eq_of_lt (by decide : (0 : ℤ) ≤ 1) (by omega : (1:ℤ) < n)]
    decide
  have h' : (-1 : ℤ) % n ≠ 0 := by
    intro eq
    have z : (-1 : ℤ) ≡ 0 [ZMOD n] := by simp [Int.ModEq,eq]
    exact h (by simpa [Int.ModEq] using z.neg)
  rw [formula hn]
  all_goals simp [diff,h,h']

end Wave

end TruthMines.Results.CycleSeparation
