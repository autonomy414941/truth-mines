module

public import TruthMines.Results.SpinTransport.Blocks

/-!
# Discrete gradient cost of a box profile

Its autocorrelation `weight k l d` is the inner product of two copies
shifted by `d`. A one-site shift changes only two length-`l` blocks.
The triangle inequality then bounds the deficit by `2 l d²`.
-/

open Matrix Finset
@[expose] public noncomputable section
namespace TruthMines.Results.SpinTransport
open Axis

def evaluate (k l : ℕ) (C : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range k, ∑ u ∈ range l, ∑ j ∈ range k, ∑ v ∈ range l, C (i+u+1) (j+v+1)

def weight (k l d : ℕ) :=
  evaluate k l (fun i j => if i = d+j then 1 else 0)

variable {n p k l d : ℕ}

private lemma spin_delta (a : Axis) {i j : ℕ} (h : i < n) :
    pair (spin n a i) (spin n a j) = if i = j then 1 else 0 := by
  by_cases he : i = j
  · subst j
    rw [← size_sq, spin_size, ite_eq_left rfl, one_pow]
  · rw [spin_orth a h he, ite_eq_right he]

theorem static_pair (a : Axis) (h : p+k+l < n) (d : ℕ) :
    pair (box n a p k l) (box n a (p+d) k l) = weight k l d := by
  simp only [box, block, pair_sum_l]
  simp only [pair_sum_r, weight, evaluate]
  refine sum_congr rfl fun i hi => sum_congr rfl fun u hu =>
    sum_congr rfl fun j _ => sum_congr rfl fun v _ => ?_
  have := mem_range.mp hi
  have := mem_range.mp hu
  rw [spin_delta a (by omega)]
  split_ifs <;> first | rfl | omega

private lemma block_size (a : Axis) (h : p+l < n) :
    size (block n a p l) = Real.sqrt l := by
  have he := size_orth_unit (range l) (fun i => spin n a (p+i+1))
    (fun _ _ => spin_size ..) (by
      intro i hi j _ hij
      have := mem_range.mp hi
      apply spin_orth <;> omega)
  rw [card_range] at he
  rw [← he, Real.sqrt_sq (size_nn _)]
  rfl

private lemma one_shift (h : p+k+l < n) :
    size (box n z p k l - box n z (p+1) k l) ≤ 2 * Real.sqrt l := by
  have he : box n z p k l - box n z (p+1) k l =
      block n z p l - block n z (p+k) l := by
    rw [box, box, ← sum_sub_distrib]
    convert sum_range_sub' (fun i => block n z (p+i) l) k using 1
    refine sum_congr rfl fun i _ => ?_
    rw [show p+1+i = p+(i+1) by omega]
  rw [he, two_mul]
  exact (size_sub _ _).trans_eq (congrArg₂ (· + ·)
    (block_size z (by omega)) (block_size z h))

private lemma shift_bound (h : p+d+k+l < n) :
    size (box n z p k l - box n z (p+d) k l) ≤ d * (2 * Real.sqrt l) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← sub_add_sub_cancel _ (box n z (p+d) k l), ← Nat.add_assoc, Nat.cast_succ,
      add_mul, one_mul]
    exact (size_add _ _).trans (add_le_add (ih (by omega)) (one_shift (by omega)))

theorem weight_cost (k l d : ℕ) :
    0 ≤ weight k l 0 - weight k l d ∧
    weight k l 0 - weight k l d ≤ 2*l*(d:ℝ)^2 := by
  let n := d+k+l+1
  have he : size (box n z 0 k l - box n z (0+d) k l)^2 =
      2 * (weight k l 0 - weight k l d) := by
    have hh (p : ℕ) (hp : p ≤ d) : pair (box n z p k l) (box n z p k l) = weight k l 0 :=
      static_pair z (by unfold n; omega) 0
    rw [size_sq, pair_sub_l, pair_sub_r, pair_sub_r, pair_swap (box n z (0+d) k l),
      hh 0 (by omega), hh (0+d) (by omega), static_pair z (by unfold n; omega) d]
    ring
  have hu := pow_le_pow_left₀ (size_nn _) (shift_bound (by unfold n; omega :
    0+d+k+l < n)) 2
  rw [he, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hu
  constructor
  · linarith only [he, sq_nonneg (size (box n z 0 k l - box n z (0+d) k l))]
  · linarith only [hu]

theorem weight_block (k : ℕ) : weight k 1 0 = k := by
  let n := k+2
  have hh := static_pair z (show 0+k+1 < n by unfold n; omega) 0
  rw [Nat.add_zero, ← size_sq, box_swap, box, sum_range_one, block_size z (by unfold n; omega),
    Real.sq_sqrt (by positivity)] at hh
  exact hh.symm

end TruthMines.Results.SpinTransport
