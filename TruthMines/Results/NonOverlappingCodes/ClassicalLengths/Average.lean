/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Localization

/-!
# Weight bounds for odd lengths

At odd length there is no product layer at distance zero.
Hence a uniform upper bound for all positive distances gives
a direct bound for the average over the product layers.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}
variable {A B W : ℕ → ℝ} {M : ℝ} {h : ℕ}

/-- Scaled upper bound from the convolution across the cutoff. -/
def total (n : ℕ) (A B W : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Icc (n/2+1) n, W (n-m) * layer n A B m

lemma Length.last_zero (l : Length k n) (A B : ℕ → ℝ) : layer n A B n = 0 := by
  have := l.odd
  rw [layer,Icc_eq_empty_of_lt (by omega),sum_empty]

lemma Length.uniform (l : Length k n) (f : Capped (n/2) A B (1/2) d)
    (he : rest A (n/2) * rest B (n/2) = 0)
    (hw : ∀ i, 1 ≤ i → i ≤ n/2 → W i ≤ M) :
    total n A B W ≤ d*M := by
  have := l.room
  conv_rhs => rw [← layers (by omega) f.toSegment he, sum_mul]
  refine sum_le_sum fun m hm => ?_
  have := mem_Icc.mp hm
  by_cases hn : m = n
  · simp [hn,l.last_zero]
  rw [mul_comm (layer _ _ _ _)]
  exact mul_le_mul_of_nonneg_right (hw _ (by omega) (by omega)) (layer_nonneg f.toSegment _)

lemma crude (f : Capped h A B (1/2) d) (w : Weights h A B W)
    (hb : ∑ i ∈ Icc 1 h, cost A B (1/2) i ≤ M)
    (hi : 1 ≤ i) (hih : i ≤ h) :
    W i ≤ 1/2 + M := by
  have he (j : ℕ) : 0 ≤ cost A B (1/2) j := (le_max_left _ _).trans (le_max_left _ _)
  have hs : ∑ j ∈ Icc 1 i, cost A B (1/2) j ≤ M :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hih) (fun j _ _ => he j)).trans hb
  refine (w.expansion f hi hih).trans (add_le_add (by norm_num) ((sum_le_sum ?_).trans hs))
  exact fun j _ => mul_le_of_le_one_right (he j) (w.unit f (by omega))

lemma Length.coarse (l : Length k n) (f : Capped (n/2) A B (1/2) d)
    (he : rest A (n/2) * rest B (n/2) = 0) (w : Weights (n/2) A B W) :
    total n A B W ≤ d*(1/2+(k+10:ℝ)*d+(1/2)^k) := by
  have := l.room
  rw [add_assoc]
  exact l.uniform f he (fun _ => crude f w (f.cost_total (by omega) k))

/-- Initial run ending at the first deviation from the classical
partition. The parameters have already been localized. -/
structure Departure (k n r : ℕ) (A B W : ℕ → ℝ) (d t : ℝ) : Prop
    extends Scale k d t where
  len : Length k n
  lo : 9/10 ≤ n*d
  hi : n*d ≤ 11/10
  f : Capped (n/2) A B (1/2) d
  he : rest A (n/2) * rest B (n/2) = 0
  w : Weights (n/2) A B W
  rmin : 3 ≤ r
  rmax : r ≤ k
  a : ∀ i, 1 ≤ i → i < r → A i = t^i
  b : B 1 = t
  zero : ∀ i, 2 ≤ i → i < r → B i = 0
  ax : A r = 0
  bx : B r = t^r

namespace Departure

variable (p : Departure k n r A B W d t)
include p

lemma room : 10^135*(k+1) ≤ n/2 := by have := p.len.room; omega

lemma a1 : A 1 = t := by rw [p.a _ le_rfl (by have := p.rmin; omega),pow_one]

lemma a2 : A 2 = t^2 := p.a _ (by decide) (by have := p.rmin; omega)

lemma uniform (hw : ∀ i, 1 ≤ i → i ≤ n/2 → W i ≤ goal k d) :
    total n A B W ≤ d*goal k d := p.len.uniform p.f p.he hw

end Departure

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
