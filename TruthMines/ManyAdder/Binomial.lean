module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.LinearCombination

/-!
# Binomial laws and homogeneous polynomials
-/

@[expose] public section

noncomputable section

namespace TruthMines.ManyAdder

open Finset Function Real
open scoped Classical

abbrev Count (h : ℕ) := Fin (h + 1)

variable {h : ℕ}

/-- The powers in a homogeneous polynomial of degree h. -/
def term (k : Count h) (x y : ℝ) := x ^ k.val * y ^ (h - k.val)

def ways (k : Count h) : ℝ := h.choose k.val

def bin (p : ℝ) (k : Count h) : ℝ := ways k * term k p (1 - p)

theorem ways_pos (k : Count h) : 0 < ways k := by
  unfold ways
  exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)

theorem term_pos (k : Count h) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < term k x y :=
  mul_pos (pow_pos hx _) (pow_pos hy _)

theorem bin_pos (k : Count h) {p : ℝ} (hp : 0 < p) (hu : p < 1) : 0 < bin p k :=
  mul_pos (ways_pos k) (term_pos k hp (sub_pos.mpr hu))

theorem bin_nonneg (k : Count h) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) : 0 ≤ bin p k :=
  mul_nonneg (ways_pos k).le (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hu) _))

theorem term_mul (k : Count h) (u v x y : ℝ) :
    term k u v * term k x y = term k (u * x) (v * y) := by
  simp only [term, mul_pow]
  ring

theorem rev_val (k : Count h) : k.rev.val = h - k.val := by
  rw [Fin.val_rev]
  omega

theorem rev_ways (k : Count h) : ways k.rev = ways k := by
  rw [ways, rev_val, Nat.choose_symm (Nat.le_of_lt_succ k.isLt), ways]

theorem rev_bin (k : Count h) (p : ℝ) : bin p k.rev = bin (1 - p) k := by
  have he : h - (h - k.val) = k.val := by omega
  rw [bin, bin, rev_ways, term, term, rev_val, he, sub_sub_cancel, mul_comm (p ^ _)]

theorem eval_bin (h : ℕ) (p x y : ℝ) :
    ∑ k : Count h, bin p k * term k x y = (p * x + (1 - p) * y) ^ h := by
  simp only [bin, mul_assoc (ways _), term_mul]
  rw [add_pow, sum_range]
  apply sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem sum_bin (h : ℕ) (p : ℝ) : ∑ k : Count h, bin p k = 1 := by
  simpa [term] using eval_bin h p 1 1

/-- The order-a power sum of the binomial probabilities. -/
def binPowers (h : ℕ) (a p : ℝ) := ∑ k : Count h, bin p k ^ a

theorem binPowers_flip (h : ℕ) (a p : ℝ) : binPowers h a (1 - p) = binPowers h a p := by
  simp only [binPowers, ← rev_bin]
  exact Equiv.sum_comp (Fin.revPerm (n := h+1)) (fun k ↦ bin p k ^ a)

end TruthMines.ManyAdder
