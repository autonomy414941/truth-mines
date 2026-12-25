module

public import TruthMines.Results.GraphReconstruction.Deck
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Recovering the last product from the proper products

Suppose each placement of a partial pattern leaves disjoint sets of possible
images for the missing positions. Deletion counts will give the sums of
products of the sizes of these sets for every proper subset of the positions.
Replacing each size q by 2q − 1 multiplies the unknown difference by 2
per position, while absolute values grow by at most 7/4 per unused vertex.
-/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.GraphReconstruction

variable {ι V : Type*}

/-- Sum over placements of the numbers of simultaneous choices at positions in S. -/
def moment (P : Finset ι) (q : ι → V → ℕ) (S : Finset V) : ℤ :=
  ∑ p ∈ P, ∏ i ∈ S, (q p i : ℤ)

private def centered (P : Finset ι) (q : ι → V → ℕ) (C : Finset V) : ℤ :=
  ∑ p ∈ P, ∏ i ∈ C, (2 * (q p i : ℤ) - 1)

private theorem centered_eq (P : Finset ι) (q : ι → V → ℕ) (C : Finset V) :
    centered P q C =
      ∑ S ∈ C.powerset, (2 : ℤ) ^ S.card * moment P q S * (-1) ^ (C \ S).card := by
  unfold centered moment
  simp only [sub_eq_add_neg, prod_add, prod_mul_distrib, prod_const]
  rw [sum_comm]
  exact sum_congr rfl fun S _ => by rw [mul_sum, sum_mul]

private theorem centered_sub {P Q : Finset ι} {q r : ι → V → ℕ} {C : Finset V}
    (h : ∀ S, S ⊂ C → moment P q S = moment Q r S) :
    centered P q C - centered Q r C = 2 ^ C.card * (moment P q C - moment Q r C) := by
  rw [centered_eq, centered_eq, ← sum_sub_distrib, sum_eq_single C]
  · simp [mul_sub]
  · intro S hS hne
    rw [h S (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hS, hne⟩), sub_self]
  · simp

private theorem factor_sq (r : ℕ) : (2 * (r : ℤ) - 1) ^ 2 ≤ 3 ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rcases r with _ | _ | r
    · norm_num
    · norm_num
    rw [pow_succ (3 : ℤ)]
    push_cast at *
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by decide : (0 : ℤ) ≤ 3))
    nlinarith [sq_nonneg (r : ℤ), Nat.cast_nonneg (α := ℤ) r]

private theorem centered_bound {P : Finset ι} {q : ι → V → ℕ} {C : Finset V}
    (h : ∀ p ∈ P, ∑ i ∈ C, q p i ≤ C.card) :
    4 ^ C.card * |centered P q C| ≤ P.card * (7 : ℤ) ^ C.card := by
  unfold centered
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)) ?_
  rw [mul_sum, ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro p hp
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0 : ℕ)) (by positivity)
  rw [mul_pow, sq_abs, ← prod_pow, ← pow_mul, ← pow_mul (7 : ℤ), Nat.mul_comm C.card, pow_mul, pow_mul (7 : ℤ)]
  have hq : (∏ i ∈ C, (2 * (q p i : ℤ) - 1) ^ 2) ≤ (3 : ℤ) ^ C.card := by
    refine le_trans ?_ (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 3) (h p hp))
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun _ _ => factor_sq _)
  refine le_trans (mul_le_mul_of_nonneg_left hq (by positivity)) ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by decide) (by decide) _

/-- Under the placement bound, all proper moments determine the full one. -/
theorem moment_eq {P Q : Finset ι} {q r : ι → V → ℕ} {C : Finset V}
    (hp : ∀ p ∈ P, ∑ i ∈ C, q p i ≤ C.card)
    (hq : ∀ p ∈ Q, ∑ i ∈ C, r p i ≤ C.card)
    (hsmall : (P.card + Q.card) * 7 ^ C.card < 8 ^ C.card)
    (h : ∀ S, S ⊂ C → moment P q S = moment Q r S) :
    moment P q C = moment Q r C := by
  by_contra hne
  have hge := Int.one_le_abs (sub_ne_zero.mpr hne)
  have hlt : ((P.card : ℤ) + Q.card) * 7 ^ C.card < 8 ^ C.card := by exact_mod_cast hsmall
  apply (not_le_of_gt hlt)
  calc
    (8 : ℤ) ^ C.card ≤ 4 ^ C.card * |2 ^ C.card * (moment P q C - moment Q r C)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℤ) ^ C.card), ← mul_assoc, ← mul_pow]
      simpa using mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ (8 : ℤ) ^ C.card)
    _ ≤ _ := by
      rw [← centered_sub h, add_mul]
      refine le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)) ?_
      rw [mul_add]
      exact add_le_add (centered_bound hp) (centered_bound hq)

private theorem choose_bound {d n : ℕ} (h : d ≤ n) : n.choose d * 16 ^ (n - d) ≤ 17 ^ n := by
  have e := single_le_sum (f := fun m => 1 ^ m * 16 ^ (n - m) * n.choose m)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le h))
  rw [show (17 : ℕ) = 1 + 16 by decide, add_pow]
  simpa [mul_comm] using e

/-- Numerical form for a retained set of d vertices including k anchors. -/
theorem placement_bound {n k d : ℕ} (h : d ≤ n)
    (hsmall : 12 * (1 + k * bits n + 5 * d) ≤ n - d) :
    2 * (n.choose d * n ^ k) * 7 ^ (n - d) < 8 ^ (n - d) := by
  let m := n - d
  let t := 1 + k * bits n + 5 * d
  have hpow : 2 ^ t * 119 ^ m < (128 : ℕ) ^ m := by
    have ht : 0 < t := by unfold t; omega
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show 12 * t ≤ m from hsmall)
    rw [hj, pow_add 119, pow_add 128, ← mul_assoc, pow_mul 119, pow_mul 128, ← mul_pow]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left (by decide) ht.ne')
      (Nat.pow_le_pow_left (by decide) j) (by positivity)
  have ht : 2 * n ^ k * 17 ^ d ≤ 2 ^ t := by
    unfold t
    rw [pow_add, pow_add, pow_one, Nat.mul_comm k, pow_mul, pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_two_pow_bits n) k))
      (Nat.pow_le_pow_left (by decide) d)
  apply lt_of_mul_lt_mul_right _ (show (0 : ℕ) ≤ 16 ^ m from Nat.zero_le _)
  change 2 * (n.choose d * n ^ k) * 7 ^ m * 16 ^ m < 8 ^ m * 16 ^ m
  calc
    _ = 2 * n ^ k * (n.choose d * 16 ^ m) * 7 ^ m := by ring
    _ ≤ 2 * n ^ k * 17 ^ n * 7 ^ m :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (choose_bound h))
    _ = 2 * n ^ k * 17 ^ d * 119 ^ m := by
      rw [show (17 : ℕ) ^ n = 17 ^ d * 17 ^ m by rw [← pow_add, Nat.add_sub_of_le h],
        show (119 : ℕ) = 17 * 7 by decide, mul_pow]
      ring
    _ ≤ 2 ^ t * 119 ^ m := Nat.mul_le_mul_right _ ht
    _ < 128 ^ m := hpow
    _ = _ := by rw [← mul_pow]; rfl

end TruthMines.Results.GraphReconstruction
