/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Signed mixed-radix encoding into one cyclic group

The integer place weights are successive products of the preceding radices.
The additive encoding records arbitrary signed integer coordinates modulo
the product of the radices, without requiring coprimality or digit bounds.
For positive radices, if all earlier coordinates vanish and the encoding
is zero, the next coordinate is divisible by its radix. Fixed-base bounded
integer expansions into digits and a leading block are also provided. Extracted from the existing
cyclic-basis constructions.
-/

@[expose] public section

open Finset

namespace TruthMines.Core.NumberTheory.MixedRadix

variable {ι : Type} [Fintype ι] [LinearOrder ι] (r : ι → ℕ)

/-- Product of the radices strictly preceding the coordinate. -/
def place (j : ι) : ℤ := ∏ i ∈ univ.filter (· < j), (r i : ℤ)

/-- Additive encoding with these integer place weights, reduced modulo their radix product. -/
def pack : (ι → ℤ) →+ ZMod (∏ i, r i) where
  toFun x := ((∑ j, place r j * x j : ℤ) : ZMod (∏ i, r i))
  map_zero' := by simp
  map_add' x y := by simp [mul_add, sum_add_distrib]

private lemma place_dvd (j : ι) (s : Finset ι) (hs : ∀ i, i ≤ j → i ∈ s) :
    place r j * (r j : ℤ) ∣ ∏ i ∈ s, (r i : ℤ) := by
  let t := univ.filter (· < j)
  have ht : j ∉ t := by simp [t]
  have hsub : insert j t ⊆ s := by
    intro i hi
    rcases mem_insert.mp hi with rfl | he
    · exact hs _ le_rfl
    · exact hs _ (mem_filter.mp he).2.le
  have H := prod_dvd_prod_of_subset _ _ (fun i => (r i : ℤ)) hsub
  rw [prod_insert ht, mul_comm] at H
  exact H

/-- At positive radices, a zero encoding with vanishing preceding coordinates forces divisibility. -/
theorem read_pack (hr : ∀ i, 0 < r i) (x : ι → ℤ) (hx : pack r x = 0)
    (j : ι) (hl : ∀ i, i < j → x i = 0) : (r j : ℤ) ∣ x j := by
  let d := place r j * (r j : ℤ)
  let f (i : ι) := place r i * x i
  have hd : d ∣ ∑ i, f i := by
    have H := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ i, f i : ℤ) (∏ i, r i)).mp hx
    rw [Nat.cast_prod] at H
    exact dvd_trans (place_dvd r j univ (fun _ _ => mem_univ _)) H
  have he : d ∣ ∑ i ∈ univ.erase j, f i := by
    apply dvd_sum
    intro i hi
    rcases lt_or_gt_of_ne (mem_erase.mp hi).1 with h | h
    · simp [f, hl i h]
    · apply dvd_mul_of_dvd_left
      exact place_dvd r j _ (fun l hlj => mem_filter.mpr ⟨mem_univ _, hlj.trans_lt h⟩)
  have h := dvd_sub hd he
  rw [← sum_erase_add univ f (mem_univ j), add_sub_cancel_left] at h
  have hp : 0 < place r j := prod_pos fun i _ => by exact_mod_cast hr i
  exact (mul_dvd_mul_iff_left hp.ne').mp h

section FixedBase

variable {a k c y : ℕ}

private lemma radix_digits (ha : 0 < a) (hy : y < a ^ k) :
    ∃ x : Fin k → Fin a, ∑ i, a ^ i.val * (x i).val = y := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero] at hy
    exact ⟨Fin.elim0, by simp; omega⟩
  | succ k ih =>
    rw [pow_succ'] at hy
    obtain ⟨x, hx⟩ := ih (Nat.div_lt_of_lt_mul hy)
    refine ⟨Fin.cons (⟨y % a, Nat.mod_lt _ ha⟩ : Fin a) x, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.val_zero, pow_zero, one_mul, Fin.cons_succ, Fin.val_succ,
      pow_succ', mul_assoc, ← mul_sum, hx, Nat.mod_add_div]

lemma radix_block (ha : 0 < a) (hy : y < a ^ k * c) :
    ∃ (j : Fin c) (x : Fin k → Fin a), a ^ k * j.val + (∑ i, a ^ i.val * (x i).val) = y := by
  obtain ⟨x, hx⟩ := radix_digits (k := k) ha (Nat.mod_lt y (pow_pos ha _))
  exact ⟨⟨y / a ^ k, Nat.div_lt_of_lt_mul hy⟩, x, by
    rw [hx, add_comm]; exact Nat.mod_add_div ..⟩

end FixedBase

end TruthMines.Core.NumberTheory.MixedRadix
