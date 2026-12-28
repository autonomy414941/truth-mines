module

public import TruthMines.Results.ZetaMultiplicity.LocalMass
import Mathlib.Tactic.Linarith

/-!
# Bounding the contribution from outside a window

A long Fejér test is controlled away from its center by an average
of shorter tests. This bounds the tails even at heights where the
test with a single shorter length would nearly vanish.
-/

@[expose] public noncomputable section

open Finset Filter Real
open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K] {n l M : ℕ} {m : ℂ → ℤ} {w t R : ℝ}

theorem tested_minorant (hm : HasMass m w)
    (hle : ∀ z, m z ≤ (l : ℤ) * large n (multiplicity K) z) {u : ℂ → ℝ} (hu : ∀ z, 0 ≤ u z) :
    tested m R u ≤ l * ∑ z ∈ diskZeros K R, (large n (multiplicity K) z : ℝ) * u z := by
  obtain ⟨S,hS⟩ := hm.disk_support R
  let T := S ∪ diskZeros K R
  have hs : ∀ z, ‖-1-z‖ ≤ 2*R → m z ≠ 0 → z ∈ T := fun z hz hn =>
    mem_union_left _ (hS z hz hn)
  have he : ∑ z ∈ diskZeros K R, (large n (multiplicity K) z : ℝ) * u z =
      ∑ z ∈ T, if ‖-1-z‖ ≤ 2*R then (large n (multiplicity K) z : ℝ) * u z else 0 := by
    trans ∑ z ∈ diskZeros K R, if ‖-1-z‖ ≤ 2*R then (large n (multiplicity K) z : ℝ) * u z else 0
    · exact sum_congr rfl fun z hz => (ite_eq_left ((mem_diskZeros K R z).mp hz).1).symm
    apply sum_subset (show diskZeros K R ⊆ T from fun _ hz => mem_union_right _ hz)
    intro z _ hz
    rw [mem_diskZeros] at hz
    split
    · next h => simp [large,show multiplicity K z = 0 by by_contra hn; exact hz ⟨h,hn⟩]
    · rfl
  rw [tested_sum _ _ _ hs,he,mul_sum]
  refine sum_le_sum fun z _ => ?_
  split
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle z) (hu z)
  · simp

def focusedZeros (R t : ℝ) (M n : ℕ) : Finset ℂ :=
  (diskZeros K R).filter fun z => (n : ℤ) ≤ multiplicity K z ∧ M * |t-z.im| ≤ 4

private theorem pointwise (N : ℕ) (z : ℂ) :
    M * ((large n (multiplicity K) z : ℝ) * focus N t z) ≤
      M * (N:ℝ)^2 * (if (n:ℤ) ≤ multiplicity K z ∧ M * |t-z.im| ≤ 4
        then (multiplicity K z : ℝ) else 0) +
      4 * ∑ j ∈ range M, (multiplicity K z : ℝ) * focus (j+1) t z := by
  have hp : (0:ℝ) ≤ multiplicity K z := by exact_mod_cast multiplicity_nonneg K z
  have he : 0 ≤ ∑ j ∈ range M, (multiplicity K z : ℝ) * focus (j+1) t z :=
    sum_nonneg fun j _ => mul_nonneg hp (focus_nonneg _ _ _)
  by_cases hn : (n : ℤ) ≤ multiplicity K z
  · simp only [large,hn,ite_true,true_and]
    by_cases h : M * |t-z.im| ≤ 4
    · rw [ite_eq_left h]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [mul_comm (multiplicity K z : ℝ), ← mul_assoc]
      gcongr
      exact focus_le N t z
    rw [ite_eq_right h, mul_zero, zero_add, ← mul_sum, mul_left_comm, mul_left_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (focus_tail (not_le.mp h).le N) hp
  · simp [large,hn,he]

theorem outside_bound (hM : 0 < M) (N : ℕ) {B : ℝ}
    (h : ∀ j ∈ range M, tested (multiplicity K) R (focus (j+1) t) ≤ B * M * log t) :
    ∑ z ∈ diskZeros K R, (large n (multiplicity K) z : ℝ) * focus N t z ≤
      (N : ℝ)^2 * (∑ z ∈ focusedZeros K R t M n, (multiplicity K z : ℝ)) +
        4 * B * M * log t := by
  have hu := sum_le_sum (s := diskZeros K R) fun z _ => pointwise K (M := M) (n := n) (t := t) N z
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← sum_filter, sum_comm] at hu
  have hv := sum_le_sum h
  simp only [zeta_tested, sum_const, card_range, nsmul_eq_mul] at hv
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (M:ℝ))
  rw [mul_add, ← mul_assoc]
  refine hu.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

end TruthMines.ZetaMultiplicity
