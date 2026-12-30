module

public import TruthMines.Results.RepeatedSites.Statement
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

noncomputable section

namespace TruthMines.Results.RepeatedSites

open Finset
open scoped BigOperators Classical

/- The swap proof of prefix concavity is shared with the RobustCarving argument. -/
section Order

variable {n : ℕ}

private def start (π : Equiv.Perm (Fin n)) (k : ℕ) :=
  ((univ.filter fun i : Fin n => i.val < k).image π)

private theorem nextStart (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    start π (k+1) = insert (π ⟨k, hk⟩) (start π k) := by
  have h : (univ.filter fun i : Fin n => i.val < k+1) =
      insert (⟨k,hk⟩ : Fin n) (univ.filter fun i : Fin n => i.val < k) := by
    ext j
    simp only [mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff]
    omega
  rw [start, h, image_insert]
  rfl

private theorem concave (f : Finset (Fin n) → ℝ)
    (hf : ∀ (S : Finset (Fin n)) (i j : Fin n), i ≠ j →
        f S + f (insert i (insert j S)) ≤ f (insert i S) + f (insert j S))
    (k : ℕ) (hk : k+1 < n) :
    firstSum f (k+2) - firstSum f (k+1) ≤ firstSum f (k+1) - firstSum f k := by
  let i : Fin n := ⟨k, by omega⟩
  let j : Fin n := ⟨k+1, hk⟩
  let τ := Equiv.swap i j
  have hs (π : Equiv.Perm (Fin n)) : start (π * τ) k = start π k := by
    apply image_congr
    intro x hx
    have h := (mem_filter.mp hx).2
    have hi : x ≠ i := by simp only [i, Ne, Fin.ext_iff]; omega
    have hj : x ≠ j := by simp only [j, Ne, Fin.ext_iff]; omega
    simp [τ, Equiv.swap_apply_of_ne_of_ne hi hj]
  have hm (π : Equiv.Perm (Fin n)) :
      f (start π k) + f (start π (k+2)) ≤
      f (start (π * τ) (k+1)) + f (start π (k+1)) := by
    rw [nextStart π hk, nextStart π (show k < n by omega),
      nextStart (π * τ) (show k < n by omega), hs]
    have hτ : (π * τ) i = π j := by simp [τ]
    change f (start π k) + f (insert (π j) (insert (π i) (start π k))) ≤
      f (insert ((π * τ) i) (start π k)) + f (insert (π i) (start π k))
    rw [hτ]
    exact hf _ _ _ (π.injective.ne (by simp [i, j]))
  have h := sum_le_sum (s := univ) fun π _ => hm π
  have he : (∑ π, f (start (π * τ) (k+1))) = ∑ π, f (start π (k+1)) :=
    Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)
  rw [sum_add_distrib, sum_add_distrib, he] at h
  change firstSum f k + firstSum f (k+2) ≤
    firstSum f (k+1) + firstSum f (k+1) at h
  linarith

theorem halves_bound : Claim.halves := by
  intro r f g hf hg hg0
  let a (i : ℕ) := firstSum f (i+1) - firstSum f i
  have ha (i j : ℕ) (hj : j < r+r) (h : i ≤ j) : a j ≤ a i := by
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (concave f hf j hj).trans (ih (by omega))
  have one (k : ℕ) (hk : k ≤ r) :
      (∑ i ∈ range r, g (k+i)) * (firstSum f (k+r) - firstSum f k) ≤
        r * ∑ i ∈ range r, g (k+i) * a (k+i) := by
    have hh : MonovaryOn (fun i => g (k+i)) (fun i => a (k+i)) (↑(range r) : Set ℕ) := by
      intro i hi j hj h
      have h1 : i < r := mem_range.mp hi
      have h2 : j < r := mem_range.mp hj
      have h3 : k+j ≤ k+i := by
        by_contra! hne
        exact h.not_ge (ha (k+i) (k+j) (by omega) hne.le)
      exact hg (by omega) h3
    have hv := hh.sum_mul_sum_le_card_mul_sum
    have hs : (∑ i ∈ range r, a (k+i)) = firstSum f (k+r) - firstSum f k := by
      have h0 := sum_range_sub (fun i => firstSum f (k+i)) r
      simpa only [a, add_assoc, add_zero] using h0
    rw [hs, card_range] at hv
    exact hv
  have h₁ := one 0 (Nat.zero_le _)
  simp only [zero_add] at h₁
  have h₂ := one r le_rfl
  rw [sum_range_add] at hg0
  have hd := eq_neg_of_add_eq_zero_right hg0
  rw [hd] at h₂
  rw [sum_range_add]
  dsimp only [a] at h₁ h₂
  linarith

end Order

end TruthMines.Results.RepeatedSites
