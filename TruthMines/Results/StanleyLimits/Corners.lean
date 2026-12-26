module

public import TruthMines.Core.Combinatorics.StanleyDecomposition
import Mathlib.Data.ZMod.Basic

/-!
# An odd box below a minimal monomial

All corners of the unit box below a minimal generator except that
generator itself belong to the quotient. A Stanley space containing an
odd number of corners must start at the top exponent on every free
coordinate, since otherwise flipping one bit pairs up its corners.
-/

@[expose] public section

namespace TruthMines.Results.StanleyLimits

open Finset Core.Combinatorics

variable {W : Type}

structure Generator (D : Set (W → ℕ)) (x : W → ℕ) : Prop where
  mem : x ∈ D
  minimal : ∀ y ∈ D, y ≤ x → y = x

/-- A space that can contribute to the corner count at x. -/
structure Near (x : W → ℕ) (p : Space W) : Prop where
  lower : p.base ≤ x
  close : ∀ i, x i ≤ p.base i + 1
  free_eq : ∀ i ∈ p.free, p.base i = x i

variable [DecidableEq W]

private def flip (i : W) (s : Finset W) := if i ∈ s then s.erase i else insert i s

private theorem flip_twice (i : W) (s : Finset W) : flip i (flip i s) = s := by
  by_cases h : i ∈ s <;> simp [flip, h]

private theorem paired {f : Finset W → ZMod 2} {T : Finset W} {i : W} (hi : i ∈ T)
    (h : ∀ s, f (flip i s) = f s) : ∑ s ∈ T.powerset, f s = 0 := by
  refine sum_involution (fun s _ => flip i s) ?_ ?_ ?_ (fun _ _ => flip_twice _ _)
  · intro s _
    rw [h, ← two_mul]
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  · intro s _ _ he
    have := (show i ∈ flip i s ↔ i ∉ s by by_cases hs : i ∈ s <;> simp [flip, hs])
    rw [he] at this
    exact iff_not_self this
  intro s hs
  rw [mem_powerset] at hs ⊢
  unfold flip
  split
  · exact (erase_subset _ _).trans hs
  exact insert_subset_iff.mpr ⟨hi,hs⟩

private def corner (x : W → ℕ) (s : Finset W) : W → ℕ :=
  fun i => x i - if i ∈ s then 1 else 0

private theorem flip_hit {x : W → ℕ} {p : Space W} {i : W} (hi : i ∈ p.free)
    (hl : p.base i < x i) {s : Finset W} (h : p.contains (corner x s)) :
    p.contains (corner x (flip i s)) := by
  intro j
  by_cases hj : j = i
  · subst j
    refine ⟨?_, fun he => (he hi).elim⟩
    unfold corner
    split <;> omega
  have he : j ∈ flip i s ↔ j ∈ s := by
    by_cases h' : i ∈ s <;> simp [flip, h', hj]
  simpa only [corner, he] using h j

private noncomputable def hit (x : W → ℕ) (p : Space W) (s : Finset W) : ZMod 2 := by
  classical
  exact if p.contains (corner x s) then 1 else 0

private theorem near_of_odd {x : W → ℕ} {p : Space W} {T : Finset W}
    (ht : ∀ i, 0 < x i → i ∈ T) (h : ∑ s ∈ T.powerset, hit x p s ≠ 0) : Near x p := by
  classical
  obtain ⟨s, _, hs⟩ := exists_ne_zero_of_sum_ne_zero h
  have hh : p.contains (corner x s) := by
    by_contra hn
    simp [hit, hn] at hs
  have hl (i) : p.base i ≤ x i := (hh i).1.trans (Nat.sub_le _ _)
  have he (i) (hi : i ∈ p.free) : p.base i = x i := by
    by_contra hn
    have hp := (hl i).lt_of_ne hn
    apply h
    apply paired (ht i (Nat.zero_lt_of_lt hp))
    intro t
    have iff : p.contains (corner x (flip i t)) ↔ p.contains (corner x t) :=
      ⟨fun h₀ => by simpa only [flip_twice] using flip_hit hi hp h₀, flip_hit hi hp⟩
    simp only [hit, iff]
  refine ⟨hl, fun i => ?_, he⟩
  by_cases hi : i ∈ p.free
  · rw [he i hi]; omega
  have hi' := (hh i).2 hi
  unfold corner at hi'
  split at hi' <;> omega

variable [Fintype W]

theorem near_quotient {D : Set (W → ℕ)} {P} (hp : Decomposes Dᶜ P)
    {x : W → ℕ} (hx : Generator D x) (h₀ : x ≠ 0) : ∃ p ∈ P, Near x p := by
  classical
  let T := univ.filter (fun i => 0 < x i)
  have ht (i) : 0 < x i ↔ i ∈ T := by simp [T]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h₀
  have hi' := (ht i).mp (Nat.pos_of_ne_zero hi)
  have hsum (s) (hs : s ∈ T.powerset) :
      (if s = ∅ then (1 : ZMod 2) else 0) + ∑ p ∈ P, hit x p s = 1 := by
    by_cases h : s = ∅
    · subst s
      have hno (p) (hm : p ∈ P) : ¬p.contains (corner x ∅) := by
        intro he
        rw [show corner x ∅ = x by funext j; simp [corner]] at he
        exact hp.1 p hm x he hx.mem
      rw [sum_eq_zero (fun p h => by simp [hit, hno _ h])]
      simp
    have hc : corner x s ∈ Dᶜ := by
      intro hd
      have he := hx.minimal _ hd (fun _ => Nat.sub_le _ _)
      obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr h
      have hj' := (ht j).mpr (mem_powerset.mp hs hj)
      have := congrFun he j
      simp [corner, hj] at this
      omega
    obtain ⟨p, ⟨hm, he⟩, hu⟩ := hp.2 _ hc
    rw [sum_eq_single_of_mem p hm]
    · simp [hit, he, h]
    intro q hq hn
    have hh : ¬q.contains (corner x s) := fun h => hn (hu q ⟨hq,h⟩)
    simp [hit, hh]
  have hs := sum_congr rfl hsum
  rw [sum_add_distrib, sum_ite_eq', sum_comm (s := T.powerset) (t := P),
    paired hi' (fun _ => rfl : ∀ s, (1 : ZMod 2) = 1)] at hs
  by_contra! hn
  have hz (p) (hm : p ∈ P) : ∑ s ∈ T.powerset, hit x p s = 0 :=
    by_contra fun h => hn _ hm (near_of_odd (fun j => (ht j).mp) h)
  rw [sum_eq_zero hz, add_zero, ite_eq_left (mem_powerset.mpr (empty_subset _))] at hs
  exact one_ne_zero hs

end TruthMines.Results.StanleyLimits
