module

public import TruthMines.Results.MetricVoting.ThreeTypes.Checks
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! # Sums and indicators on the three rankings -/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

open Finset

theorem mark_nonneg (p : Prop) : 0 ≤ mark p := by
  unfold mark
  split <;> simp

theorem mark_one (p : Prop) : mark p ≤ 1 := by
  unfold mark
  split <;> simp

theorem mark_mono {p q : Prop} (h : p → q) : mark p ≤ mark q := by
  by_cases hp : p
  · simp [mark,hp,h hp]
  · simpa [mark,hp] using mark_nonneg q

structure Three (i j k : I) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

namespace Three

variable {i j k : I}

theorem rot (h : Three i j k) : Three j k i := ⟨h.jk,h.ij.symm,h.ik.symm⟩
theorem swap (h : Three i j k) : Three j i k := ⟨h.ij.symm,h.jk,h.ik⟩

theorem full (h : Three i j k) : (univ : Finset I) = {i,j,k} := by
  apply (eq_of_subset_of_card_le (subset_univ _ ) _).symm
  simp [I,h.ij,h.ik,h.jk]

theorem cases (h : Three i j k) (v : I) : v = i ∨ v = j ∨ v = k := by
  simpa [h.full] using (mem_univ v : v ∈ (univ : Finset I))

theorem sum (h : Three i j k) (f : I → ℝ) : ∑ v, f v = f i+f j+f k := by
  simp [h.full,h.ij,h.ik,h.jk,add_assoc]

theorem third {i j : I} (h : i ≠ j) : ∃ k, Three i j k := by
  have hc : ({i,j} : Finset I).card < (univ : Finset I).card := by simp [I,h]
  obtain ⟨k,_,hn⟩ := exists_mem_notMem_of_card_lt_card hc
  simp at hn
  exact ⟨k,h,Ne.symm hn.1,Ne.symm hn.2⟩

end Three

end TruthMines.MetricVoting.ThreeTypes
