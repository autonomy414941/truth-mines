module

public import TruthMines.Results.AgreementExtraction.Objects

/-!
# An orientation count with possible two-way edges
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AgreementExtraction

open scoped Classical
open Finset Function

variable {P : Type} {s : Finset P} {r : ℕ}

private def bit (R : P → P → Prop) (x y : P) : ℕ :=
  if R x y then 1 else 0

private theorem row (R : P → P → Prop)
    (pair : ∀ x ∈ s, ∀ y ∈ s, R x y ∨ R y x) (x : P) (hx : x ∈ s) :
    s.card < (∑ y ∈ s, bit R x y) + ∑ y ∈ s, bit R y x := by
  rw [← sum_add_distrib, ← sum_const_nat (s := s) (f := fun _ => 1) (m := 1)
    (by intros; rfl) |>.trans (Nat.mul_one _)]
  apply sum_lt_sum
  · intro y hy
    rcases pair x hx y hy with h|h <;> simp [bit,h]
  · have h := (pair x hx x hx).elim id id
    exact ⟨x,hx,by simp [bit,h]⟩

/-- Count a loop for each port, then remove the chosen port. -/
theorem half (R : P → P → Prop) (pair : ∀ x ∈ s, ∀ y ∈ s, R x y ∨ R y x)
    (hr : 0 < r) (hs : 2 * r ≤ s.card) :
    ∃ x ∈ s, ∃ t : Finset P, t ⊆ s ∧ x ∉ t ∧ r ≤ t.card ∧ ∀ y ∈ t, R x y := by
  have large : ∃ x ∈ s, r < ∑ y ∈ s, bit R x y := by
    by_contra! h
    have ne : s.Nonempty := card_pos.mp (by omega)
    have h₁ := sum_lt_sum_of_nonempty ne (row R pair)
    rw [sum_add_distrib, sum_comm (f := fun x y => bit R y x)] at h₁
    have h₂ : (∑ x ∈ s, ∑ y ∈ s, bit R x y) + (∑ x ∈ s, ∑ y ∈ s, bit R x y)
        ≤ ∑ _x ∈ s, s.card := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun x hx => by have := h x hx; omega
    exact h₁.not_ge h₂
  obtain ⟨x,hx,hw⟩ := large
  let u := s.filter (R x)
  have he : (∑ y ∈ s, bit R x y) = u.card := by
    unfold bit
    rw [← sum_filter]
    simp [u]
  have hu : x ∈ u := mem_filter.mpr ⟨hx,(pair x hx x hx).elim id id⟩
  refine ⟨x,hx,u.erase x,(erase_subset _ _).trans (filter_subset _ _),notMem_erase _ _,?_,?_⟩
  · rw [card_erase_of_mem hu]; omega
  · exact fun y hy => (mem_filter.mp (mem_of_mem_erase hy)).2

end TruthMines.Results.AgreementExtraction
