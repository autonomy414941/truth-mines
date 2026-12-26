module

public import TruthMines.Core.Combinatorics.UniformIntegerCoupling.Pairing

/-! Peel off an edge from a loopless multigraph degree sequence. -/

@[expose] public section


open Finset Module

namespace TruthMines.Core.Combinatorics.UniformIntegerCoupling
noncomputable section

variable {I : Type} [Fintype I]

def Widths (D : ℕ) (h : I → ℕ) : Prop :=
  (∀ i, h i ≤ D) ∧ ∑ i, h i = 2*D

theorem widths_exist (hm : 2 ≤ Fintype.card I) (D : ℕ) :
    ∃ h : I → ℕ, Widths D h := by
  classical
  obtain ⟨i,_,j,_,hne⟩ := one_lt_card.mp
    (show 1 < (univ : Finset I).card by rw [card_univ]; exact hm)
  refine ⟨fun k => (if k = i then D else 0) + (if k = j then D else 0),?_,?_⟩
  · intro k
    by_cases hk : k = i
    · simp [hk,hne]
    · simp [hk]
      split <;> omega
  · simp [sum_add_distrib,two_mul]

variable [DecidableEq I]

theorem remove_edge {D : ℕ} (hm : 2 ≤ Fintype.card I) {h : I → ℕ}
    (hw : Widths (D+1) h) :
    ∃ (g : I → ℕ) (i j : I), i ≠ j ∧ Widths D g ∧
      ∀ k, h k = g k + (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
  obtain ⟨hu,hs⟩ := hw
  obtain ⟨i,hi,hi'⟩ := exists_max_image (univ : Finset I) h
    (card_pos.mp (by rw [card_univ]; omega))
  obtain ⟨j,hj,hj'⟩ := exists_max_image (univ.erase i) h
    (card_pos.mp (by rw [card_erase_of_mem hi,card_univ]; omega))
  have hji := (mem_erase.mp hj).1
  have hp : 0 < h j := by
    by_contra! hz
    have h0 := sum_eq_zero (s := univ.erase i) (f := h)
      fun k hk => Nat.eq_zero_of_le_zero ((hj' k hk).trans hz)
    have ht := sum_erase_add univ h hi
    have := hu i
    omega
  have hp' := hp.trans_le (hi' j (mem_univ _))
  have hc (k : I) (ki : k ≠ i) (kj : k ≠ j) : h k ≤ D := by
    have hb := sum_le_sum_of_subset (f := h) (subset_univ ({k,i,j} : Finset I))
    rw [sum_insert (by simp [ki,kj]),sum_insert (by simp [Ne.symm hji]),sum_singleton] at hb
    have := hi' k (mem_univ _)
    have := hj' k (mem_erase.mpr ⟨ki,mem_univ _⟩)
    omega
  let g (k : I) := h k - (if k = i then 1 else 0) - (if k = j then 1 else 0)
  have he (k : I) : h k = g k + (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
    by_cases ki : k = i
    · subst k
      simp [g,Ne.symm hji]
      omega
    by_cases kj : k = j
    · subst k
      simp [g,hji]
      omega
    simp [g,ki,kj]
  refine ⟨g,i,j,Ne.symm hji,⟨?_,?_⟩,he⟩
  · intro k
    have ht := hu k
    have hk := he k
    by_cases ki : k = i
    · simp [ki] at hk ht ⊢
      omega
    by_cases kj : k = j
    · simp [kj] at hk ht ⊢
      omega
    simpa [g,ki,kj] using hc k ki kj
  · have hh := sum_congr (s₁ := univ) rfl fun k _ => he k
    simp [sum_add_distrib,hs] at hh
    omega

end
end TruthMines.Core.Combinatorics.UniformIntegerCoupling
