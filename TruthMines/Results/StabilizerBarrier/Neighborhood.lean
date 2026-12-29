module

public import TruthMines.Results.StabilizerBarrier.Locality

/-!
# Affected terms counted by overlap of input cones
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped Classical

variable {n m r Δ : ℕ}

def nearby (R : Fin n → Wires n) (S : Fin m → Wires n) (C : Wires n) :=
  univ.filter fun i => ¬Disjoint C (cone R (S i))

variable (R : Fin n → Wires n) (S : Fin m → Wires n) (O : Wires n)

theorem nearby_count (hS : ∀ i, S i ⊆ O) (hΔ : ∀ j ∈ O, incidence S j ≤ Δ)
    {C : Wires n} (hr : (reach O R C).card ≤ r) :
    (nearby R S C).card ≤ r * Δ := by
  let I := fun j => univ.filter fun i => j ∈ S i
  have hs : nearby R S C ⊆ (reach O R C).biUnion I := by
    intro i hi
    obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hi).2
    obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hx'
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hS i hj,
      Finset.not_disjoint_iff.mpr ⟨x,hx,hj'⟩⟩,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have he (j : Fin n) (hj : j ∈ reach O R C) : (I j).card ≤ Δ :=
    hΔ _ (mem_filter.mp hj).1
  refine (card_le_card hs).trans ((card_biUnion_le ..).trans ((sum_le_sum he).trans ?_))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hr

/-- Assign a word to one cone containing it. Use the whole list for words
outside the local alphabet, which are never selected. -/
def affected (p : Label n) : Finset (Fin m) :=
  if h : ∃ i, p ∈ supported (cone R (S i)) then nearby R S (cone R (S h.choose))
  else univ

theorem affected_eq {p : Label n} (h : ∃ i, p ∈ supported (cone R (S i))) :
    affected R S p = nearby R S (cone R (S h.choose)) := dite_eq_left h

theorem affected_card (hS : ∀ i, S i ⊆ O) (hΔ : ∀ j ∈ O, incidence S j ≤ Δ)
    (hr : ∀ i, (reach O R (cone R (S i))).card ≤ r) (p : Label n)
    (h : ∃ i, p ∈ supported (cone R (S i))) :
    (affected R S p).card ≤ r * Δ := by
  rw [affected_eq R S h]
  exact nearby_count R S O hS hΔ (hr _)

theorem affected_lists (T : Finset (Label n))
    (ht : ∀ p ∈ T, ∃ i, p ∈ supported (cone R (S i))) :
    (T.image (affected R S)).card ≤ countCones R S := by
  let C := univ.image fun i => cone R (S i)
  have hs : T.image (affected R S) ⊆ C.image (nearby R S) := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    rw [affected_eq R S (ht p hp)]
    exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ _))
  exact (card_le_card hs).trans card_image_le

theorem unaffected (p : Label n) (i : Fin m) (hi : i ∉ affected R S p)
    {A : TruthMines.Core.InformationTheory.Quantum.BinaryWeyl.Op n} (ha : A ∈ onWires (cone R (S i))) :
    Commute (TruthMines.Core.InformationTheory.Quantum.BinaryWeyl.spin p) A := by
  unfold affected at hi
  split at hi
  · rename_i h
    have hd : Disjoint (cone R (S h.choose)) (cone R (S i)) := by
      by_contra hn
      exact hi (mem_filter.mpr ⟨mem_univ _,hn⟩)
    exact spin_commutes hd h.choose_spec ha
  · exact (hi (mem_univ _)).elim

end TruthMines.Results.StabilizerBarrier
