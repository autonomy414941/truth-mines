module

public import TruthMines.Results.FewDistances.ThreeDistance64.ProjectionNormers
public import Mathlib.Data.Fintype.Powerset

/-! # The exact ordered tail bound from two incompatible chord colors -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

/-- In a complete ordered graph, a two-coloring without consecutive
same-color directed edges has at most four vertices. -/
theorem card_le_four_of_two_chord_colors {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (color : ι → ι → Bool)
    (h : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k → color i j ≠ color j k) :
    S.card ≤ 4 := by
  classical
  let code (j : ι) : Finset Bool := (S.filter (fun i => i < j)).image (fun i => color i j)
  have hsep (j k : ι) (hj : j ∈ S) (hk : k ∈ S) (hjk : j < k) : code j ≠ code k := by
    intro he
    have hp : color j k ∈ code k :=
      Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hjk⟩, rfl⟩
    rw [← he] at hp
    obtain ⟨i, hi, hci⟩ := Finset.mem_image.mp hp
    exact h i (Finset.mem_filter.mp hi).1 j hj k hk (Finset.mem_filter.mp hi).2 hjk hci
  have hinj : Set.InjOn code (S : Set ι) := by
    intro j hj k hk he
    rcases lt_trichotomy j k with hlt | heq | hgt
    · exact (hsep j k hj hk hlt he).elim
    · exact heq
    · exact (hsep k j hk hj hgt he.symm).elim
  calc
    S.card = (S.image code).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Finset Bool) := Finset.card_le_univ _
    _ = 4 := by simp [Fintype.card_finset]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive mutual support on equally colored chords supplies the two-color
tail bound for an ultrametric sequence. -/
theorem card_le_four_of_tail_support {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (x : ι → E) (F : ι → ι → StrongDual ℝ E) (color : ι → ι → Bool)
    (hf : ∀ i ∈ S, ∀ j ∈ S, i < j → ‖F i j‖ ≤ 1 ∧ F i j (x j - x i) = ‖x j - x i‖)
    (hu : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k →
      ‖x k - x i‖ ≤ max ‖x j - x i‖ ‖x k - x j‖)
    (hp : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k → color i j = color j k →
      0 < F i j (x k - x j) ∧ 0 < F j k (x j - x i)) : S.card ≤ 4 := by
  apply card_le_four_of_two_chord_colors S color
  intro i hi j hj k hk hij hjk hcol
  have hF := hf i hi j hj hij
  have hG := hf j hj k hk hjk
  have h := hu i hi j hj k hk hij hjk
  have h' := hp i hi j hj k hk hij hjk hcol
  have he : (x j - x i) + (x k - x j) = x k - x i := by abel
  by_cases hlong : ‖x k - x j‖ ≤ ‖x j - x i‖
  · have hn := normer_nonpositive_of_longer_step hF.1 hF.2 (by
      rw [he]
      exact h.trans (max_eq_left hlong).le)
    exact (not_lt_of_ge hn) h'.1
  · have hn := normer_nonpositive_of_longer_step hG.1 hG.2 (by
      rw [add_comm, he]
      exact h.trans (max_eq_right (le_of_not_ge hlong)).le)
    exact (not_lt_of_ge hn) h'.2

end TruthMines.FewDistances.ThreeDistance64
