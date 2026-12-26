module

public import TruthMines.Results.PrescribedBases.Prescribed

/-! # Counting the h-element subsets -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases

variable {h n : ℕ} [NeZero n] {A : Finset (ZMod n)}

theorem Restricted.count (ha : Restricted h A) : n ≤ A.card.choose h := by
  let f (s : Finset (ZMod n)) := ∑ x ∈ s, x
  have he : (A.powersetCard h).image f = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨y,hy,hx⟩ := ha x
    refine mem_image.mpr ⟨univ.image y, mem_powersetCard.mpr ⟨?_,?_⟩, ?_⟩
    · exact image_subset_iff.mpr fun i _ => hy i
    · rw [card_image_of_injective _ y.injective, card_univ, Fintype.card_fin]
    · unfold f
      rwa [sum_image y.injective.injOn]
  simpa only [he, card_univ, ZMod.card, card_powersetCard] using
    (card_image_le (s := A.powersetCard h) (f := f))

theorem Restricted.lower (ha : Restricted h A) : h.factorial * n ≤ A.card ^ h := by
  have hh := Nat.mul_le_mul_left h.factorial ha.count
  rw [← Nat.descFactorial_eq_factorial_mul_choose] at hh
  exact hh.trans (Nat.descFactorial_le_pow _ _)

end TruthMines.Results.PrescribedBases
