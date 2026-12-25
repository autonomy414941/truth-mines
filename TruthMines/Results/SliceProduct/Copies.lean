module

public import TruthMines.Results.SliceProduct.Projections

/-! Each block separately supplies a ground-field vanishing product.
Averaging its cost loses at most the extension degree per block. -/

@[expose] public section

namespace TruthMines.Results.SliceProduct
open Finset Module Core.Algebra.SliceRank
noncomputable section

variable {K L I J : Type} [Field K] [Field L] [Algebra K L] [Fintype I] [Fintype J]
  {d r : ℕ} [NeZero d]

theorem copy_bound [FiniteDimensional K L] [Nonempty J] (T : (Fin d → I) → K)
    (w : J → L) (hw : Core.Algebra.PartitionRank.Copies d K w)
    (hd : finrank K L ≤ r * Fintype.card J) :
    sliceRank T ≤ r * sliceRank (change L T) := by
  obtain ⟨U,hu,hc⟩ := optimal (change L T)
  choose V hv he using fun i => project_space (K := K) w (U i)
  have hh (j : J) : Vanishes T (fun i => V i j) := by
    intro x hx
    choose y hy hx' using fun i => he i j _ (hx i)
    have hz := hw I Unit (fun f _ => T f) y () (hu _ hy) j
    rw [show (fun i a => y i (j,a)) = x from funext fun i => funext (hx' i)] at hz
    exact hz
  have hc' : (∑ j, cost (fun i => V i j)) ≤ finrank K L * cost U := by
    simp only [cost]
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun i _ => hv i
  have h₁ : Fintype.card J * sliceRank T ≤ ∑ j, cost (fun i => V i j) := by
    simpa using sum_le_sum (s := univ) (fun j _ => sliceRank_le (T := T) ⟨_,hh j,le_rfl⟩)
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := J))
  exact ((h₁.trans hc').trans (Nat.mul_le_mul hd hc)).trans (le_of_eq (by ac_rfl))

end
end TruthMines.Results.SliceProduct
