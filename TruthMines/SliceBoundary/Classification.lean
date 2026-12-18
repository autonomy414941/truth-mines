import TruthMines.Core.Algebra.TensorStrength
import TruthMines.Core.FieldTheory.InseparableGeneration
import TruthMines.SliceBoundary.Independent
import TruthMines.InseparableSlice.Instability

/-! Characteristic-two classification of trilinear slice-rank stability. -/

open TruthMines.InseparableSlice
  TruthMines.Core.Algebra.TensorStrength
  TruthMines.Core.FieldTheory.InseparableGeneration

namespace TruthMines.SliceBoundary

noncomputable section

/-- A single comparison constant for all finite cubic formats over K. -/
def Stable (K : Type) [Field K] : Prop :=
  ∃ C : ℕ, ∀ (ι : Type) [Fintype ι] (T : Table ι K),
    sliceRank T ≤ C * sliceRank (changeField T : Table ι (AlgebraicClosure K))

variable {K : Type} [Field K]

theorem uniform {p : ℕ} [Fact p.Prime] [CharP K p] {ι : Type} [Fintype ι] (b : List K) (hb : Generates p b)
    (T : Table ι K) : sliceRank T ≤
    3 ^ (b.length+1) * sliceRank (changeField T : Table ι (AlgebraicClosure K)) :=
  bounded_generators _ (generators b hb) T

theorem failure [CharP K 2] (h : ¬ ∃ b : List K, Generates 2 b) (C : ℕ) :
    ∃ (n : ℕ) (T : Table (Word n) K),
      C * sliceRank (changeField T : Table (Word n) (AlgebraicClosure K)) < sliceRank T := by
  obtain ⟨m, hm⟩ := price_gap C
  obtain ⟨t,ht⟩ := independent h (3*m)
  have hg : 2 ^ (3*m) ≤ sliceRank (tensor t) := by
    have hh := full_rank (tensor t) (fun x hx =>
      injective_of_scalar t x (fun he => hx (ht x he)))
    simpa [Word, Fintype.card_fun] using hh
  refine ⟨3*m, tensor t, ?_⟩
  rw [change_tensor]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left C (extension_bound _)) (hm.trans_le hg)

/-- A field of characteristic two has a uniform trilinear slice-rank
comparison with its algebraic closure if and only if a finite list
generates the field over its squares. -/
theorem classification (K : Type) [Field K] [CharP K 2] :
    Stable K ↔ ∃ b : List K, Generates 2 b := by
  constructor
  · rintro ⟨C,hC⟩
    by_contra h
    obtain ⟨n,T,hT⟩ := failure h C
    exact hT.not_ge (hC _ T)
  · rintro ⟨b,hb⟩
    exact ⟨3 ^ (b.length+1), fun _ _ T => uniform b hb T⟩

end
end TruthMines.SliceBoundary
