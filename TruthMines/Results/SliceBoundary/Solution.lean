module

public import TruthMines.Results.SliceBoundary.Statement
import TruthMines.Results.SliceBoundary.Independent
import TruthMines.Results.InseparableSlice.Instability

/-!
# Solutions for Characteristic-Two Classification of Trilinear Slice-Rank Stability
-/

set_option autoImplicit false

namespace TruthMines.Results.SliceBoundary

open TruthMines.Results.InseparableSlice
  TruthMines.Core.Algebra.TensorStrength
  TruthMines.Core.FieldTheory.InseparableGeneration

public theorem uniform : Claim.uniform := by
  intro K _ p _ _ ι _ b hb T
  exact bounded_generators _ (generators b hb) T

public theorem failure : Claim.failure := by
  intro K _ _ h C
  obtain ⟨m, hm⟩ := price_gap C
  obtain ⟨t, ht⟩ := independent h (3 * m)
  have hg : 2 ^ (3 * m) ≤ sliceRank (tensor t) := by
    have hh := full_rank (tensor t) (fun x hx =>
      injective_of_scalar t x (fun he => hx (ht x he)))
    simpa [Word, Fintype.card_fun] using hh
  refine ⟨3 * m, tensor t, ?_⟩
  rw [change_tensor]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left C (extension_bound _)) (hm.trans_le hg)

public theorem classification : Claim.classification := by
  intro K _ _
  constructor
  · rintro ⟨C, hC⟩
    by_contra h
    obtain ⟨n, T, hT⟩ := failure h C
    exact hT.not_ge (hC _ T)
  · rintro ⟨b, hb⟩
    exact ⟨3 ^ (b.length + 1), fun _ _ T => uniform b hb T⟩

end TruthMines.Results.SliceBoundary
