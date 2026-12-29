module

public import TruthMines.Results.SignedTensorDegree.Statement
import TruthMines.Results.SignedTensorDegree.Tests
import TruthMines.Results.SignedTensorDegree.Schedule
import TruthMines.Results.SignedTensorDegree.Level

/-! Optimal degree and the sharp sign criterion. -/

public section

namespace TruthMines.Results.SignedTensorDegree

theorem exactDegree : Claim.exactDegree := by
  intro ι σ _ _ _ n c hp
  exact optimal n c hp

theorem defect : Claim.defect := by
  intro ι _ c a
  exact defect_eq c a

theorem sharp : Claim.sharp := by
  intro ι H _ _ _ A
  refine ⟨?_, sharp_of_independent A⟩
  intro ht
  by_contra h
  obtain ⟨c, _, hc⟩ := units_when_dependent A h
  obtain ⟨u, hu⟩ := ht c
  have hd := hc u
  omega

theorem obstruction : Claim.obstruction := by
  intro ι H _ _ _ A h
  obtain ⟨c, hu, hc⟩ := units_when_dependent A h
  exact ⟨c, hu, fun u => (hc u).trans_eq (mass_of_units c hu)⟩

theorem attainment : Claim.attainment := by
  intro ι σ H _ n c A k hk
  exact best_test n c A k hk

end TruthMines.Results.SignedTensorDegree
