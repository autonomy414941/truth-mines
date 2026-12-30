module

public import TruthMines.Results.MultidegreeKernels.Statement
import TruthMines.Results.MultidegreeKernels.Comparison
import TruthMines.Results.MultidegreeKernels.Splitting

/-! Uniform multidegree stability from splitting one equation at a time. -/

public section

namespace TruthMines.Results.MultidegreeKernels

theorem artinian : Claim.artinian := by
  intro ι β _ _ _ _
  exact families_wf

theorem comparison : Claim.comparison := by
  intro ι β _ _ _ _ f hf
  exact grid_comparison hf

theorem stability : Claim.stability := by
  intro ι β _ _ _ _ f hf
  obtain ⟨M, B, hm, hb, h⟩ := grid_comparison hf
  exact uniform_of_comparison hm hb h

theorem subspaces : Claim.subspaces := by
  intro ι K V _ _ _ _ _ _ f h
  have hg : Grid f := by
    intro x i a b z ha hb
    exact (h x i a b).trans (sup_le ha hb)
  obtain ⟨M, B, hm, hb, h'⟩ := grid_comparison hg
  exact uniform_of_comparison hm hb h'

theorem split : Claim.split := by
  intro ι V _ _ _ _ _ G f hf
  exact ⟨subspaces f hf.addition, hf.antitone, hf.constant_tail⟩

end TruthMines.Results.MultidegreeKernels
