module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.ClockProof
public import TruthMines.Results.DistributedReadoutBarrier.ClockCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Two-sided folded-clock separation on arbitrary physical data. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


open Clock

public theorem folded_verified : Claim.folded := by
  intro d z s hd hw α _ _ B J hj hb v he
  obtain ⟨x,rfl⟩ := represent hw v
  rw [← norm_average,← cost_average hw,← avg_mul]
  apply avg_mono
  intro σ
  exact clock_verified d z (levelMass d s) (by omega) hw.2.2 α B J hj hb (along x σ)
    (end_condition hw J x he σ)

public theorem folded_zero_verified : Claim.folded_zero := by
  intro d z s hd hw α _ B J u hu hj hb
  let x := fun _ : Subsets d => u
  refine ⟨state s x,?_,?_,?_⟩
  · simp [state,x,hw.2.1,Matrix.mulVec_smul,hj]
  · have h : 0 < mass d (levelMass d s) (fun _ => u) := by
      apply sum_pos
      · intro i hi
        exact mul_pos (hw.2.2.pos (mem_range.mp hi).le) hu
      · exact ⟨0,mem_range.mpr (by omega)⟩
    rw [← norm_average,average]
    have hΩ : (0:ℝ) < Fintype.card (Orders d) := by exact_mod_cast Fintype.card_pos
    exact div_pos (sum_pos (fun _ _ => h) univ_nonempty) hΩ
  · rw [← cost_average hw]
    simp [average,cost,along,x,hb,walk,vectorNormSq]

end
end TruthMines.Results.DistributedReadoutBarrier
