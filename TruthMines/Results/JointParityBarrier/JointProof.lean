module
public import TruthMines.Results.JointParityBarrier.Statement
public import TruthMines.Results.JointParityBarrier.ScoreLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The finite joint bound. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

private theorem normalize {M A B : ℝ} (hM : 0 < M)
    (h : (A - 1) * M^2 ≤ Real.sqrt M * (B * M)) :
    A ≤ 1 + B / Real.sqrt M := by
  have hv : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ hv]
  apply le_of_mul_le_mul_right _ (show 0 < Real.sqrt M * M by positivity)
  calc
    _ = (A - 1) * M^2 := by
      rw [← mul_assoc, mul_assoc (A-1), ← sq (Real.sqrt M), Real.sq_sqrt hM.le]
      ring
    _ ≤ _ := h.trans (le_of_eq (by ring))

public theorem joint_verified : Claim.joint := by
  intro n k E _ _ _ H P Q u c a b q hc ha hab hb _ h hs hp hu hm hy j
  have h₀ := ha.trans hab
  have hl := score_lower hab hs hp hu h₀ hm hy j
  have ht := h.test_bound hc h₀ hb j
  have hr := ht.score_le (budget_pos k hc j).le
    (X := fun s => P s u) (Y := fun t => Q t u)
    (fun s => ((hp.1 s).bound u).trans hu.le) (fun t => ((hp.2.1 t).bound u).trans hu.le)
  exact normalize (by positivity) (hl.trans hr)

end
end TruthMines.Results.JointParityBarrier
