module

public import TruthMines.Results.BlackwellPerfect.Statement
import TruthMines.Results.BlackwellPerfect.Capacity
import TruthMines.Results.BlackwellInterleave.Solution

/-!
# Strict separation of fixed-length zero error from vanishing error
-/

noncomputable section

namespace TruthMines.Results.BlackwellPerfect

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel TruthMines.BMC

/-- For every pair of finite nonempty alphabets and every block length,
perfect decoding forces a sum rate at most 1.246 bits per use. -/
public theorem blackwell_zero_error_converse : Claim.blackwell_zero_error_converse :=
  fun talk he ↦ BMC.blackwell_zero_error_converse talk he

public theorem zeroErrorCapacity_le : Claim.zeroErrorCapacity_le :=
  BMC.zeroErrorCapacity_le

/-- Even with feedback, the two notions of capacity differ by
at least 0.0101358 bits per use in each direction. -/
public theorem zeroErrorCapacity_gap : Claim.zeroErrorCapacity_gap := by
  have h₁ : zeroErrorCapacity ≤ 0.623 := BMC.zeroErrorCapacity_le
  have h₂ : 0.6331358 ≤ symmetricCapacity := BlackwellInterleave.le_symmetricCapacity
  show zeroErrorCapacity + 0.0101358 ≤ symmetricCapacity
  linarith

public theorem zeroErrorCapacity_lt_symmetricCapacity : Claim.zeroErrorCapacity_lt_symmetricCapacity := by
  have h : zeroErrorCapacity + 0.0101358 ≤ symmetricCapacity := zeroErrorCapacity_gap
  show zeroErrorCapacity < symmetricCapacity
  linarith

end TruthMines.Results.BlackwellPerfect
