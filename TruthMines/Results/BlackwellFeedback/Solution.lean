module

public import TruthMines.Results.BlackwellFeedback.Statement
import TruthMines.Results.BlackwellFeedback.Separation

/-!
# A strict advantage for noiseless feedback at zero error
-/

noncomputable section

namespace TruthMines.Results.BlackwellFeedback

public theorem feedback_achievable : Claim.feedback_achievable :=
  TruthMines.BMC.Feedback.feedback_achievable

public theorem feedback_lower : Claim.feedback_lower :=
  TruthMines.BMC.Feedback.feedback_lower

public theorem noFeedback_protocol : Claim.noFeedback_protocol :=
  fun h ↦ TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Feedback.NoFeedback.protocol h

public theorem no_feedback_bound : Claim.no_feedback_bound :=
  fun h ↦ TruthMines.BMC.Feedback.no_feedback_bound h

public theorem noFeedbackCapacity_le : Claim.noFeedbackCapacity_le :=
  TruthMines.BMC.Feedback.noFeedbackCapacity_le

/-- Fixed-length zero-error capacity increases by more than
0.0122 bits per use in each direction with feedback. -/
public theorem feedback_gain : Claim.feedback_gain :=
  TruthMines.BMC.Feedback.feedback_gain

end TruthMines.Results.BlackwellFeedback
