module

public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.RateDefinitions

/-!
# Statement: Feedback strictly helps zero-error exchange on Blackwell's channel

Specification for `feedback_achievable`, `feedback_lower`, `noFeedback_protocol`,
`no_feedback_bound`, `noFeedbackCapacity_le`, and `feedback_gain` using the shared Core feedback rate definitions.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BlackwellFeedback

open Real TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Feedback
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

def Claim.feedback_achievable : Prop := ZeroErrorAchievable 0.5972

def Claim.feedback_lower : Prop := 0.5972 ≤ zeroErrorCapacity

def Claim.noFeedback_protocol : Prop :=
  ∀ {A B : Type} {n : ℕ} [Nonempty A] [Nonempty B]
    {u : A → Word Bool n} {v : B → Word Bool n}, NoFeedback u v →
    Talk n (fun (_ : A) (b : B) ↦ b) (fun (a : A) (_ : B) ↦ a)

def Claim.no_feedback_bound : Prop :=
  ∀ {A B : Type} {n : ℕ} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {u : A → Word Bool n} {v : B → Word Bool n}, NoFeedback u v →
    log (Fintype.card A) + log (Fintype.card B) ≤ 2 * n * log (3/2)

def Claim.noFeedbackCapacity_le : Prop := noFeedbackCapacity ≤ log (3/2) / log 2

/-- Fixed-length zero-error capacity increases by more than
0.0122 bits per use in each direction with feedback. -/
def Claim.feedback_gain : Prop := noFeedbackCapacity + 0.0122 < zeroErrorCapacity

end TruthMines.Results.BlackwellFeedback
