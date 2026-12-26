module

public import TruthMines.Results.BlackwellPerfect.Statement

/-!
# Statement: Feedback strictly helps zero-error exchange on Blackwell's channel

Specification for `feedback_achievable`, `feedback_lower`, `noFeedback_protocol`,
`no_feedback_bound`, `noFeedbackCapacity_le`, and `feedback_gain`, along with
`NoFeedback`, `NoFeedbackAchievable`, and `noFeedbackCapacity`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Feedback

open Real
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {A B : Type} {n : ℕ}

def output (a b : Word Bool n) : Word Bool n := fun i ↦ a i && b i

def NoFeedback (u : A → Word Bool n) (v : B → Word Bool n) : Prop :=
  (∀ a, Function.Injective (fun b ↦ output (u a) (v b))) ∧
  (∀ b, Function.Injective (fun a ↦ output (u a) (v b)))

def NoFeedbackAchievable (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n a b : ℕ, N ≤ n ∧ 0 < a ∧ 0 < b ∧
    (r - ε) * n * log 2 ≤ log a ∧ (r - ε) * n * log 2 ≤ log b ∧
    ∃ (u : Fin a → Word Bool n) (v : Fin b → Word Bool n), NoFeedback u v

def noFeedbackCapacity : ℝ := sSup {r | NoFeedbackAchievable r}

end TruthMines.BMC.Feedback

namespace TruthMines.Results.BlackwellFeedback

open Real TruthMines.BMC TruthMines.BMC.Feedback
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
