module

public import TruthMines.Results.BlackwellFeedback.Statement
public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Rates
public import TruthMines.Results.BlackwellFeedback.Cancellative
public import TruthMines.Results.BlackwellFeedback.Achieve

/-!
# A strict advantage for noiseless feedback at zero error

A nonadaptive encoder chooses one whole input word from its
own message. Each terminal must recover the other message
from its own message and the common output, for every pair.
The achievable-rate conventions agree with ZeroErrorAchievable.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Feedback

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Feedback Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
variable {A B : Type} {n : ℕ}

theorem no_feedback_bound [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {u : A → Word Bool n} {v : B → Word Bool n} (h : NoFeedback u v) :
    log (Fintype.card A) + log (Fintype.card B) ≤ 2 * n * log (3/2) := by
  rw [← Fintype.card_fin n]
  refine cancellative_bound (silent ∘ u) (silent ∘ v)
    (fun b a a' e ↦ h.silent_left b ?_) (fun a b b' e ↦ h.silent_right a ?_)
  all_goals ext i; simpa using Finset.ext_iff.mp e i

theorem noFeedbackCapacity_le : noFeedbackCapacity ≤ log (3/2) / log 2 := by
  apply csSup_le ⟨0,NoFeedbackAchievable.zero⟩
  intro r h
  change NoFeedbackAchievable r at h
  refine SymmetricRate.le_of_sum_bound h ?_
  intro ε n a b _ ha hb hcode
  obtain ⟨u,v,huv⟩ := hcode
  let _ : NeZero a := ⟨ha.ne'⟩
  let _ : NeZero b := ⟨hb.ne'⟩
  calc
    _ ≤ 2 * n * log (3/2) := by simpa [Fintype.card_fin] using no_feedback_bound huv
    _ = _ := by field_simp [ln2_pos.ne']

open TruthMines.Core.InformationTheory.Grid

/-- Fixed-length zero-error capacity increases by more than
0.0122 bits per use in each direction with feedback. -/
theorem feedback_gain : noFeedbackCapacity + 0.0122 < zeroErrorCapacity := by
  have hh := log_upper (n := 3) (d := 2) (x := 405465120) (by decide +kernel)
  norm_num [TruthMines.Core.InformationTheory.Grid.val,scale] at hh
  have hu : log (3/2) / log 2 < 0.585 := by
    apply (div_lt_iff₀ (log_pos (by norm_num))).mpr
    linarith only [hh,lower_two]
  linarith only [hu,noFeedbackCapacity_le,feedback_lower]


end TruthMines.BMC.Feedback
