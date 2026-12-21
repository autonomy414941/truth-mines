module

public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
public import TruthMines.BinaryMultiplyingChannel.Average

/-!
# Fixed-length codes and asymptotic time bounds for Blackwell's binary multiplying channel

Reuses `Talk`, `Word`, `talk_word`, and `error` from
`TruthMines.Core.InformationTheory.BinaryMultiplyingChannel`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Filter TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

/-- Both senders have `m` independent uniform message bits. -/
def Code (m k : ℕ) (ε : ℝ) : Prop :=
  ∃ p q : Word Bool m → Word Bool m → Word Bool m, Talk k p q ∧ error p q ≤ ε

/-- An asymptotic upper bound in channel uses per message bit per terminal. -/
def TimeBound (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    ∃ k : ℕ, (k : ℝ) ≤ m * (r + ε) ∧ Code m k ε

theorem TimeBound.trivial : TimeBound 2 := by
  intro ε hε
  filter_upwards with m
  have hp := (talk_word m (id : Word Bool m → Word Bool m)
    (fun _ : Word Bool m ↦ fun _ ↦ true)).parallel
    (talk_word m (fun _ ↦ fun _ ↦ true) id)
  refine ⟨m + m, ?_, fun _ b ↦ b, fun a _ ↦ a, ?_, ?_⟩
  · push_cast
    nlinarith [(show (0 : ℝ) ≤ m by positivity)]
  · simpa using hp.post (fun _ v ↦ v.2) (fun _ v ↦ v.1)
  · simpa [error, ind] using hε.le

end TruthMines.BMC
