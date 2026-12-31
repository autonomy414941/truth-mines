module

public import TruthMines.Results.BlackwellPerfect.Statement
public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Rates
public import TruthMines.Results.BlackwellPerfect.Bound

/-!
# Strict separation of fixed-length zero error from vanishing error

Both capacities are measured symmetrically in bits per channel use
with arbitrary deterministic feedback codes. At every finite block
length the sum of rates of a perfect code is at most 1.246.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

/-- For every pair of finite nonempty alphabets and every block length,
perfect decoding forces a sum rate at most 1.246 bits per use. -/
theorem blackwell_zero_error_converse {A B : Type} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {n : ℕ} {f : A → B → B} {g : A → B → A}
    (talk : Talk n f g) (he : ∀ a b, f a b = b ∧ g a b = a) :
    log (Fintype.card A) + log (Fintype.card B) ≤ 1.246 * n * log 2 := by
  convert Perfect.sum_rate talk he using 1
  ring

theorem ZeroErrorAchievable.le {r : ℝ} (h : ZeroErrorAchievable r) : r ≤ 0.623 := by
  refine SymmetricRate.le_of_sum_bound h ?_
  intro ε n a b _ ha hb hcode
  obtain ⟨f,g,ht,he⟩ := hcode
  let _ : NeZero a := ⟨ha.ne'⟩
  let _ : NeZero b := ⟨hb.ne'⟩
  simpa only [Fintype.card_fin] using Perfect.sum_rate ht he

theorem zeroErrorCapacity_le : zeroErrorCapacity ≤ 0.623 :=
  csSup_le ⟨0,ZeroErrorAchievable.zero⟩ (fun _ hr ↦ ZeroErrorAchievable.le hr)




end TruthMines.BMC
