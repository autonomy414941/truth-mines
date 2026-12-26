module

public import TruthMines.Results.BlackwellConverse.Statement

/-!
# Statement: Strict separation of fixed-length zero error from vanishing error

Specification for `blackwell_zero_error_converse`, `zeroErrorCapacity_le`,
`zeroErrorCapacity_gap`, and `zeroErrorCapacity_lt_symmetricCapacity`, along with
`ZeroErrorAchievable` and `zeroErrorCapacity`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Real
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

/-- Symmetric rates in the closure with zero error at each block
length in the witnessing sequence. -/
def ZeroErrorAchievable (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n a b : ℕ, N ≤ n ∧ 0 < a ∧ 0 < b ∧
    (r - ε) * n * log 2 ≤ log a ∧ (r - ε) * n * log 2 ≤ log b ∧
    ∃ (f : Fin a → Fin b → Fin b) (g : Fin a → Fin b → Fin a),
      Talk n f g ∧ ∀ i j, f i j = j ∧ g i j = i

def zeroErrorCapacity : ℝ := sSup {r | ZeroErrorAchievable r}

end TruthMines.BMC

namespace TruthMines.Results.BlackwellPerfect

open Real TruthMines.BMC
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

/-- For every pair of finite nonempty alphabets and every block length,
perfect decoding forces a sum rate at most 1.246 bits per use. -/
def Claim.blackwell_zero_error_converse : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {n : ℕ} {f : A → B → B} {g : A → B → A},
    Talk n f g → (∀ a b, f a b = b ∧ g a b = a) →
    log (Fintype.card A) + log (Fintype.card B) ≤ 1.246 * n * log 2

def Claim.zeroErrorCapacity_le : Prop :=
  zeroErrorCapacity ≤ 0.623

/-- Even with feedback, the two notions of capacity differ by
at least 0.0101358 bits per use in each direction. -/
def Claim.zeroErrorCapacity_gap : Prop :=
  zeroErrorCapacity + 0.0101358 ≤ symmetricCapacity

def Claim.zeroErrorCapacity_lt_symmetricCapacity : Prop :=
  zeroErrorCapacity < symmetricCapacity

end TruthMines.Results.BlackwellPerfect
