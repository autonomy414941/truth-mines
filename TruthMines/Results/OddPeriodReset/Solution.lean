module

public import TruthMines.Results.OddPeriodReset.Statement
import TruthMines.Results.OddPeriodReset.Charge
import TruthMines.Results.OddPeriodReset.Period
import TruthMines.Results.OddPeriodReset.Synchronizes

/-!
# Proofs for Quadratic Reset Lengths Without Involutions
-/

open Function TruthMines.Core.Automata

namespace TruthMines.Results.OddPeriodReset

public theorem involution_free_reset : Claim.involution_free_reset := by
  intro r
  dsimp only
  let d := 3 ^ r
  have hd : Odd d := (by decide : Odd 3).pow
  have hk : d ∣ 3 ^ d := pow_dvd_pow 3 (show r < 3 ^ r from Nat.lt_pow_self (by decide)).le
  let : Nonempty (State d (3 ^ d)) := ⟨sink d _⟩
  have hs := synchronizes d (3 ^ d)
  refine ⟨by rw [states_card, two_mul], hs, no_involution hd, fun w _ _ => period w, ?_⟩
  obtain ⟨w, hw, hr⟩ := (machine d (3 ^ d)).exists_resetWord_of_isSynchronizing hs
  rw [← hw]
  exact lower hk hr

end TruthMines.Results.OddPeriodReset
