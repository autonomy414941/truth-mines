import TruthMines.OddPeriodReset.Charge
import TruthMines.OddPeriodReset.Period
import TruthMines.OddPeriodReset.Synchronizes

/-!
# Quadratic reset lengths with a logarithmic common odd exponent
-/

open Function TruthMines.CernyCubicResetBound

namespace TruthMines.OddPeriodReset

/-- In each dimension d = 3^r, a binary example on n = 2·3^d states.
Every periodic point of every word is fixed by its (3d)-th power,
and the reset threshold is at least n²/4 + 3n/4 − 5/2. -/
theorem involution_free_reset (r : ℕ) :
    let d := 3^r
    Fintype.card (State d (3^d)) = 2 * 3^d ∧
    (machine d (3^d)).IsSynchronizing ∧
    (∀ (w : List Bool) (x : State d (3^d)),
      (machine d (3^d)).eval ((machine d (3^d)).eval x w) w = x →
        (machine d (3^d)).eval x w = x) ∧
    (∀ (w : List Bool) (x : State d (3^d)) (m : ℕ), 0 < m →
      IsPeriodicPt (act d (3^d) w) m x → IsPeriodicPt (act d (3^d) w) (3*d) x) ∧
    3^d * (2 * 3^d + 3) ≤ 2 * (machine d (3^d)).resetThreshold + 5 := by
  intro d
  have hd : Odd d := (by decide : Odd 3).pow
  have hk : d ∣ 3^d := pow_dvd_pow 3 (show r < 3^r from Nat.lt_pow_self (by decide)).le
  let : Nonempty (State d (3^d)) := ⟨sink d _⟩
  have hs := synchronizes d (3^d)
  refine ⟨by rw [states_card,two_mul],hs,no_involution hd,fun w _ _ => period w,?_⟩
  obtain ⟨w,hw,hr⟩ := (machine d (3^d)).exists_resetWord_of_isSynchronizing hs
  rw [← hw]
  exact lower hk hr

end TruthMines.OddPeriodReset
