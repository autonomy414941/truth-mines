module

public import TruthMines.Results.KoszulRestriction.Statement
import TruthMines.Results.KoszulRestriction.Control
import TruthMines.Results.KoszulRestriction.Lifts
import TruthMines.Results.KoszulRestriction.Products

/-! A degree obstruction and the resulting lower Hilbert bound. -/

public section

namespace TruthMines.Results.KoszulRestriction

open Finset Module

theorem rise : Claim.rise := by
  intro D t C
  exact C.rise_to le_rfl

theorem control : Claim.control := by
  intro K e i R hi p
  exact ⟨R.reg_cycles hi p, fun _ h => R.end_bound hi h⟩

theorem cost : Claim.cost := by
  intro D e i t C R hi
  obtain ⟨n, hn, hx⟩ := rise C
  have hlt : n < t * max e (i + 1) + i :=
    lt_of_not_ge (fun h => hx ((control R hi t).2 n h))
  have hm : max e (i + 1) = max (e - 1) i + 1 := by omega
  rw [hm, Nat.mul_add, Nat.mul_one] at hlt
  omega

theorem restriction : Claim.restriction := by
  intro i t k V _ _ _ _ T h
  exact T.section_bound h

theorem hilbert : Claim.hilbert := by
  intro D e i k V _ _ _ _ T hi hD h
  by_contra! hlt
  obtain ⟨A, ha⟩ := restriction T hlt
  obtain ⟨C, ⟨R⟩⟩ := h A ha
  have hle := cost C R hi
  have hb : count D e i * max (e - 1) i ≤ D - i := Nat.div_mul_le_self _ _
  omega

theorem low : Claim.low := by
  intro b e i hb hi he
  cases b with
  | zero => omega
  | succ b =>
    have hcnt : count ((b + 1) * (e - 1)) e i = b := by
      unfold count
      rw [max_eq_left (by omega : i ≤ e - 1)]
      apply Nat.div_eq_of_lt_le
      · rw [Nat.succ_mul]
        omega
      · rw [Nat.succ_mul]
        omega
    unfold lower
    rw [hcnt, Nat.add_comm i b, Nat.add_sub_cancel]

end TruthMines.Results.KoszulRestriction
