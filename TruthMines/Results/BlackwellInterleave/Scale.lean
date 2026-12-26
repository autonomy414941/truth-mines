module

public import TruthMines.Results.BlackwellInterleave.Match
public import TruthMines.Results.BlackwellInterleave.First

/-!
# Integer block sizes and slack

For every million units of matched output reserve one extra unit
of pair and singleton supply, and a further unit of raw input. The
tolerance in each empirical frequency is one part in ten million.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open Finset Filter Real
open scoped Classical

open Lists

def slack : ℝ := 0.0000001

def combos (n : ℕ) := 14000000 * n
def gaps (n : ℕ) := 7000000 * n
def pairs (n : ℕ) := 14000014 * n
def singles (n : ℕ) := 21000021 * n
def raw (n : ℕ) := 49000098 * n

theorem slack_pos : 0 < slack := by norm_num [slack]

private theorem room_of {m r : ℕ} {I : Type} [Fintype I] {p : ℝ}
    (h₁ : (r:ℝ) ≤ m * (p-slack))
    (h₂ : (Fintype.card I:ℝ) + m * (p+slack) ≤ r + m) :
    Room m I r p slack := by
  intro i hi
  have ha : r ≤ i.val := Nat.cast_le (α := ℝ) |>.mp (h₁.trans hi.1)
  have hb : (Fintype.card I:ℝ) + i.val ≤ r + m := (add_le_add_right hi.2 _).trans h₂
  have hc : Fintype.card I + i.val ≤ r + m := by exact_mod_cast hb
  exact ⟨by omega,ha,hc⟩

theorem raw_room (n : ℕ) :
    Room (raw n) (First.Places (pairs n) (singles n)) (pairs n) (2/7) slack := by
  apply room_of
  all_goals
    norm_num [First.Places,pairs,singles,raw,slack]
    linarith [Nat.cast_nonneg (α := ℝ) n]

variable {n : ℕ} {h : Fin (combos n + 1)}

theorem pair_room (hh : Around (2/5) slack h) :
    Room (pairs n) (Fin (combos n)) h.val (portion inPair) slack := by
  rw [proportion_pair]
  apply room_of
  all_goals
    norm_num [slack,combos,pairs,Around] at hh ⊢
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem single_room (hh : Around (2/5) slack h) :
    Room (singles n) (Second.Slots (combos n) (gaps n))
      (combos n - h.val) (portion inSpot) slack := by
  rw [proportion_spot]
  apply room_of
  all_goals
    rw [Nat.cast_sub (Nat.le_of_lt_succ h.isLt)]
    norm_num [Second.Slots,slack,combos,singles,gaps,Around] at hh ⊢
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem growing {d : ℕ} (h : 0 < d) : Tendsto (fun n : ℕ ↦ d*n) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun n ↦ Nat.le_mul_of_pos_left n h) tendsto_id

end TruthMines.BMC.Corner.Interleave
