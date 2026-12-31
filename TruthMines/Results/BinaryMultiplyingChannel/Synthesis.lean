module

public import TruthMines.Results.BinaryMultiplyingChannel.Opening
public import TruthMines.Results.BinaryMultiplyingChannel.Leftovers
public import TruthMines.Results.BinaryMultiplyingChannel.GapQuery
public import TruthMines.Results.BinaryMultiplyingChannel.CycleRate

/-!
# Combining the queries

The number of unmarked letters available per heavy letter exceeds two.
The ordinary gap terms from the leftovers and the triples add up to
exactly one copy of the ordinary gap gain per elbow. The cycle query
provides a separate gain.
-/

@[expose] public section

noncomputable section

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

namespace TruthMines.BMC

private theorem combine {m h l f v j c b : ℝ} (hm : 0 < m) (hl : 0 < l)
    (ht : m = h + l) (hf : m * f = h)
    (htr : 6 * h * l * v + 3 * c ≤ 3 * h * l ^ 2 * j)
    (hgr : f * j + (1 - 3 * f) * (v / l) ≤ b / m) :
    l ^ 2 * v + c ≤ l ^ 2 * b := by
  have ha : h * j + (m - 3 * h) * (v / l) ≤ b := by
    rw [← hf]
    linarith only [(le_div_iff₀ hm).mp hgr]
  rw [ht] at ha
  have hb : (h * j) * l + (h + l - 3 * h) * v ≤ b * l := by
    simpa only [add_mul, mul_assoc, div_mul_cancel₀ _ hl.ne'] using
      mul_le_mul_of_nonneg_right ha hl.le
  linarith only [mul_le_mul_of_nonneg_right hb hl.le, htr]

variable {U T D : Type} [Fintype U] [Fintype T] [Fintype D]
  [Nonempty U] [Nonempty T] [Nonempty D]

private theorem triple_bound {c : ℝ} (hc : 3 * c ≤ total (cx : Cycle D → _) cy) :
    6 * (mass D * mass U) * mass (Light U T D) * baseGain (mass U) (mass T) +
      3 * (mass U ^ 4 * c) ≤
    3 * (mass D * mass U) * mass (Light U T D) ^ 2 * credit (ax : Triple U T D → _) ay := by
  have ht := triple_split (U := U) (T := T) (D := D)
  rw [← meeting_total] at ht
  conv_rhs at ht => rw [total, mass_triple]
  rw [mass_light] at ht ⊢
  linarith only [ht, GapQuery.bound (U := U) (T := T) (D := D),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ mass U ^ 4 from by positivity)]

theorem strategy (hf : 3 * (mass D * mass U) < mass (Elbow U T D))
    {c : ℝ} (hc : 3 * c ≤ total (cx : Cycle D → _) cy) :
    mass (Light U T D) ^ 2 * baseGain (mass U) (mass T) + mass U ^ 4 * c ≤
      mass (Light U T D) ^ 2 * Opening.bill (mass U) (mass T) (mass D) := by
  let := triple_nonempty (U := U) (T := T) (D := D)
  let : Nonempty (Subtype (unmarked (heavy : Elbow U T D → _))) :=
    Nonempty.map remaining inferInstance
  have h₀ : (3 : ℕ) * portion (heavy : Elbow U T D → _) < 1 := by
    apply lt_of_mul_lt_mul_left _ (mass_pos (Elbow U T D)).le
    rw [mul_one, mul_left_comm, heavy_mass]
    norm_num only [Nat.cast_ofNat]
    exact hf
  have hh := Grouping.bound joint_elbow local_heavy (by decide : 0 < 3) h₀
    triple_credit.le leftover_bound Opening.cap
  norm_num only [Nat.cast_ofNat] at hh
  exact combine (mass_pos _) (mass_pos _) mass_elbow heavy_mass (triple_bound hc) hh

end TruthMines.BMC
