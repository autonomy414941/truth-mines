-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Requests
public import TruthMines.Results.BooleanOracle.Diagonal

/-!
# Adding the two Boolean operations needed for the collapse

The added headers have at most four inner queries. The untagged parameter
families are arbitrary. Their inclusion by one-bit tags allows the use of
complete bounded computation problems without changing these operations.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Oracle
open Switch
noncomputable section


lemma outer_at (P : Library) (u : Command) : outer P u.encode = u.eval P := by
  simp [outer,u.enough]


variable (P : Library) (A : Table)

lemma base_inner (z : Key) : (tagged P).check (Request.base z).encode A = P.check z A := by
  change inner P _ A = _
  rw [inner_at]
  rfl

lemma base_outer (z : Key) :
    (tagged P).answer (Command.base z).encode A = P.head z ((tagged P).see A) := by
  change outer P _ _ = _
  rw [outer_at]
  rfl

lemma gate_answer (f : Bool) (a b c d : Key) :
    (tagged P).answer (Command.gate f a b c d).encode A =
      joinDiff f (diff (inner P a A) (inner P b A)) (diff (inner P c A) (inner P d A)) := by
  change outer P _ _ = _
  rw [outer_at]
  rfl

variable {P A}

lemma Valid.orderly (ha : Valid P A) (b : Room) : Orderly A b :=
  (ha (height b)).clean _ le_rfl

lemma Valid.marked (ha : Valid P A) (b : Room) : mark b A = true ↔ Occupied A b := by
  rw [mark_iff]
  exact ⟨fun ⟨l,_,h⟩ ↦ ⟨l,h⟩,fun ⟨l,h⟩ ↦ ⟨l,(ha.orderly b).1 l h,h⟩⟩

theorem Valid.difference (ha : Valid P A) (z : Key) :
    P.answer z A = diff (mark (slot z false) A) (mark (slot z true) A) := by
  have hc := (ha (pad z.1)).codes z le_rfl
  apply Bool.eq_iff_iff.mpr
  rw [diff,Bool.and_eq_true,Bool.not_eq_true']
  simpa only [Decodes,← ha.marked, Bool.not_eq_true] using hc

lemma inner_cell (P : Library) (A : Table) (z : Key) (b : Bool) :
    inner P (Request.cell z b).encode A = mark (slot z b) A := by
  rw [inner_at]; rfl

lemma inner_row (P : Library) (A : Table) (x y : Key) (b : Bool) :
    inner P (Request.row b x y).encode A = askRow b x y A := by
  rw [inner_at]; rfl

end
end TruthMines.Results.BooleanOracle.Oracle
