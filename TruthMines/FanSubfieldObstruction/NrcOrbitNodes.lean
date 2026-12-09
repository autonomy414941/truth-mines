import TruthMines.FanSubfieldObstruction.GlynnOrbitRepresentatives
import TruthMines.FanSubfieldObstruction.NrcRationalLines
import TruthMines.FanSubfieldObstruction.NrcOrbitData

/-!
# The 21,585 three-pivot normal chart nodes and 44 orbit representatives
-/

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcOrbitTable

open GlynnBoundary GlynnOrbitTable NrcSecant

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Construct a `NormalChartLine` (`pivot ∈ {6, 7, 8}`) from two five-digit base-9 codes. -/
def nrcChart (u v : Nat) (h : Reduced u v) : NormalChartLine where
  origin := decode u
  direction := decode v
  pivot := ⟨6 + (pivotOf v).val, by have := (pivotOf v).isLt; omega⟩
  frame := fun j => by simp [decode, frameIndex, j.isLt]
  unit := by
    change fin9ToF9 (digit u 0) = 1 ∧ fin9ToF9 (digit v 0) = 0
    rw [h.1, show digit v 0 = 0 from h.2.2.2 0 (Nat.zero_le _)]
    decide
  pivot_gt := by dsimp; omega
  pivot_entry := by
    have hgt : ¬ 6 + (pivotOf v).val < 5 := by omega
    have he : 6 + (pivotOf v).val - 5 = (pivotOf v).val + 1 := by omega
    simp only [decode, hgt, ↓reduceIte, he, h.2.1, h.2.2.1]
    decide
  before := by
    intro i hi
    by_cases hlt : i.val < 5
    · simp [decode, hlt]
    · change i.val < 6 + (pivotOf v).val at hi
      have hb : i.val - 5 ≤ (pivotOf v).val := by omega
      have hp := (pivotOf v).isLt
      have hh := h.2.2.2 ⟨i.val - 5, by omega⟩ hb
      simp only [decode, hlt, ↓reduceIte]
      rw [show digit v (i.val - 5) = 0 from hh]
      decide

def nrcRepOrigin (j : Fin 44) : Nat := NrcOrbitData.repOrigin j.val
def nrcRepDirection (j : Fin 44) : Nat := NrcOrbitData.repDirection j.val

private theorem nrcRep_reduced : ∀ j : Fin 44,
    Reduced (nrcRepOrigin j) (nrcRepDirection j) := by
  decide +kernel

def nrcRep (j : Fin 44) : NormalChartLine := nrcChart _ _ (nrcRep_reduced j)

def nrcOriginCode (i : Fin 21585) : Nat := NrcOrbitData.origin i.val
def nrcDirectionCode (i : Fin 21585) : Nat := NrcOrbitData.direction i.val

def nrcSlot (q : Fin 169) (r : Fin 128) : Fin 21585 :=
  Fin.ofNat 21585 (128 * q.val + r.val)

theorem nrc_each_slot {P : Fin 21585 → Prop}
    (h : ∀ (q : Fin 169) (r : Fin 128), P (nrcSlot q r)) (i : Fin 21585) : P i := by
  let q : Fin 169 := ⟨i.val / 128, by have := i.isLt; omega⟩
  let r : Fin 128 := ⟨i.val % 128, Nat.mod_lt _ (by decide)⟩
  have he : nrcSlot q r = i := by
    apply Fin.ext
    change (128 * (i.val / 128) + i.val % 128) % 21585 = i.val
    rw [Nat.div_add_mod, Nat.mod_eq_of_lt i.isLt]
  exact he ▸ h q r

private theorem nrcNode_reduced : ∀ i : Fin 21585,
    Reduced (nrcOriginCode i) (nrcDirectionCode i) := by
  apply nrc_each_slot
  intro q
  fin_cases q <;> decide +kernel

def nrcNode (i : Fin 21585) : NormalChartLine := nrcChart _ _ (nrcNode_reduced i)

theorem nrcNode_origin (i : Fin 21585) : (nrcNode i).origin = decode (nrcOriginCode i) := rfl
theorem nrcNode_direction (i : Fin 21585) : (nrcNode i).direction = decode (nrcDirectionCode i) := rfl

end TruthMines.FanSubfieldObstruction.NrcOrbitTable
