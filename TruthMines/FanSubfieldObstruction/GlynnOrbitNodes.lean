import TruthMines.FanSubfieldObstruction.GlynnOrbitData
import TruthMines.FanSubfieldObstruction.GlynnOrbitRepresentatives

namespace TruthMines.FanSubfieldObstruction.GlynnOrbitTable

def originCode (i : Fin 19272) := GlynnOrbitData.origin i.val
def directionCode (i : Fin 19272) := GlynnOrbitData.direction i.val

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def slot (q : Fin 151) (r : Fin 128) : Fin 19272 :=
  Fin.ofNat 19272 (128*q.val+r.val)

theorem each_slot {P : Fin 19272 → Prop} (h : ∀ q r, P (slot q r)) (i : Fin 19272) : P i := by
  let q : Fin 151 := ⟨i.val / 128, by have := i.isLt; omega⟩
  let r : Fin 128 := ⟨i.val % 128, Nat.mod_lt _ (by decide)⟩
  have he : slot q r = i := by
    apply Fin.ext
    change (128*(i.val / 128) + i.val % 128) % 19272 = i.val
    rw [Nat.div_add_mod, Nat.mod_eq_of_lt i.isLt]
  exact he ▸ h q r

private theorem node_reduced : ∀ i, Reduced (originCode i) (directionCode i) := by
  apply each_slot
  intro q
  fin_cases q <;> decide +kernel

def node (i : Fin 19272) : GlynnChartLine := chart _ _ (node_reduced i)

theorem node_origin (i : Fin 19272) : (node i).origin = decode (originCode i) := rfl
theorem node_direction (i : Fin 19272) : (node i).direction = decode (directionCode i) := rfl

end TruthMines.FanSubfieldObstruction.GlynnOrbitTable
