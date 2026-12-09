import TruthMines.FanSubfieldObstruction.GlynnOrbitNodes
import TruthMines.FanSubfieldObstruction.GlynnOrbitImageData
import TruthMines.FanSubfieldObstruction.GlynnPackedField

namespace TruthMines.FanSubfieldObstruction.GlynnOrbitTable

open GlynnPacked

def fieldDigit (x j : Nat) := fin9ToF9 (digit x j)

def unpack (word : Nat) : Row 5 :=
  ((BitVec.ofNat 5 word, BitVec.ofNat 5 (word >>> 5)),
    (BitVec.ofNat 5 (word >>> 10), BitVec.ofNat 5 (word >>> 15)))

def lowImage (g : Fin 5) (n : Fin 729) : Row 5 :=
  unpack (GlynnOrbitImageData.low (729*g.val+n.val))

def highImage (g : Fin 5) (n : Fin 81) : Row 5 :=
  unpack (GlynnOrbitImageData.high (81*g.val+n.val))

/-- Generator four is the identity on the quotient coordinates. -/
def image (g : Fin 5) (n : Nat) : Row 5 :=
  add (lowImage g (Fin.ofNat 729 n)) (highImage g (Fin.ofNat 81 (n/729)))

def predecessor (i : Fin 19272) : Fin 19272 := Fin.ofNat 19272 (GlynnOrbitData.parent i.val)
def generator (i : Fin 19272) : Fin 4 := Fin.ofNat 4 (GlynnOrbitData.generator i.val)
def orbit (i : Fin 19272) : Fin 71 := Fin.ofNat 71 (GlynnOrbitData.orbit i.val)
def scalar (i : Fin 19272) (j : Nat) := fieldDigit (GlynnOrbitData.operations i.val) j

def combination (i : Fin 19272) (j : Nat) : Row 5 :=
  let p := predecessor i
  let g := (generator i).castSucc
  add (scale (scalar i j) (image g (originCode p)))
      (scale (scalar i (j+1)) (image g (directionCode p)))

/-- A root is the listed representative. All other nodes have an invertible
two-row operation on an earlier node's image in the quotient. -/
def EdgeCheck (i : Fin 19272) : Prop :=
  if predecessor i = i then
    originCode i = repOrigin (orbit i) ∧ directionCode i = repDirection (orbit i)
  else
    predecessor i < i ∧
    scalar i 0 * scalar i 3 - scalar i 1 * scalar i 2 ≠ 0 ∧
    image 4 (originCode i) = combination i 0 ∧
    image 4 (directionCode i) = combination i 2

instance (i : Fin 19272) : Decidable (EdgeCheck i) := by unfold EdgeCheck; infer_instance

end TruthMines.FanSubfieldObstruction.GlynnOrbitTable
