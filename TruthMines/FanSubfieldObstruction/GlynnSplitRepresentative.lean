import TruthMines.FanSubfieldObstruction.GlynnSplitIdentities
import TruthMines.FanSubfieldObstruction.GlynnPackedPencil

namespace TruthMines.FanSubfieldObstruction.GlynnSplitRepresentative

open GlynnBoundary

set_option maxRecDepth 100000

def certificate : SplitRowCertificate (mixed line.origin) (mixed line.direction) :=
  splitOfPacked line.origin line.direction A B Q P undo l r origin_eq direction_eq left_eq right_eq
    inverse_eq (by decide +kernel)

/-- Every nonrational parameter of this admissible line gives an arc with
trivial Chowdhury left kernel, over any field extension of the base field. -/
theorem exclusion {L : Type*} [Field L] (φ : F9 →+* L) (t : L) (ht : ∀ s, t ≠ φ s) :
    TruthMines.ArcMatrixKernelRigidity.IsArc (glynnLift φ (line.eval φ t)) ∧
      ¬ DeficientGlynnHeight φ (line.eval φ t) :=
  ⟨(line.arc_iff φ t ht).mpr admissible, exclude_line line certificate φ t ht⟩

end TruthMines.FanSubfieldObstruction.GlynnSplitRepresentative
