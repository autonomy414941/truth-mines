module

public import TruthMines.Results.FanSubfieldObstruction.GlynnSplitIdentities
public import TruthMines.Results.FanSubfieldObstruction.GlynnPackedPencil

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.GlynnSplitRepresentative

open GlynnBoundary

private theorem check_lr_nonzero :
    allRange 0 77 (fun j =>
      (GlynnSplitData.left j % 9 != 0) || (GlynnSplitData.right j % 9 != 0)) = true := rfl

theorem lr_nonzero (j : Fin 77) : l j ≠ 0 ∨ r j ≠ 0 := by
  have hj := allRange_sound check_lr_nonzero j.val j.isLt
  simp only [Nat.zero_add, Bool.or_eq_true, bne_iff_ne, ne_eq] at hj
  rcases hj with hl | hr
  · left; intro hz
    have h0 : f9OfNat (GlynnSplitData.left j.val % 9) = f9OfNat 0 := by
      simpa [l, coeff, fin9ToF9_eq_f9OfNat, f9OfNat_zero] using hz
    rw [f9OfNat_eq_iff, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))] at h0
    exact hl h0
  · right; intro hz
    have h0 : f9OfNat (GlynnSplitData.right j.val % 9) = f9OfNat 0 := by
      simpa [r, coeff, fin9ToF9_eq_f9OfNat, f9OfNat_zero] using hz
    rw [f9OfNat_eq_iff, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))] at h0
    exact hr h0

def certificate : SplitRowCertificate (mixed line.origin) (mixed line.direction) :=
  splitOfPacked line.origin line.direction A B Q P undo l r origin_eq direction_eq left_eq right_eq
    inverse_eq lr_nonzero

/-- Every nonrational parameter of this admissible line gives an arc with
trivial Chowdhury left kernel, over any field extension of the base field. -/
theorem exclusion {L : Type*} [Field L] (φ : F9 →+* L) (t : L) (ht : ∀ s, t ≠ φ s) :
    TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs.IsArc (glynnLift φ (line.eval φ t)) ∧
      ¬ DeficientGlynnHeight φ (line.eval φ t) :=
  ⟨(line.arc_iff φ t ht).mpr admissible, exclude_line line certificate φ t ht⟩

end TruthMines.FanSubfieldObstruction.GlynnSplitRepresentative
