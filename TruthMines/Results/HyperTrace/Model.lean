module

public import TruthMines.Results.HyperTrace.Statement
public import TruthMines.Results.MatrixTrace.Unbiased

/-!
# Independent slice deletion with one mask per axis

The decoder receives just the resulting nested lists. The sampled indices
and any dimensions hidden by an earlier empty list are not revealed.
-/

@[expose] public section

namespace TruthMines.Results.HyperTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real MatrixTrace
open scoped ComplexConjugate

variable {p : Parameter} {d n m k : ℕ}

def short (n : ℕ) : (d : ℕ) → Axes d → Prop
  | 0, _ => True
  | d+1, (I,J) => I.length ≤ n ∧ short n d J

lemma whole_short (n d : ℕ) : short n d (whole n d) := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨List.length_range.le,ih⟩

lemma masks_short {I J : Axes d} (hi : short n d I) (hj : 0 < (masks p d I).mass J) :
    short n d J := by
  induction d with
  | zero => trivial
  | succ d ih =>
    obtain ⟨I,U⟩ := I
    obtain ⟨J,V⟩ := J
    change 0 < (joint (trace p I) (masks p d U)).mass (J,V) at hj
    rw [mass_joint] at hj
    rcases mul_pos_iff.mp hj with hh | hh
    · exact ⟨(trace_le hh.1).trans hi.1,ih hi.2 hh.2⟩
    exact (hh.1.not_ge ((trace p I).mass_nonneg J)).elim

lemma restrict_whole {U : Tensor d} (h : Full n d U) :
    restrict d (whole n d) U = U := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change List (Tensor d) at U
    change U.length = n ∧ ∀ x ∈ U, Full n d x at h
    change ((List.range n).map (entry U)).map (restrict d (whole n d)) = U
    rw [show (List.range n).map (entry U) = U by rw [← h.1]; exact entry_range U]
    conv_rhs => rw [← List.map_id U]
    exact List.map_congr_left fun x hx => ih (h.2 x hx)

end

end TruthMines.Results.HyperTrace
