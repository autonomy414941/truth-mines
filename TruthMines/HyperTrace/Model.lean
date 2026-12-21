module

public import TruthMines.MatrixTrace.Unbiased

/-!
# Independent slice deletion with one mask per axis

The decoder receives just the resulting nested lists. The sampled indices
and any dimensions hidden by an earlier empty list are not revealed.
-/

@[expose] public section

namespace TruthMines.HyperTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace AverageTrace MatrixTrace
open scoped ComplexConjugate

variable {p : Parameter} {d n m k : ℕ}

/-- A zero-dimensional array is one bit. Higher-dimensional arrays
are lists of parallel slices. -/
def Tensor : ℕ → Type
  | 0 => Sym
  | d+1 => List (Tensor d)

instance (d : ℕ) : Inhabited (Tensor d) := by
  cases d
  · exact ⟨(0 : Sym)⟩
  · exact ⟨[]⟩

def Full (n : ℕ) : (d : ℕ) → Tensor d → Prop
  | 0, _ => True
  | d+1, U => List.length U = n ∧ ∀ x : Tensor d, List.Mem x U → Full n d x

/-- An ordered index list on each axis. -/
def Axes : ℕ → Type
  | 0 => Unit
  | d+1 => List ℕ × Axes d

def whole (n : ℕ) : (d : ℕ) → Axes d
  | 0 => ()
  | d+1 => (List.range n, whole n d)

def short (n : ℕ) : (d : ℕ) → Axes d → Prop
  | 0, _ => True
  | d+1, (I,J) => I.length ≤ n ∧ short n d J

/-- The same inner mask J is used for every outer slice. All lookups
in a sample from a full tensor are inside the corresponding list. -/
def restrict : (d : ℕ) → Axes d → Tensor d → Tensor d
  | 0, _, x => x
  | d+1, (I,J), U => (I.map (entry (U : List (Tensor d)))).map (restrict d J)

/-- Independent deletions on the ordered index lists. -/
def masks (p : Parameter) : (d : ℕ) → Axes d → Experiment (Axes d)
  | 0, _ => Experiment.point ()
  | d+1, (I,J) => joint (trace p I) (masks p d J)

def slices (p : Parameter) (n d : ℕ) (U : Tensor d) : Experiment (Tensor d) :=
  push (masks p d (whole n d)) fun I => restrict d I U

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

end TruthMines.HyperTrace
