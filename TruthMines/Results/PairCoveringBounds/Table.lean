module

public import TruthMines.Results.PairCoveringBounds.Numerical

/-!
# Lower bounds for ordinary coverings through strength eight

Each row starts with a pair bound and follows the Schönheim recurrence
as long as it improves the archived lower bound. See the README for the
external comparison. Only the new bounds enter the proof.
-/

@[expose] public section

namespace TruthMines.Results.PairCoveringBounds

private def validRow (r : ℕ × ℕ × List ℕ) : Bool :=
  let (v, k, xs) := r
  decide (2 ≤ k ∧ k ≤ v) &&
    (List.range xs.length).all (fun i => (xs[i]?).getD 0 == liftedBound v k i)

set_option maxHeartbeats 2000000

private theorem table_valid : boundTable.all validRow = true := by decide +kernel

theorem table_size : boundTable.length = 75 ∧
    (boundTable.map fun r => r.2.2.length).sum = 355 ∧
    (boundTable.map fun r => (r.1, r.2.1)).Nodup := by decide +kernel

theorem table_lower {v k : ℕ} {xs : List ℕ} (h : (v, k, xs) ∈ boundTable)
    (i : ℕ) (hi : i < xs.length) :
    xs[i] ≤ coveringNumber (v + i) (k + i) (2 + i) := by
  have H := List.all_eq_true.mp table_valid _ h
  simp only [validRow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at H
  have he : xs[i] = liftedBound v k i := by simpa [hi] using H.2 i hi
  rw [he]
  exact liftedBound_le H.1.1 H.1.2 i

end TruthMines.Results.PairCoveringBounds
