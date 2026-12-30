module

public import TruthMines.Results.FrobergIntegralFlags.Propagation

@[expose] public section

/-!
# Finite plans for three equal-degree families

The lists are triples (prefix length, degree, upper bound on the quotient
dimension). Lean verifies the coverage and all coefficient arithmetic.
-/

namespace TruthMines.Results.FrobergIntegralFlags

open TruthMines.Core.Algebra.ArtinianMinorEngine

private def coveredB (n d : ℕ) (T : List Test) (j p : ℕ) : Bool :=
  ((List.range (j + 1)).all fun i => decide (0 ≤ frobergUntruncatedCoeff n d p i)) &&
  ((List.range (j + 1)).any fun i => decide (frobergUntruncatedCoeff n d (p + 1) i ≤ 0)) &&
  decide ((⟨p, j, (frobergUntruncatedCoeff n d p j).toNat⟩ : Test) ∈ T) &&
  T.any (fun t => decide (t.r ≤ p + 1 ∧ t.j ≤ j ∧ t.bound = 0))

private theorem coveredB_sound {n d j p : ℕ} {T : List Test} (h : coveredB n d T j p) :
    Covered n d T j p := by
  simpa only [coveredB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, Nat.lt_succ_iff, decide_eq_true_eq, and_assoc, Covered] using h

private def planB (n d : ℕ) (T : List Test) : Bool :=
  ((List.range (cutoff n d + 1)).all fun j =>
    decide (j < d) || T.any fun t => t.j == j && coveredB n d T j t.r) &&
  coveredB n d T (cutoff n d) n

private theorem planB_sound {n d : ℕ} {T : List Test} (h : planB n d T) :
    Plan n d T := by
  rw [planB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun j hj hj' => ?_, coveredB_sound h.2⟩
  have hc := h.1 j (List.mem_range.mpr (Nat.lt_succ_of_le hj'))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at hc
  obtain ⟨t, _, _, ht⟩ := hc.resolve_left (not_lt.mpr hj)
  exact ⟨t.r, coveredB_sound ht⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem sextics_plan : Plan 5 6 sextics :=
  planB_sound (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem septics_plan : Plan 5 7 septics :=
  planB_sound (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem quintics_plan : Plan 6 5 quintics :=
  planB_sound (by decide +kernel)

end TruthMines.Results.FrobergIntegralFlags
