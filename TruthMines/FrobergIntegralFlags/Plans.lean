import TruthMines.FrobergIntegralFlags.Propagation

/-!
# Finite plans for three equal-degree families

The lists are triples (prefix length, degree, upper bound on the quotient
dimension). Lean verifies the coverage and all coefficient arithmetic.
-/

namespace TruthMines.FrobergIntegralFlags

open TruthMines.Core.ArtinianMinorEngine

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

def sextics : List Test := [
  ⟨210, 6, 0⟩, ⟨66, 7, 0⟩, ⟨33, 8, 0⟩, ⟨20, 9, 15⟩,
  ⟨21, 9, 0⟩, ⟨14, 10, 21⟩, ⟨15, 10, 0⟩, ⟨10, 11, 105⟩,
  ⟨11, 11, 0⟩, ⟨8, 12, 168⟩, ⟨9, 12, 0⟩, ⟨7, 13, 175⟩,
  ⟨8, 13, 0⟩, ⟨6, 14, 315⟩, ⟨7, 14, 0⟩, ⟨6, 15, 111⟩,
  ⟨5, 16, 540⟩, ⟨6, 16, 0⟩, ⟨5, 17, 420⟩, ⟨5, 18, 305⟩,
  ⟨5, 19, 205⟩, ⟨5, 20, 126⟩, ⟨5, 21, 70⟩, ⟨5, 22, 35⟩,
  ⟨5, 23, 15⟩, ⟨5, 24, 5⟩, ⟨5, 25, 1⟩, ⟨5, 26, 0⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem sextics_plan : Plan 5 6 sextics :=
  planB_sound (by decide +kernel)

def septics : List Test := [
  ⟨330, 7, 0⟩, ⟨99, 8, 0⟩, ⟨47, 9, 10⟩, ⟨48, 9, 0⟩,
  ⟨28, 10, 21⟩, ⟨29, 10, 0⟩, ⟨19, 11, 35⟩, ⟨20, 11, 0⟩,
  ⟨14, 12, 56⟩, ⟨15, 12, 0⟩, ⟨11, 13, 70⟩, ⟨12, 13, 0⟩,
  ⟨9, 14, 126⟩, ⟨10, 14, 0⟩, ⟨8, 15, 56⟩, ⟨9, 15, 0⟩,
  ⟨7, 16, 155⟩, ⟨8, 16, 0⟩, ⟨6, 17, 504⟩, ⟨7, 17, 0⟩,
  ⟨6, 18, 175⟩, ⟨5, 19, 1015⟩, ⟨6, 19, 0⟩, ⟨5, 20, 826⟩,
  ⟨5, 21, 640⟩, ⟨5, 22, 470⟩, ⟨5, 23, 325⟩, ⟨5, 24, 210⟩,
  ⟨5, 25, 126⟩, ⟨5, 26, 70⟩, ⟨5, 27, 35⟩, ⟨5, 28, 15⟩,
  ⟨5, 29, 5⟩, ⟨5, 30, 1⟩, ⟨5, 31, 0⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem septics_plan : Plan 5 7 septics :=
  planB_sound (by decide +kernel)

def quintics : List Test := [
  ⟨252, 5, 0⟩, ⟨77, 6, 0⟩, ⟨37, 7, 15⟩, ⟨38, 7, 0⟩,
  ⟨22, 8, 55⟩, ⟨23, 8, 0⟩, ⟨15, 9, 112⟩, ⟨16, 9, 0⟩,
  ⟨12, 10, 45⟩, ⟨13, 10, 0⟩, ⟨10, 11, 18⟩, ⟨11, 11, 0⟩,
  ⟨8, 12, 440⟩, ⟨9, 12, 0⟩, ⟨7, 13, 735⟩, ⟨8, 13, 0⟩,
  ⟨7, 14, 260⟩, ⟨6, 15, 1246⟩, ⟨7, 15, 0⟩, ⟨6, 16, 951⟩,
  ⟨6, 17, 666⟩, ⟨6, 18, 426⟩, ⟨6, 19, 246⟩, ⟨6, 20, 126⟩,
  ⟨6, 21, 56⟩, ⟨6, 22, 21⟩, ⟨6, 23, 6⟩, ⟨6, 24, 1⟩,
  ⟨6, 25, 0⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem quintics_plan : Plan 6 5 quintics :=
  planB_sound (by decide +kernel)

end TruthMines.FrobergIntegralFlags
