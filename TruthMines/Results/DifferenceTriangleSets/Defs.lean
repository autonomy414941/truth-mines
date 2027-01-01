module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Rat.Defs
public import TruthMines.Core.Combinatorics.DifferencePacking
public import TruthMines.Results.DifferenceTriangleSets.Statement

/-!
# Difference Triangle Sets: Auxiliary Definitions and Basic Lemmas

Helper lemmas for `dtsMaxScope` and `IsOptimalScopeDTS` together with layer-sum definitions
(`rulerLayerSum`, `dtsLayerSum`) used by the lower-bound and Wild–Kotzig composition proofs.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open TruthMines.Core.Combinatorics.DifferencePacking

namespace TruthMines.Results.DifferenceTriangleSets

theorem scope_le_dtsMaxScope {n k : Nat} (A : Fin n → NormalizedRuler k) (r : Fin n) :
    (A r).scope ≤ dtsMaxScope A :=
  Finset.le_sup (f := fun s : Fin n => (A s).scope) (Finset.mem_univ r)

theorem dtsMaxScope_le_iff {n k M : Nat} (A : Fin n → NormalizedRuler k) :
    dtsMaxScope A ≤ M ↔ ∀ r : Fin n, (A r).scope ≤ M := by
  unfold dtsMaxScope
  exact Finset.sup_le_iff.trans ⟨fun h r => h r (Finset.mem_univ r), fun h r _ => h r⟩

theorem isBoundedScopeDTS_iff_dtsMaxScope_le {n k M : Nat} (A : Fin n → NormalizedRuler k) :
    IsBoundedScopeDTS M A ↔ IsDifferenceTriangleSet A ∧ dtsMaxScope A ≤ M := by
  unfold IsBoundedScopeDTS
  rw [dtsMaxScope_le_iff]

/-- Every perfect `(n, k)`-DTS achieves the minimum possible scope `n * (k * (k + 1) / 2)` among
all `(n, k)`-DTSs (`IsOptimalScopeDTS`), with exact equality `dtsMaxScope A = dtsDifferenceCount n k`
whenever `n ≥ 1` or `k = 0`. -/
theorem isOptimalScopeDTS_of_isPerfectDTS {n k : Nat} {A : Fin n → NormalizedRuler k}
    (hperf : IsPerfectDTS A) : IsOptimalScopeDTS A := by
  refine ⟨hperf.1, ?_⟩
  intro B hB
  have hA : dtsMaxScope A ≤ dtsDifferenceCount n k := (dtsMaxScope_le_iff A).2 hperf.2
  have hBb : IsBoundedScopeDTS (dtsMaxScope B) B := ⟨hB, fun r => scope_le_dtsMaxScope B r⟩
  have hlow : dtsDifferenceCount n k ≤ dtsMaxScope B := dtsDifferenceCount_le_maxScope hBb
  exact Nat.le_trans hA hlow

/-- Sum of layer-`t` differences `∑_{i : Fin (k + 1 - t)} (r.marks (i + t) - r.marks i)` on a single
normalized ruler `r : NormalizedRuler k` (for `t ≤ k`). -/
def rulerLayerSum {k : Nat} (r : NormalizedRuler k) (t : Nat) (ht : t ≤ k) : Nat :=
  ∑ i : Fin (k + 1 - t),
    (r.marks ⟨i.1 + t, by omega⟩ - r.marks ⟨i.1, by omega⟩)

/-- Total layer-`t` difference sum `D_t(A)` across all `n` rulers of `A`. -/
def dtsLayerSum {n k : Nat} (A : Fin n → NormalizedRuler k) (t : Nat) (ht : t ≤ k) : Nat :=
  ∑ r : Fin n, rulerLayerSum (A r) t ht

end TruthMines.Results.DifferenceTriangleSets
