module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Rat.Defs
public import TruthMines.Core.Combinatorics.DifferencePacking

/-!
# Difference Triangle Sets and Higher-Order Staircase Code Memory: Definitions

Core extremal predicates and Higher-Order Staircase Code (HOSC) memory ratios built on top of
`TruthMines.DifferencePacking` (`TruthMines/Core/DifferencePacking.lean`).

Following Shehadeh, Kschischang, Sukmadji, and Kingsford (*IEEE Trans. Inf. Theory* **71**(4):
2517–2538, 2025, `arXiv:2312.13415`, Equations (19)–(20) and Section VI-E2) and Shehadeh,
Kingsford, and Kschischang (*J. Combin. Des.* **34**(1):37–50, 2026, `arXiv:2502.19517`):
- `dtsMaxScope A` is the maximum ruler length `max_{0 ≤ r < n} a_{r, k}` of an `(n, k)`-ruler
  family `A : Fin n → NormalizedRuler k`.
- `IsOptimalScopeDTS A` asserts that `A` is a valid `(n, k)`-DTS achieving the minimum possible
  scope among all `(n, k)`-DTSs.
- `IsSimultaneousOptimalDTS A` asserts that `A` is a valid `(n, k)`-DTS simultaneously minimizing
  both `dtsMaxScope` and `dtsSumOfLengths` over all `(n, k)`-DTSs.
- `hoscEncodingMemoryRatio baseGolombScope A` is the exact rational HOSC encoding memory ratio
  `(∑_{r=0}^{L-1} a_{r, M}) / (m(1, M) · L²)` comparing Equation (19) at block multiplicity `L = n`
  against the `L = 1` generalized staircase code baseline of optimal `(1, M)`-Golomb scope
  `m(1, M)` at fixed block sidelength `S`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open TruthMines.DifferencePacking

namespace TruthMines.DifferenceTriangleSets

/-- Maximum ruler top mark `max_{r} (A r).scope` of an `(n, k)`-ruler family (`0` when `n = 0`). -/
def dtsMaxScope {n k : Nat} (A : Fin n → NormalizedRuler k) : Nat :=
  Finset.univ.sup (fun r : Fin n => (A r).scope)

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

/-- `A` is a minimum-scope (optimal) `(n, k)`-Difference Triangle Set. -/
def IsOptimalScopeDTS {n k : Nat} (A : Fin n → NormalizedRuler k) : Prop :=
  IsDifferenceTriangleSet A ∧
    ∀ B : Fin n → NormalizedRuler k, IsDifferenceTriangleSet B → dtsMaxScope A ≤ dtsMaxScope B

/-- `A` is an `(n, k)`-Difference Triangle Set that simultaneously minimizes both the maximum
ruler length (`dtsMaxScope`) and the sum of ruler lengths (`dtsSumOfLengths`) among all
`(n, k)`-DTSs. -/
def IsSimultaneousOptimalDTS {n k : Nat} (A : Fin n → NormalizedRuler k) : Prop :=
  IsOptimalScopeDTS A ∧
    ∀ B : Fin n → NormalizedRuler k, IsDifferenceTriangleSet B →
      dtsSumOfLengths A ≤ dtsSumOfLengths B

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

/-- Exact rational Higher-Order Staircase Code (HOSC) encoding memory ratio
`(∑_{r=0}^{n-1} (A r).scope) / (baseGolombScope * n^2)` at fixed sidelength `S`
(Shehadeh et al., *IEEE Trans. Inf. Theory* 2025, Eq. (19) and Section VI-E2), where
`baseGolombScope = m(1, k)` (`6` for `k = 3`, `11` for `k = 4`). -/
def hoscEncodingMemoryRatio {n k : Nat} (baseGolombScope : Nat)
    (A : Fin n → NormalizedRuler k) : Rat :=
  (dtsSumOfLengths A : Rat) / ((baseGolombScope : Rat) * (n : Rat) ^ 2)

end TruthMines.DifferenceTriangleSets
