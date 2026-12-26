module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi

/-!
# Complete Strong EFX (`EFX₀`) Allocations for Additive Valuations: Core Model

This module formalizes the core definitions and bundle-assignment bijection for complete
envy-free up to any item (`EFX₀`) fair division of indivisible goods under additive valuations:

- `bundleVal u S`: additive value `∑ g ∈ S, u g` of bundle `S : Finset G`.
- `IsBundleAllocation S X` and `IsCompleteAllocation X`: pairwise-disjoint `ι`-indexed bundle
  partitions of `S : Finset G` (respectively of `Finset.univ : Finset G`, matching Definitions 2.1
  and 2.2 of Neoh and Teh, *AAAI 2025*, `arXiv:2504.03951`).
- `allocOfAssign a`: canonical complete bundle allocation induced by an item-to-agent assignment
  `a : G → ι`, together with `allocOfAssign_injective`, `isCompleteAllocation_allocOfAssign`, and
  `exists_assign_of_isCompleteAllocation`.
- `IsEFX0 v X`: strong zero-tolerant EFX (`∀ i j, ∀ g ∈ X j, v_i(X_j \ {g}) ≤ v_i(X_i)`,
  explicitly allowing removal of zero-valued goods `v_i(g) = 0`, matching Plaut and Roughgarden,
  *SIAM J. Discrete Math.* 2020, Definition 2.3, and Neoh and Teh, *AAAI 2025*, `arXiv:2504.03951`,
  Definition 2.2 `EFX` / Definition 5.1 `EFX+` for additive valuations).
- `IsEFXPos v X`: positive-good EFX relaxation (`0 < v_i(g) → v_i(X_j \ {g}) ≤ v_i(X_i)`,
  removing only goods of strictly positive value to observer `i`, matching Caragiannis et al.,
  *ACM Trans. Econ. Comput.* 2019, Definition 4.5), which coincides with `IsEFX0` whenever
  `IsPosProfile v` holds (`isEFX0_iff_isEFXPos_of_isPosProfile`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.Core.GameTheory.AdditiveEFX

section CoreDefs

variable {ι G R : Type*}

/-- Additive bundle valuation `∑ g ∈ S, u g` of an item subset `S : Finset G`. -/
def bundleVal [AddCommMonoid R] (u : G → R) (S : Finset G) : R :=
  ∑ g ∈ S, u g

@[simp]
theorem bundleVal_singleton [AddCommMonoid R] (u : G → R) (g : G) :
    bundleVal u ({g} : Finset G) = u g := by
  simp [bundleVal]

theorem bundleVal_insert [DecidableEq G] [AddCommMonoid R] (u : G → R)
    {g : G} {S : Finset G} (hg : g ∉ S) :
    bundleVal u (insert g S) = u g + bundleVal u S := by
  simp [bundleVal, hg]

/-- Nonnegative valuation profile (`∀ i g, 0 ≤ v i g`). -/
def IsNonnegProfile [Zero R] [LE R] (v : ι → G → R) : Prop :=
  ∀ i g, 0 ≤ v i g

/-- Strictly positive valuation profile (`∀ i g, 0 < v i g`). -/
def IsPosProfile [Zero R] [LT R] (v : ι → G → R) : Prop :=
  ∀ i g, 0 < v i g

theorem IsPosProfile.isNonnegProfile [Zero R] [PartialOrder R]
    {v : ι → G → R} (hpos : IsPosProfile v) : IsNonnegProfile v :=
  fun i g => le_of_lt (hpos i g)

theorem bundleVal_mono [DecidableEq G] [AddCommMonoid R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] {u : G → R} (hu : ∀ g, 0 ≤ u g)
    {A B : Finset G} (hAB : A ⊆ B) :
    bundleVal u A ≤ bundleVal u B :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB (fun g _ _ => hu g)

/-- `X : ι → Finset G` partitions the item subset `S : Finset G` into pairwise-disjoint bundles. -/
def IsBundleAllocation [Fintype ι] [DecidableEq G] (S : Finset G) (X : ι → Finset G) : Prop :=
  (∀ i j : ι, i ≠ j → Disjoint (X i) (X j)) ∧ Finset.univ.biUnion X = S

/-- A complete allocation partitions `Finset.univ : Finset G` across all agents `i : ι`. -/
def IsCompleteAllocation [Fintype ι] [Fintype G] [DecidableEq G] (X : ι → Finset G) : Prop :=
  IsBundleAllocation (Finset.univ : Finset G) X

/-- Canonical complete bundle allocation induced by an item assignment `a : G → ι`. -/
def allocOfAssign [Fintype G] [DecidableEq ι] (a : G → ι) (i : ι) : Finset G :=
  Finset.univ.filter (fun g => a g = i)

@[simp]
theorem mem_allocOfAssign [Fintype G] [DecidableEq ι] (a : G → ι) (i : ι) (g : G) :
    g ∈ allocOfAssign a i ↔ a g = i := by
  simp [allocOfAssign]

theorem allocOfAssign_injective [Fintype G] [DecidableEq ι] :
    Function.Injective (allocOfAssign : (G → ι) → (ι → Finset G)) := by
  intro a₁ a₂ hEq
  funext g
  have hmem : g ∈ allocOfAssign a₁ (a₁ g) := (mem_allocOfAssign a₁ (a₁ g) g).mpr rfl
  rw [hEq, mem_allocOfAssign] at hmem
  exact hmem.symm

theorem isCompleteAllocation_allocOfAssign [Fintype ι] [Fintype G]
    [DecidableEq ι] [DecidableEq G] (a : G → ι) :
    IsCompleteAllocation (allocOfAssign a) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro g hgi hgj
    rw [mem_allocOfAssign] at hgi hgj
    exact hij (hgi.symm.trans hgj)
  · ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, mem_allocOfAssign, true_and]
    exact ⟨fun _ => trivial, fun _ => ⟨a g, rfl⟩⟩

theorem exists_assign_of_isCompleteAllocation [Fintype ι] [Fintype G]
    [DecidableEq ι] [DecidableEq G] {X : ι → Finset G} (hX : IsCompleteAllocation X) :
    ∃ a : G → ι, allocOfAssign a = X := by
  have hex : ∀ g : G, ∃ i : ι, g ∈ X i := by
    intro g
    have hmem : g ∈ Finset.univ.biUnion X := by
      rw [hX.2]
      exact Finset.mem_univ g
    rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hgi⟩
    exact ⟨i, hgi⟩
  choose a ha using hex
  refine ⟨a, ?_⟩
  funext i
  ext g
  rw [mem_allocOfAssign]
  constructor
  · rintro rfl
    exact ha g
  · intro hgi
    by_contra hne
    exact Finset.disjoint_left.mp (hX.1 (a g) i hne) (ha g) hgi

/-- **Strong Zero-Tolerant EFX (`EFX₀`, `IsEFX0`)**:
For every pair of agents `i, j` and *every* good `g ∈ X j` (including zero-valued goods
`v i g = 0`), removing `g` from `X j` eliminates `i`'s envy toward `j`. This matches Definition 2.3
of Plaut and Roughgarden (*SIAM J. Discrete Math.* 2020) and Definition 2.2 (`EFX`) of Neoh and Teh
(*AAAI 2025*, `arXiv:2504.03951`). -/
def IsEFX0 [DecidableEq G] [AddCommMonoid R] [LE R]
    (v : ι → G → R) (X : ι → Finset G) : Prop :=
  ∀ i j : ι, ∀ g ∈ X j, bundleVal (v i) ((X j).erase g) ≤ bundleVal (v i) (X i)

/-- **Positive-Good EFX (`IsEFXPos`)**:
Caragiannis et al.'s positive-good relaxation (*ACM Trans. Econ. Comput.* 2019, Definition 4.5)
requiring envy to disappear after removing any good `g ∈ X j` of strictly positive value to
observer `i` (`0 < v i g`). Unlike Neoh and Teh's Definition 5.1 (`EFX+`, which adds `g` to `X i`
and coincides with `IsEFX0` for additive valuations), `IsEFXPos` ignores zero-valued goods when `v`
has zeros, and coincides with `IsEFX0` whenever `IsPosProfile v` holds. -/
def IsEFXPos [DecidableEq G] [AddCommMonoid R] [LT R] [LE R]
    (v : ι → G → R) (X : ι → Finset G) : Prop :=
  ∀ i j : ι, ∀ g ∈ X j, 0 < v i g → bundleVal (v i) ((X j).erase g) ≤ bundleVal (v i) (X i)

theorem IsEFX0.isEFXPos [DecidableEq G] [AddCommMonoid R] [LT R] [LE R]
    {v : ι → G → R} {X : ι → Finset G} (h : IsEFX0 v X) : IsEFXPos v X :=
  fun i j g hg _ => h i j g hg

theorem isEFX0_iff_isEFXPos_of_isPosProfile [DecidableEq G] [AddCommMonoid R] [PartialOrder R]
    {v : ι → G → R} (hpos : IsPosProfile v) (X : ι → Finset G) :
    IsEFX0 v X ↔ IsEFXPos v X :=
  ⟨IsEFX0.isEFXPos, fun h i j g hg => h i j g hg (hpos i g)⟩

end CoreDefs

end TruthMines.Core.GameTheory.AdditiveEFX
