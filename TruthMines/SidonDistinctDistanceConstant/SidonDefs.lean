module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Positive Sidon Sets and the Distinct Distance Constant

A subset `S ⊆ ℕ` of positive integers is a **Sidon set** (or **`B₂`-sequence**, Sidon 1932;
Mian and Chowla 1944; Erdős and Turán 1941; Guy *Unsolved Problems in Number Theory* Problem E28)
if all pairwise sums `a + b` with `a ≤ b` (`a, b ∈ S`) are distinct, equivalently all positive
differences `b - a` (`a < b`, `a, b ∈ S`) are distinct.

The **Distinct Distance Constant** (`distinctDistanceConstant`, also written `DDC` or `S(B₂)` in
Finch *Mathematical Constants* §2.20, Taylor and Yovanof 2000, and Riblet and Schehr 2026) is the
supremum of the reciprocal sum `∑_{s ∈ S} 1 / s` over all positive Sidon sets `S ⊆ ℕ⁺`.

This module defines `IsPositiveSidonSet`, `IsPositiveSidonFinset`, `sidonReciprocalSum`, and
`distinctDistanceConstant`, proves the exact equivalence between pairwise-sum injectivity and
positive-difference injectivity, and establishes translation invariance for positive tail shifts.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.SidonDistinctDistanceConstant

/-- A subset `S ⊆ ℕ` is a **positive Sidon set** (`B₂`-sequence) if every element is at least `1`
and ordered pairwise sums `a + b` (`a ≤ b`) uniquely determine `(a, b)`. -/
def IsPositiveSidonSet (S : Set ℕ) : Prop :=
  (∀ s ∈ S, 1 ≤ s) ∧
  ∀ ⦃a b c d : ℕ⦄, a ∈ S → b ∈ S → c ∈ S → d ∈ S →
    a ≤ b → c ≤ d → a + b = c + d → a = c ∧ b = d

/-- Finite-set specialization of `IsPositiveSidonSet`. -/
def IsPositiveSidonFinset (F : Finset ℕ) : Prop :=
  IsPositiveSidonSet (F : Set ℕ)

/-- Reciprocal sum `∑'_{s ∈ S} 1 / s` of a subset `S ⊆ ℕ`. -/
noncomputable def sidonReciprocalSum (S : Set ℕ) : ℝ :=
  ∑' s : S, (1 : ℝ) / (s.1 : ℝ)

/-- Finite reciprocal sum `∑_{s ∈ F} 1 / s` of a `Finset ℕ`. -/
noncomputable def finsetReciprocalSum (F : Finset ℕ) : ℝ :=
  ∑ s ∈ F, (1 : ℝ) / (s : ℝ)

/-- The **Distinct Distance Constant** (`DDC` / `S(B₂)`): the supremum of `∑'_{s ∈ S} 1 / s`
over all positive Sidon sets `S ⊆ ℕ⁺`. -/
noncomputable def distinctDistanceConstant : ℝ :=
  sSup { x : ℝ | ∃ S : Set ℕ, IsPositiveSidonSet S ∧ x = sidonReciprocalSum S }

theorem isPositiveSidonSet_subset {S T : Set ℕ} (hT : IsPositiveSidonSet T) (hST : S ⊆ T) :
    IsPositiveSidonSet S := by
  refine ⟨fun s hs => hT.1 s (hST hs), ?_⟩
  intro a b c d ha hb hc hd hab hcd hsum
  exact hT.2 (hST ha) (hST hb) (hST hc) (hST hd) hab hcd hsum

theorem isPositiveSidonFinset_subset {E F : Finset ℕ}
    (hF : IsPositiveSidonFinset F) (hEF : E ⊆ F) :
    IsPositiveSidonFinset E :=
  isPositiveSidonSet_subset hF (Finset.coe_subset.mpr hEF)

/-- In any positive Sidon set, strict positive differences `b - a` (`a < b`) uniquely determine
both endpoints `a` and `b`. -/
theorem diff_inj_of_isPositiveSidonSet {S : Set ℕ} (hS : IsPositiveSidonSet S)
    {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a < b) (hcd : c < d) (hdiff : b - a = d - c) :
    a = c ∧ b = d := by
  have hcross : b + c = d + a := by omega
  rcases le_or_gt b c with hbc | hcb
  · rcases le_or_gt d a with hda | had
    · have heq := hS.2 hb hc hd ha hbc hda hcross
      omega
    · have hcross' : b + c = a + d := by omega
      have heq := hS.2 hb hc ha hd hbc (le_of_lt had) hcross'
      omega
  · rcases le_or_gt d a with hda | had
    · have hcross' : c + b = d + a := by omega
      have heq := hS.2 hc hb hd ha (le_of_lt hcb) hda hcross'
      omega
    · have hcross' : c + b = a + d := by omega
      have heq := hS.2 hc hb ha hd (le_of_lt hcb) (le_of_lt had) hcross'
      omega

/-- A subset `S ⊆ ℕ` of positive integers is a Sidon set if and only if all strict positive
differences `b - a` (`a < b`) are distinct. -/
theorem isPositiveSidonSet_iff_diff_inj (S : Set ℕ) :
    IsPositiveSidonSet S ↔
      (∀ s ∈ S, 1 ≤ s) ∧
      ∀ ⦃a b c d : ℕ⦄, a ∈ S → b ∈ S → c ∈ S → d ∈ S →
        a < b → c < d → b - a = d - c → a = c ∧ b = d := by
  constructor
  · intro hS
    refine ⟨hS.1, ?_⟩
    intro a b c d ha hb hc hd hab hcd hdiff
    exact diff_inj_of_isPositiveSidonSet hS ha hb hc hd hab hcd hdiff
  · rintro ⟨hpos, hdiff⟩
    refine ⟨hpos, ?_⟩
    intro a b c d ha hb hc hd hab hcd hsum
    rcases lt_trichotomy a c with hac | rfl | hca
    · have hdb : d < b := by omega
      have hsub : c - a = b - d := by omega
      have heq := hdiff ha hc hd hb hac hdb hsub
      omega
    · omega
    · have hbd : b < d := by omega
      have hsub : a - c = d - b := by omega
      have heq := hdiff hc ha hb hd hca hbd hsub
      omega

/-- Shifting a finite Sidon set whose elements all exceed `offset` down by `offset` produces a
positive Sidon `Finset` of the same cardinality. -/
theorem isPositiveSidonFinset_shift {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    (offset : ℕ) (hgt : ∀ x ∈ F, offset < x) :
    IsPositiveSidonFinset (F.image (fun x => x - offset)) ∧
      (F.image (fun x => x - offset)).card = F.card := by
  have hinj : Set.InjOn (fun x => x - offset) (F : Set ℕ) := by
    intro x hx y hy hxy
    dsimp only at hxy
    have hx' : offset < x := hgt x hx
    have hy' : offset < y := hgt y hy
    omega
  refine ⟨(isPositiveSidonSet_iff_diff_inj _).mpr ⟨?_, ?_⟩, Finset.card_image_of_injOn hinj⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨x, hx, rfl⟩
    have hx' : offset < x := hgt x hx
    omega
  · intro a b c d ha hb hc hd hab hcd hsub
    rcases Finset.mem_image.mp ha with ⟨xa, hxa, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨xb, hxb, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨xc, hxc, rfl⟩
    rcases Finset.mem_image.mp hd with ⟨xd, hxd, rfl⟩
    have hxa' : offset < xa := hgt xa hxa
    have hxb' : offset < xb := hgt xb hxb
    have hxc' : offset < xc := hgt xc hxc
    have hxd' : offset < xd := hgt xd hxd
    have hab' : xa < xb := by omega
    have hcd' : xc < xd := by omega
    have hsub' : xb - xa = xd - xc := by omega
    have heq := diff_inj_of_isPositiveSidonSet hF hxa hxb hxc hxd hab' hcd' hsub'
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

end TruthMines.SidonDistinctDistanceConstant
