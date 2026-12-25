/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.PeriodicBranchAdditivity
public import TruthMines.Core.Geometry.EtaleMotives.ProperPrincipalIntersection

/-! # Cancellation over the actual branches cut out by two equations on a surface

The branches are those of the (possibly generically nonreduced) scheme cut out
by the product, not the reduced union. No proper-intersection assumption on the
individual equations is made: they are allowed to share components. -/

@[expose] public noncomputable section
open Module CategoryTheory
open scoped Classical
namespace TruthMines.Core.Geometry.EtaleMotives.PeriodicIndex
open CurveBranch
universe u
variable {A : Type u} [CommRing A] (a b : A)
local notation "I" => (Ideal.span {a*b} : Ideal A)
local notation "B" => (A ⧸ I)
local notation "ā" => (Ideal.Quotient.mk I a)
local notation "b̄" => (Ideal.Quotient.mk I b)

theorem quotientAnnihilator : ∀ x : B, (ā*b̄) • x = 0 := by
  rw [←map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))]
  exact zero_smul _

/-- After restriction to the quotient base itself the complex is still acyclic.
The ambient equation may factor with any multiplicities. -/
theorem quotientComplex_acyclic (ha : a ∈ nonZeroDivisors A) (hb : b ∈ nonZeroDivisors A) :
    (scalarComplex ā b̄ (ModuleCat.of B B) (quotientAnnihilator a b)).Acyclic := by
  intro j
  rcases twoCases j with rfl|rfl
  · rw [HomologicalComplex.exactAt_iff' _ 1 0 1
      ((ComplexShape.down (ZMod 2)).prev_eq' (by decide : (ComplexShape.down (ZMod 2)).Rel 1 0))
      ((ComplexShape.down (ZMod 2)).next_eq' (by decide : (ComplexShape.down (ZMod 2)).Rel 0 1)),
      ShortComplex.moduleCat_exact_iff]
    exact scalarKernel_quotient (d := a) hb (by rw [mul_comm a b])
  · rw [HomologicalComplex.exactAt_iff' _ 0 1 0
      ((ComplexShape.down (ZMod 2)).prev_eq' (by decide : (ComplexShape.down (ZMod 2)).Rel 0 1))
      ((ComplexShape.down (ZMod 2)).next_eq' (by decide : (ComplexShape.down (ZMod 2)).Rel 1 0)),
      ShortComplex.moduleCat_exact_iff]
    exact scalarKernel_quotient ha rfl

variable [IsNoetherianRing A]
local instance : Fintype (minimalPrimes B) := (minimalPrimes.finite_of_isNoetherianRing B).fintype

/-- For each minimal prime, use the index of multiplication by the two equations on
the actual image of the natural map to the generic localization. -/
def quotientBranchIndex (p : minimalPrimes B) : ℤ :=
  herbrand ā b̄ (ModuleCat.of B (lattice B p))
    (branchAnnihilator ā b̄ (ModuleCat.of B B) (quotientAnnihilator a b) p)

private theorem quotientComplex_subsingleton (ha : a ∈ nonZeroDivisors A)
    (hb : b ∈ nonZeroDivisors A) (i : ZMod 2) :
    Subsingleton ((scalarComplex ā b̄ (ModuleCat.of B B) (quotientAnnihilator a b)).homology i) :=
  ModuleCat.isZero_iff_subsingleton.mp ((quotientComplex_acyclic a b ha hb i).isZero_homology)

private theorem quotientComplex_finite (ha : a ∈ nonZeroDivisors A)
    (hb : b ∈ nonZeroDivisors A) (i : ZMod 2) :
    IsFiniteLength B ((scalarComplex ā b̄ (ModuleCat.of B B) (quotientAnnihilator a b)).homology i) := by
  let := quotientComplex_subsingleton a b ha hb i
  exact length_ne_top_iff.mp (by simp)

/-- Finiteness on each branch follows from regularity of the two ambient equations;
their intersections may still have a common irreducible component. -/
theorem quotientBranch_homology_finite [Ring.KrullDimLE 1 B]
    (ha : a ∈ nonZeroDivisors A) (hb : b ∈ nonZeroDivisors A) (p : minimalPrimes B) (i : ZMod 2) :
    IsFiniteLength B ((scalarComplex ā b̄ (ModuleCat.of B (lattice B p))
      (branchAnnihilator ā b̄ (ModuleCat.of B B) (quotientAnnihilator a b) p)).homology i) :=
  (herbrand_branches ā b̄ (ModuleCat.of B B) (quotientAnnihilator a b)
    (quotientComplex_finite a b ha hb)).1 p i

theorem sum_branchIndex_zero [Ring.KrullDimLE 1 B]
    (ha : a ∈ nonZeroDivisors A) (hb : b ∈ nonZeroDivisors A) :
    ∑ p : minimalPrimes B, quotientBranchIndex a b p = 0 := by
  let K := scalarComplex ā b̄ (ModuleCat.of B B) (quotientAnnihilator a b)
  have H := (herbrand_branches ā b̄ (ModuleCat.of B B) (quotientAnnihilator a b)
    (quotientComplex_finite a b ha hb)).2
  change _ = ∑ p : minimalPrimes B, quotientBranchIndex a b p at H
  rw [← H]
  let := quotientComplex_subsingleton a b ha hb 0
  let := quotientComplex_subsingleton a b ha hb 1
  change -((↑(length B (K.homology 0)).toNat : ℤ) - ↑(length B (K.homology 1)).toNat) = 0
  simp

/-- The cancellation step of Stacks 42.6.2 on any Noetherian local surface,
even if it has nilpotents.  The product of the two equations need not cut
a reduced curve and their branches are not required to be disjoint. -/
theorem surface_branchIndex_zero [IsLocalRing A] (hd : ringKrullDim A = 2)
    (ha : a ∈ nonZeroDivisors A) (hb : b ∈ nonZeroDivisors A)
    (ht : a*b ∈ IsLocalRing.maximalIdeal A) :
    ∑ p : minimalPrimes B, quotientBranchIndex a b p = 0 := by
  have dim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    ((nonZeroDivisors A).mul_mem ha hb) ht
  have : Ring.KrullDimLE 1 B := by
    rw [Ring.krullDimLE_iff]
    apply ENat.WithBot.add_le_add_one_right_iff.mp
    change ringKrullDim B + 1 ≤ 1 + 1
    rw [dim,hd,one_add_one_eq_two]
  exact sum_branchIndex_zero a b ha hb

end TruthMines.Core.Geometry.EtaleMotives.PeriodicIndex
