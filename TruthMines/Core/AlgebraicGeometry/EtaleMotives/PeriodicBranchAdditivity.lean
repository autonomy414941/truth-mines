/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicFiniteError
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveBranchSeparation
public import Mathlib.Data.ENat.BigOperators

/-! # The scalar index is the sum of the indices of the generic branch lattices

Finite-length kernel and cokernel of the branch diagonal contribute zero.
Homology on the finite product is compared with the product of the actual
homologies by evaluating cycles coordinatewise, not by postulating generic
multiplicities. -/

@[expose] public noncomputable section
open Function CategoryTheory Module LinearMap
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicIndex
universe u v w
variable {R : Type u} [CommRing R] {ι : Type w} (N : ι → ModuleCat.{v} R)
abbrev productModule := ModuleCat.of R (∀ i, N i)
local notation "ΠN" => productModule N
variable (a b : R)
abbrev boundaries (U : ModuleCat R) := (scalarOp a U).range.comap (scalarOp b U).ker.subtype

def kernelEval (i : ι) : (scalarOp b ΠN).ker →ₗ[R] (scalarOp b (N i)).ker where
  toFun z := ⟨z.val i, congrFun z.property i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Multiplication by two scalars on a product: cycles modulo boundaries
commute with products even without a finiteness hypothesis on the index. -/
def relativeQuotientPi :
    RelativeQuotient (scalarOp a ΠN).range (scalarOp b ΠN).ker ≃ₗ[R]
      (∀ i, RelativeQuotient (scalarOp a (N i)).range (scalarOp b (N i)).ker) := by
  let F := LinearMap.pi (fun i ↦ (boundaries a b (N i)).mkQ.comp (kernelEval N b i))
  have hF : Surjective F := by
    intro v
    choose t ht using fun i ↦ (boundaries a b (N i)).mkQ_surjective (v i)
    exact ⟨⟨fun i ↦ (t i).val,funext fun i ↦ (t i).property⟩,funext ht⟩
  have hek : boundaries a b ΠN = F.ker := by
    ext z
    constructor
    · rintro ⟨t,ht⟩
      apply funext
      intro i
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨t i,congrFun ht i⟩
    · intro hz
      have hmem (i : ι) : (∃ t : N i, a • t = z.val i) :=
        (Submodule.Quotient.mk_eq_zero (boundaries a b (N i))).mp (congrFun hz i)
      choose t ht using hmem
      exact ⟨t,funext ht⟩
  exact (Submodule.quotEquivOfEq _ _ hek).trans (F.quotKerEquivOfSurjective hF)

variable (hN : ∀ i (x : N i), (a*b) • x = 0)
include hN in
theorem piAnnihilator : ∀ x : ΠN, (a*b) • x = 0 := fun x ↦ funext fun i ↦ hN i (x i)

def homologyPi (j : ZMod 2) :
    (scalarComplex a b ΠN (piAnnihilator N a b hN)).homology j ≃ₗ[R]
      (∀ i, (scalarComplex a b (N i) (hN i)).homology j) := by
  by_cases hj : j = 0
  · subst j
    exact (evenHomologyRelative a b ΠN _).toLinearEquiv.trans <|
      (relativeQuotientPi N a b).trans (LinearEquiv.piCongrRight
        fun i ↦ (evenHomologyRelative a b (N i) _).toLinearEquiv.symm)
  · have h' := (twoCases j).resolve_left hj
    subst j
    exact (oddHomologyRelative a b ΠN _).toLinearEquiv.trans <|
      (relativeQuotientPi N b a).trans (LinearEquiv.piCongrRight
        fun i ↦ (oddHomologyRelative a b (N i) _).toLinearEquiv.symm)

variable [Fintype ι]
include hN in
theorem herbrand_pi (hf : ∀ j, IsFiniteLength R
    ((scalarComplex a b ΠN (piAnnihilator N a b hN)).homology j)) :
    (∀ i j, IsFiniteLength R ((scalarComplex a b (N i) (hN i)).homology j)) ∧
      herbrand a b ΠN (piAnnihilator N a b hN) = ∑ i, herbrand a b (N i) (hN i) := by
  have h (i : ι) (j : ZMod 2) : IsFiniteLength R ((scalarComplex a b (N i) (hN i)).homology j) :=
    ((hf j).of_surjective (homologyPi N a b hN j).surjective).of_surjective
      (f := LinearMap.proj i) (Function.surjective_eval _)
  refine ⟨h,?_⟩
  unfold herbrand euler
  rw [(homologyPi N a b hN 0).length_eq,(homologyPi N a b hN 1).length_eq,
    Module.length_pi_of_fintype,Module.length_pi_of_fintype,
    ENat.toNat_sum (fun i _ ↦ length_ne_top_iff.mpr (h i 0)),
    ENat.toNat_sum (fun i _ ↦ length_ne_top_iff.mpr (h i 1))]
  push_cast
  rw [Finset.sum_neg_distrib,Finset.sum_sub_distrib]

section Branches
open CurveBranch
variable [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
local instance : Fintype (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).fintype
variable (M : ModuleCat.{u} R) [Module.Finite R M] (hM : ∀ x : M, (a*b) • x = 0)

omit [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [Module.Finite R M] in
include hM in
theorem branchAnnihilator (p : minimalPrimes R) : ∀ x : lattice M p, (a*b) • x = 0 := by
  intro x
  have surj : Surjective (component M p) := Submodule.mkQ_surjective _
  obtain ⟨m,rfl⟩ := surj x
  rw [← map_smul,hM,map_zero]

/-- The signed index on any coherent module on a (possibly nonreduced, reducible)
curve equals the sum on its actual generic branch images. Finiteness on the
source is enough, and is transferred to every homology on every branch. -/
theorem herbrand_branches (hf : ∀ j, IsFiniteLength R ((scalarComplex a b M hM).homology j)) :
    (∀ p j, IsFiniteLength R ((scalarComplex a b (ModuleCat.of R (lattice M p))
      (branchAnnihilator a b M hM p)).homology j)) ∧ herbrand a b M hM =
        ∑ p, herbrand a b (ModuleCat.of R (lattice M p)) (branchAnnihilator a b M hM p) := by
  let L (p : minimalPrimes R) := ModuleCat.of R (lattice M p)
  let B := branchAnnihilator a b M hM
  obtain ⟨fin,e⟩ := finiteError_invariance a b (M := M) (N := ModuleCat.of R (∀ p,L p))
    (diagonal (R := R) M) hM (piAnnihilator L a b B) (kernel_finite M) (cokernel_finite M) hf
  obtain ⟨h,e'⟩ := herbrand_pi L a b B fin
  exact ⟨h,e.trans e'⟩

end Branches
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicIndex
