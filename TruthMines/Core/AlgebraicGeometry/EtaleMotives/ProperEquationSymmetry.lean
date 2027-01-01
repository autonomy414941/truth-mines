/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.DivisorAssociativity
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Symmetry of the local intersection index of two principal equations
The first Koszul homologies are genuinely isomorphic by interchanging the
two coordinates in the common module of syzygies. No depth hypothesis is
made on the quotient rings. -/

@[expose] public section
open Function Module LinearMap
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
noncomputable section
variable {R : Type*} [CommRing R]
abbrev modEqn (a : R) := R ⧸ (Ideal.span {a} : Ideal R)

/-- One common syzygy module for both iterated principal intersections. -/
def pairEquations (a b : R) : Submodule R (R × R) :=
  ((b • LinearMap.fst R R R) - (a • LinearMap.snd R R R)).ker

theorem pairEquations_spec {a b : R} (z : pairEquations a b) : b * z.val.1 = a * z.val.2 :=
  sub_eq_zero.mp z.property

def pairEquations_flip (a b : R) : pairEquations a b ≃ₗ[R] pairEquations b a where
  toFun z := ⟨z.val.swap,sub_eq_zero.mpr (pairEquations_spec z).symm⟩
  invFun z := ⟨z.val.swap,sub_eq_zero.mpr (pairEquations_spec z).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pairEquationsFirst (a b : R) : pairEquations a b →ₗ[R] scalarKernel b (modEqn a) :=
  (((Ideal.span {a} : Ideal R).mkQ.comp (LinearMap.fst R R R)).comp (pairEquations a b).subtype).codRestrict _
    (fun z ↦ by
      change b • (Ideal.Quotient.mk _ z.val.1) = 0
      change Ideal.Quotient.mk _ (b * z.val.1) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [pairEquations_spec z]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

theorem pairEquationsFirst_surj (a b : R) : Function.Surjective (pairEquationsFirst a b) := by
  intro x
  obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective x.val
  have h : Ideal.Quotient.mk (Ideal.span {a}) (b*v) = 0 := by
    change b • (Ideal.Quotient.mk _ v) = 0
    rw [hv]; exact x.property
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  refine ⟨⟨(v,t),sub_eq_zero.mpr ht⟩,Subtype.ext hv⟩

def pairEquationsSecond (a b : R) : pairEquations a b →ₗ[R] scalarKernel a (modEqn b) :=
  (pairEquationsFirst b a).comp (pairEquations_flip a b).toLinearMap

theorem pairEquations_kernel_eq [IsDomain R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    (pairEquationsFirst a b).ker = (pairEquationsSecond a b).ker := by
  ext z
  change pairEquationsFirst a b z = 0 ↔ pairEquationsSecond a b z = 0
  rw [Subtype.ext_iff,Subtype.ext_iff]
  change Ideal.Quotient.mk (Ideal.span {a}) z.val.1 = 0 ↔ Ideal.Quotient.mk (Ideal.span {b}) z.val.2 = 0
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  obtain ⟨⟨x,y⟩,h⟩ := z
  change b*x - a*y = 0 at h
  change a ∣ x ↔ b ∣ y
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨w,mul_left_cancel₀ ha ?_⟩
    rw [← mul_left_comm]
    exact (sub_eq_zero.mp h).symm
  · rintro ⟨w,rfl⟩
    refine ⟨w,mul_left_cancel₀ hb ?_⟩
    rw [← mul_left_comm]
    exact sub_eq_zero.mp h

def iteratedEquationKernelSwap [IsDomain R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    scalarKernel b (modEqn a) ≃ₗ[R] scalarKernel a (modEqn b) :=
  ((pairEquationsFirst a b).quotKerEquivOfSurjective (pairEquationsFirst_surj a b)).symm ≪≫ₗ
    (Submodule.quotEquivOfEq _ _ (pairEquations_kernel_eq ha hb)) ≪≫ₗ
    (pairEquationsSecond a b).quotKerEquivOfSurjective ((pairEquationsFirst_surj b a).comp (pairEquations_flip a b).surjective)
theorem scalarRange_modEqn (a b : R) :
    (b • (LinearMap.id : modEqn a →ₗ[R] modEqn a)).range =
      Submodule.map (Ideal.span {a} : Ideal R).mkQ (Ideal.span {b} : Ideal R) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨b*t,Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)),rfl⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hv
    exact ⟨Ideal.Quotient.mk _ t,rfl⟩

def iteratedEquationQuotient (a b : R) :
    scalarQuotient b (modEqn a) ≃ₗ[R] R ⧸ ((Ideal.span {a} : Ideal R) ⊔ (Ideal.span {b} : Ideal R)) :=
  (Submodule.quotEquivOfEq _ _ (scalarRange_modEqn a b)) ≪≫ₗ
    Submodule.quotientQuotientEquivQuotientSup (Ideal.span {a}) (Ideal.span {b})

def iteratedEquationQuotientSwap (a b : R) :
    scalarQuotient b (modEqn a) ≃ₗ[R] scalarQuotient a (modEqn b) :=
  iteratedEquationQuotient a b ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (sup_comm _ _) ≪≫ₗ (iteratedEquationQuotient b a).symm

/-- The signed length of an iterated intersection of two nonzero
principal equations is symmetric, without requiring a Cohen–Macaulay ring
or assuming either induced multiplication on the first quotient injective. -/
theorem iteratedEquationIndex_swap [IsDomain R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    localEquationIndex b (modEqn a) = localEquationIndex a (modEqn b) := by
  unfold localEquationIndex
  rw [(iteratedEquationKernelSwap ha hb).length_eq,(iteratedEquationQuotientSwap a b).length_eq]

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives

open Function LinearMap Module
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
noncomputable section
universe u v
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]

/-- Order indices on a quotient algebra use its true scalar action; in
particular the kernel term is not discarded for nonregular parameters. -/
theorem localEquationIndex_algebraMap_surjective (h : Surjective (algebraMap R S)) (b : R) :
    localEquationIndex b S = localEquationIndex (algebraMap R S b) S := by
  let f := b • (LinearMap.id : S →ₗ[R] S)
  let g := algebraMap R S b • (LinearMap.id : S →ₗ[S] S)
  have he : f = g.restrictScalars R := by
    ext x
    exact Algebra.smul_def b x
  have hr : f.range = g.range.restrictScalars R := by rw [he,LinearMap.range_restrictScalars]
  have hk : f.ker = g.ker.restrictScalars R := by rw [he,LinearMap.ker_restrictScalars]
  have hc : length R (S ⧸ f.range) = length S (S ⧸ g.range) := calc
    _ = length R (S ⧸ g.range.restrictScalars R) := (Submodule.quotEquivOfEq _ _ hr).length_eq
    _ = length R (S ⧸ g.range) := (Submodule.Quotient.restrictScalarsEquiv R g.range).length_eq
    _ = _ := Module.length_eq_of_surjective h
  have ha : length R f.ker = length S g.ker := calc
    _ = length R (g.ker.restrictScalars R) := (LinearEquiv.ofEq _ _ hk).length_eq
    _ = length R g.ker := rfl
    _ = _ := Module.length_eq_of_surjective h
  change ((length R (S ⧸ f.range)).toNat : ℤ) - (length R f.ker).toNat =
    ((length S (S ⧸ g.range)).toNat : ℤ) - (length S g.ker).toNat
  rw [hc,ha]
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
