/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.Cumulants
public import TruthMines.Core.Probability.FreeProbability.Refinement

/-! # Classical joint cumulants over the full partition lattice

Unlike free cumulants, the classical cumulant is the Möbius inversion
over all finite set partitions, with the product of ordinary block moments.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset IncidenceAlgebra
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability

variable {α : Type*} [DecidableEq α] {s : Finset α}

noncomputable instance partitionDecidableLE (s : Finset α) : DecidableLE (Finpartition s) :=
  Classical.decRel _
noncomputable instance partitionDecidableLT (s : Finset α) : DecidableLT (Finpartition s) :=
  Classical.decRel _

noncomputable instance partitionLocallyFiniteOrder (s : Finset α) : LocallyFiniteOrder (Finpartition s) :=
  Fintype.toLocallyFiniteOrder

variable {A : Type*} [CommRing A] [Algebra ℂ A]

def classicalMomentPart (φ : A→ₗ[ℂ] ℂ) (x : α→A) (P : Finpartition s) : ℂ :=
  ∏ B∈P.parts,φ (∏ i∈B,x i)

def classicalCumulant (φ : A→ₗ[ℂ] ℂ) (x : α→A) (s : Finset α) : ℂ :=
  ∑ Q : Finpartition s,mu ℂ Q ⊤*classicalMomentPart φ x Q

theorem mobius_sum_above_top (P : Finpartition s) :
    (∑ Q : Finpartition s,if P≤Q then mu ℂ Q ⊤ else 0)=if P=⊤ then 1 else 0 := by
  classical
  rw [← sum_filter]
  have he : (univ : Finset (Finpartition s)).filter (P≤·)=Icc P ⊤ := by
    ext Q
    simp
  rw [he]
  have h := congrArg (fun a : IncidenceAlgebra ℂ (Finpartition s)=>a P ⊤) (zeta_mul_mu (𝕜:=ℂ) (α:=Finpartition s))
  rw [mul_apply] at h
  have he' : (∑ Q∈Icc P (⊤ : Finpartition s),zeta ℂ P Q*mu ℂ Q ⊤)=∑ Q∈Icc P (⊤ : Finpartition s),mu ℂ Q ⊤ := by
    apply sum_congr rfl
    intro Q hQ
    rw [zeta_of_le (mem_Icc.mp hQ).1,one_mul]
  rw [he'] at h
  simpa only [one_apply] using h

section AssignmentExpansion
variable [Fintype α]

def partitionAssignments (Q : Finpartition (univ : Finset α)) (δ : α→Type*) :
    (∀ i : α,δ i) ≃ (∀ B : Q.parts,∀ i : B.val,δ i.val) where
  toFun x := fun B i=>x i.val
  invFun y := fun i=>y ⟨Q.part i,Q.part_mem.mpr (mem_univ _)⟩ ⟨i,Q.mem_part (mem_univ _)⟩
  left_inv _ := rfl
  right_inv y := by
    funext B i
    rcases B with ⟨B,hB⟩
    rcases i with ⟨i,hi⟩
    have he : Q.part i=B := Q.part_eq_of_mem hB hi
    subst B
    rfl

theorem classicalMomentPart_sum_family (Q : Finpartition (univ : Finset α))
    (φ : A→ₗ[ℂ] ℂ) (δ : α→Type*) [∀ i,Fintype (δ i)] (p : ∀ i,δ i→A) :
    classicalMomentPart φ (fun i=>∑ j,p i j) Q=
      ∑ x : ∀ i,δ i,classicalMomentPart φ (fun i=>p i (x i)) Q := by
  classical
  unfold classicalMomentPart
  calc
    _ = ∏ B : Q.parts,φ (∏ i : B.val,∑ j,p i.val j) := by
      rw [← prod_attach Q.parts]
      apply prod_congr rfl
      intro B _
      exact congrArg φ (prod_attach B.val (fun i=>∑ j,p i j)).symm
    _ = ∏ B : Q.parts,∑ y : ∀ i : B.val,δ i.val,φ (∏ i : B.val,p i.val (y i)) := by
      apply prod_congr rfl
      intro B _
      rw [Fintype.prod_sum,map_sum]
    _ = _ := by
      rw [Fintype.prod_sum]
      symm
      apply Fintype.sum_equiv (partitionAssignments Q δ)
      intro x
      rw [← prod_attach Q.parts]
      apply prod_congr rfl
      intro B _
      change φ (∏ i∈B.val,p i (x i)) =
        φ (∏ i : B.val,p i.val (x i.val))
      exact congrArg φ (prod_attach B.val (fun i=>p i (x i))).symm

theorem classicalCumulant_sum_family (φ : A→ₗ[ℂ] ℂ)
    (δ : α→Type*) [∀ i,Fintype (δ i)] (p : ∀ i,δ i→A) :
    classicalCumulant φ (fun i=>∑ j,p i j) univ=
      ∑ x : ∀ i,δ i,classicalCumulant φ (fun i=>p i (x i)) univ := by
  classical
  unfold classicalCumulant
  simp_rw [classicalMomentPart_sum_family,mul_sum]
  rw [sum_comm]

end AssignmentExpansion

end TruthMines.Core.Probability.FreeProbability
