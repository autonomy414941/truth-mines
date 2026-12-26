/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.ClassicalCumulants
public import TruthMines.Core.Probability.FreeProbability.Kreweras
public import Mathlib.Algebra.BigOperators.Fin

/-! # Order-two classical cumulants and covariance -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset IncidenceAlgebra
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability

private abbrev TwoPart := Finpartition (univ : Finset (Fin 2))

private theorem two_top_part (i : Fin 2) : (⊤ : TwoPart).part i=univ :=
  (⊤ : TwoPart).part_eq_of_mem (by rw [top_parts_nonempty _ univ_nonempty]; simp) (mem_univ _)

private theorem two_bot_part (i : Fin 2) : (⊥ : TwoPart).part i={i} :=
  (⊥ : TwoPart).part_eq_of_mem (Finpartition.mem_bot_iff.mpr ⟨i,mem_univ _,rfl⟩) (mem_singleton_self _)

private theorem two_partition_cases (Q : TwoPart) : Q=⊥ ∨ Q=⊤ := by
  by_cases h : Q.part 0=Q.part 1
  · right
    apply partition_eq_of_part_iff
    intro a ha b hb
    fin_cases a <;> fin_cases b <;> simp only [two_top_part,eq_self] <;> first | exact iff_true_intro h | exact iff_true_intro h.symm
  · left
    have hn := Ne.symm h
    apply partition_eq_of_part_iff
    intro a ha b hb
    fin_cases a <;> fin_cases b <;> simp [two_bot_part,h,hn]

private theorem two_partition_distinct : (⊥ : TwoPart)≠⊤ := by
  intro h
  have he := congrArg (fun Q : TwoPart=>Q.part 0) h
  rw [two_bot_part,two_top_part] at he
  have hm : (1:Fin 2)∈(univ : Finset (Fin 2)) := mem_univ _
  rw [←he] at hm
  simp at hm

private theorem two_partition_univ : (univ : Finset TwoPart)={⊥,⊤} := by
  ext Q
  simp only [mem_univ,mem_insert,mem_singleton,true_iff]
  exact two_partition_cases Q

private theorem two_mobius : mu ℂ (⊥ : TwoPart) ⊤=-1 := by
  have h := mobius_sum_above_top (⊥ : TwoPart)
  simp only [bot_le,ite_true,two_partition_distinct,ite_false] at h
  rw [two_partition_univ,sum_pair two_partition_distinct,mu_self] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The order-two Möbius cumulant is ordinary bilinear covariance. -/
theorem classicalCumulant_two {A : Type*} [CommRing A] [Algebra ℂ A]
    (φ : A→ₗ[ℂ] ℂ) (x : Fin 2→A) :
    classicalCumulant φ x univ=φ (x 0*x 1)-φ (x 0)*φ (x 1) := by
  unfold classicalCumulant classicalMomentPart
  rw [two_partition_univ,sum_pair two_partition_distinct,two_mobius,mu_self,top_parts_nonempty _ univ_nonempty]
  simp [Finpartition.parts_bot,Fin.prod_univ_two]
  ring

end TruthMines.Core.Probability.FreeProbability
