/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.ClassicalCumulants

/-! # Scalar multilinearity of classical joint cumulants -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset IncidenceAlgebra
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability
variable {β A : Type*} [Fintype β] [DecidableEq β] [CommRing A] [Algebra ℂ A]

theorem classicalMomentPart_scale (φ : A→ₗ[ℂ] ℂ) (x : β→A) (a : β→ℂ)
    (Q : Finpartition (univ : Finset β)) :
    classicalMomentPart φ (fun b=>a b • x b) Q = (∏ b,a b)*classicalMomentPart φ x Q := by
  classical
  have h (B : Finset β) : φ (∏ b∈B,a b • x b)=(∏ b∈B,a b)*φ (∏ b∈B,x b) := by
    simp_rw [Algebra.smul_def]
    rw [prod_mul_distrib,← map_prod,← Algebra.smul_def,map_smul,smul_eq_mul]
  unfold classicalMomentPart
  simp_rw [h]
  rw [prod_mul_distrib]
  congr 1
  have he : Q.parts.biUnion id=univ := by
    ext b
    simp only [mem_biUnion,mem_univ,iff_true]
    exact ⟨Q.part b,Q.part_mem.mpr (mem_univ _),Q.mem_part (mem_univ _)⟩
  calc
    _ = ∏ b∈Q.parts.biUnion id,a b := by
      symm
      rw [prod_biUnion]
      · rfl
      · intro B hB C hC hne
        rw [Function.onFun,Finset.disjoint_left]
        intro x hx hy
        exact hne (Q.eq_of_mem_parts hB hC hx hy)
    _ = _ := congrArg (fun s : Finset β=>∏ b∈s,a b) he

theorem classicalCumulant_scale (φ : A→ₗ[ℂ] ℂ) (x : β→A) (a : β→ℂ) :
    classicalCumulant φ (fun b=>a b • x b) univ = (∏ b,a b)*classicalCumulant φ x univ := by
  unfold classicalCumulant
  simp_rw [classicalMomentPart_scale]
  rw [mul_sum]
  apply sum_congr rfl
  intro Q _
  ring

end TruthMines.Core.Probability.FreeProbability
