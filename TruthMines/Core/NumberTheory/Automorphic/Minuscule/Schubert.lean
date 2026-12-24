/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.Echelon
public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.RootCount

/-!
# Schubert cells for the minuscule residue Grassmannian

The nonpivot rows index the uniformizer directions. A cell has one
independent residue value for each free positive-root position. This
description uses actual subspaces, not enumerated orbit labels.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Minuscule

open scoped BigOperators

noncomputable section

variable {k : Type*} [Field k] {n : ℕ}

/-- The normalized column of a Schubert cell, aligned with the fixed coordinate
flag and indexed by a genuine pivot. -/
def chartColumn (I : Finset (Fin n)) (c : minusculeFreePositions I → k)
    (j : (Iᶜ : Finset (Fin n))) (i : Fin n) : k :=
  if h : (i,j.val) ∈ minusculeFreePositions I then c ⟨(i,j.val),h⟩
  else if i = j.val then 1 else 0

theorem chartColumn_at_pivot (I : Finset (Fin n)) (c : minusculeFreePositions I → k)
    (i j : (Iᶜ : Finset (Fin n))) :
    chartColumn I c j i.val = if i = j then 1 else 0 := by
  have hi : i.val ∉ I := Finset.mem_compl.mp i.property
  have h : (i.val,j.val) ∉ minusculeFreePositions I := by
    simp [minusculeFreePositions,positiveRootPairs,hi]
  rw [chartColumn, dite_eq_right h]
  have he : i.val = j.val ↔ i = j := ⟨Subtype.ext,congrArg Subtype.val⟩
  simp only [he]

theorem chartColumn_above (I : Finset (Fin n)) (c : minusculeFreePositions I → k)
    (j : (Iᶜ : Finset (Fin n))) (i : Fin n) (hi : j.val < i) : chartColumn I c j i = 0 := by
  have h : (i,j.val) ∉ minusculeFreePositions I :=
    by simp [minusculeFreePositions,positiveRootPairs,not_lt_of_ge hi.le]
  rw [chartColumn,dite_eq_right h,ite_eq_right (ne_of_gt hi)]

/-- Synthesize a vector from the pivot column coordinates. -/
def chartSynthesis (I : Finset (Fin n)) (c : minusculeFreePositions I → k) :
    ((Iᶜ : Finset (Fin n)) → k) →ₗ[k] (Fin n → k) where
  toFun a := ∑ j, a j • chartColumn I c j
  map_add' a b := by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.smul_sum,smul_smul]

theorem chartSynthesis_at_pivot (I : Finset (Fin n)) (c : minusculeFreePositions I → k)
    (a : (Iᶜ : Finset (Fin n)) → k) (i : (Iᶜ : Finset (Fin n))) :
    chartSynthesis I c a i.val = a i := by
  change (∑ j, a j • chartColumn I c j) i.val = _
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,chartColumn_at_pivot,mul_ite]

private theorem chartSynthesis_above (I : Finset (Fin n)) (c : minusculeFreePositions I → k)
    (a : (Iᶜ : Finset (Fin n)) → k) (j : (Iᶜ : Finset (Fin n)))
    (ha : ∀ z, j < z → a z = 0) (i : Fin n) (hi : j.val < i) :
    chartSynthesis I c a i = 0 := by
  change (∑ z, a z • chartColumn I c z) i = 0
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro z _
  rcases le_or_gt z j with h | h
  · rw [chartColumn_above I c z i ((show z.val ≤ j.val from h).trans_lt hi),mul_zero]
  · rw [ha z h,zero_mul]

/-- The actual residue subspace of the displayed Schubert cell. -/
def chartSubspace (I : Finset (Fin n)) (c : minusculeFreePositions I → k) :
    Submodule k (Fin n → k) :=
  (chartSynthesis I c).range

theorem pivotIndices_chartSubspace (I : Finset (Fin n)) (c : minusculeFreePositions I → k) :
    pivotIndices (chartSubspace I c) = Iᶜ := by
  classical
  ext j
  constructor
  · intro hp
    obtain ⟨x,hx,hTop⟩ := mem_pivotIndices.mp hp
    obtain ⟨a,ha⟩ := x.property
    have hne : a ≠ 0 := by
      intro h0
      rw [← ha,h0,map_zero] at hx
      simp at hx
    obtain ⟨m,hm,hAbove⟩ := exists_last_nonzero_coordinate a hne
    have hm0 : (x : Fin n → k) m.val ≠ 0 := by
      rw [← ha, chartSynthesis_at_pivot]
      exact hm
    have hmle : m.val ≤ j := le_of_not_gt fun h => hm0 (hTop _ h)
    have hjle : j ≤ m.val := le_of_not_gt fun h => by
      have hz := chartSynthesis_above I c a m hAbove j h
      rw [ha,hx] at hz
      exact one_ne_zero hz
    have heq : m.val = j := le_antisymm hmle hjle
    simpa [heq] using m.property
  · intro hj
    let j' : (Iᶜ : Finset (Fin n)) := ⟨j,hj⟩
    let a : (Iᶜ : Finset (Fin n)) → k := fun i => if i = j' then 1 else 0
    let x : chartSubspace I c := ⟨chartSynthesis I c a, ⟨a,rfl⟩⟩
    refine mem_pivotIndices.mpr ⟨x, ?_, ?_⟩
    · change chartSynthesis I c a j'.val = 1
      simp [chartSynthesis_at_pivot,a]
    · intro i hi
      exact chartSynthesis_above I c a j' (fun z hz => by simp [a,ne_of_gt hz]) i hi

end

end TruthMines.Core.NumberTheory.Automorphic.Minuscule
