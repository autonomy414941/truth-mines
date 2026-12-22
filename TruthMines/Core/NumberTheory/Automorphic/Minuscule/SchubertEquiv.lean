/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.Schubert

/-!
# Genuine Schubert charts for residue subspaces

Every subspace is recovered from its uniquely normalized pivot columns.
The chart parameter set has no validity predicates or multiplicity, so the
number of points in a fixed chart is the full power of the residue size.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Minuscule

open scoped BigOperators

noncomputable section

variable {k : Type*} [Field k] {n : ℕ}

theorem mem_freePositions {I : Finset (Fin n)} {p : Fin n × Fin n} :
    p ∈ minusculeFreePositions I ↔ p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∉ I := by
  simp [minusculeFreePositions,positiveRootPairs]

/-- Extract precisely the independent entries of the normalized honest
columns of a residue subspace. -/
def normalizedFreeEntries (W : Submodule k (Fin n → k)) :
    minusculeFreePositions (pivotIndices W)ᶜ → k := fun p =>
  let j : pivotIndices W := ⟨p.val.2, by
    have h := (mem_freePositions.mp p.property).2.2
    simpa using h⟩
  (normalizedPivotColumn W j : Fin n → k) p.val.1

theorem chartColumn_normalizedFreeEntries (W : Submodule k (Fin n → k))
    (j : ((pivotIndices W)ᶜᶜ : Finset (Fin n))) :
    chartColumn (pivotIndices W)ᶜ (normalizedFreeEntries W) j =
      (normalizedPivotColumn W ⟨j.val,by simpa only [compl_compl] using j.property⟩ : Fin n → k) := by
  let j' : pivotIndices W := ⟨j.val,by simpa only [compl_compl] using j.property⟩
  funext i
  change chartColumn (pivotIndices W)ᶜ (normalizedFreeEntries W) j i =
    (normalizedPivotColumn W j' : Fin n → k) i
  by_cases h : (i,j.val) ∈ minusculeFreePositions (pivotIndices W)ᶜ
  · rw [chartColumn,dite_eq_left h]
    rfl
  · rw [chartColumn,dite_eq_right h]
    by_cases hi : i ∈ pivotIndices W
    · let i' : pivotIndices W := ⟨i,hi⟩
      have he : i = j.val ↔ i' = j' :=
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      by_cases hh : i = j.val
      · rw [ite_eq_left hh]
        simpa only [ite_eq_left (he.mp hh)] using (normalizedPivotColumn_at W j' i').symm
      · rw [ite_eq_right hh]
        simpa only [ite_eq_right (mt he.mpr hh)] using (normalizedPivotColumn_at W j' i').symm
    · have hn : i ≠ j.val := fun e => hi (e ▸ j'.property)
      have hh : j.val < i := lt_of_le_of_ne (le_of_not_gt (fun hij => h
        (mem_freePositions.mpr ⟨hij, Finset.mem_compl.mpr hi, fun hc => Finset.mem_compl.mp hc j'.property⟩))) hn.symm
      rw [ite_eq_right hn, normalizedPivotColumn_above W j' i hh]

/-- The normalized columns recover the original subspace exactly. -/
theorem chartSubspace_normalizedFreeEntries (W : Submodule k (Fin n → k)) :
    chartSubspace (pivotIndices W)ᶜ (normalizedFreeEntries W) = W := by
  let I := (pivotIndices W)ᶜ
  let C := chartSubspace I (normalizedFreeEntries W)
  have hLe : C ≤ W := by
    rintro y ⟨a,rfl⟩
    change (∑ j, a j • chartColumn I (normalizedFreeEntries W) j) ∈ W
    apply W.sum_mem
    intro j _
    apply W.smul_mem
    rw [chartColumn_normalizedFreeEntries W j]
    exact Subtype.property _
  refine le_antisymm hLe ?_
  intro x hx
  let a : (Iᶜ : Finset (Fin n)) → k := fun i => x i.val
  let y := chartSynthesis I (normalizedFreeEntries W) a
  have hy : y ∈ W := hLe ⟨a,rfl⟩
  refine ⟨a,?_⟩
  have hp : restrictToPivots W ⟨y,hy⟩ = restrictToPivots W ⟨x,hx⟩ := by
    funext i
    let j : (Iᶜ : Finset (Fin n)) := ⟨i.val,by simpa only [I,compl_compl] using i.property⟩
    change chartSynthesis I (normalizedFreeEntries W) a j.val = a j
    exact chartSynthesis_at_pivot I (normalizedFreeEntries W) a j
  exact congrArg Subtype.val ((restrictToPivots_bijective W).injective hp)

private theorem chartColumn_mem (I : Finset (Fin n)) (c : minusculeFreePositions I → k)
    (j : (Iᶜ : Finset (Fin n))) : chartColumn I c j ∈ chartSubspace I c := by
  let a : (Iᶜ : Finset (Fin n)) → k := fun i => if i = j then 1 else 0
  refine ⟨a,?_⟩
  change (∑ i, (if i=j then 1 else 0) • chartColumn I c i) = _
  simp

private theorem eq_chartEntries_of_subspace_eq (I : Finset (Fin n))
    (c d : minusculeFreePositions I → k) (h : chartSubspace I c = chartSubspace I d) : c = d := by
  funext p
  let j : (Iᶜ : Finset (Fin n)) :=
    ⟨p.val.2, Finset.mem_compl.mpr (mem_freePositions.mp p.property).2.2⟩
  let W := chartSubspace I c
  let x : W := ⟨chartColumn I c j, chartColumn_mem I c j⟩
  let y : W := ⟨chartColumn I d j, by
    change chartColumn I d j ∈ chartSubspace I c
    rw [h]
    exact chartColumn_mem I d j⟩
  have hxy : restrictToPivots W x = restrictToPivots W y := by
    funext i
    let i' : (Iᶜ : Finset (Fin n)) := ⟨i.val, by
      have hi := i.property
      simpa [W,pivotIndices_chartSubspace] using hi⟩
    change chartColumn I c j i'.val = chartColumn I d j i'.val
    rw [chartColumn_at_pivot,chartColumn_at_pivot]
  have hcols := congrArg (fun z : W => (z : Fin n → k) p.val.1)
    ((restrictToPivots_bijective W).injective hxy)
  change chartColumn I c j p.val.1 = chartColumn I d j p.val.1 at hcols
  have hp : (p.val.1,j.val) ∈ minusculeFreePositions I := by exact p.property
  rw [chartColumn,chartColumn,dite_eq_left hp,dite_eq_left hp] at hcols
  exact hcols

/-- The disjoint union of the full residue coordinate cells, equivalent to
the actual Grassmannian with varying rank. -/
theorem schubertChart_bijective (k : Type*) [Field k] (n : ℕ) :
    Function.Bijective (fun z : Σ I : Finset (Fin n), minusculeFreePositions I → k =>
      chartSubspace z.1 z.2) := by
  constructor
  · rintro ⟨I,c⟩ ⟨J,d⟩ h
    change chartSubspace I c = chartSubspace J d at h
    have heq := congrArg pivotIndices h
    simp only [pivotIndices_chartSubspace] at heq
    have hIJ : I = J := compl_injective heq
    subst J
    rw [eq_chartEntries_of_subspace_eq I c d h]
  · intro W
    exact ⟨⟨(pivotIndices W)ᶜ,normalizedFreeEntries W⟩, chartSubspace_normalizedFreeEntries W⟩

/-- The actual Schubert cells as a single equivalence. -/
def schubertChartsEquiv (k : Type*) [Field k] (n : ℕ) :
    (Σ I : Finset (Fin n), minusculeFreePositions I → k) ≃ Submodule k (Fin n → k) :=
  Equiv.ofBijective _ (schubertChart_bijective k n)

end

end TruthMines.Core.NumberTheory.Automorphic.Minuscule
