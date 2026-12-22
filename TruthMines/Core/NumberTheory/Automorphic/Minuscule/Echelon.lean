/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Max

/-!
# Coordinate charts for minuscule residue subspaces

Use the largest nonzero coordinate as pivot. The map from a subspace to its
pivot coordinates is a linear equivalence. This direction of the echelon
convention gives upper triangular representatives in the ambient local group.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Minuscule

open scoped BigOperators

noncomputable section

private theorem exists_last_nonzero {ι k : Type*} [Fintype ι] [LinearOrder ι] [Zero k]
    (x : ι → k) (hx : x ≠ 0) : ∃ j, x j ≠ 0 ∧ ∀ i, j < i → x i = 0 := by
  classical
  let s : Finset ι := Finset.univ.filter fun i => x i ≠ 0
  have hs : s.Nonempty := by
    by_contra h
    apply hx
    funext i
    change x i = 0
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let j := s.max' hs
  have hj := s.max'_mem hs
  refine ⟨j, (Finset.mem_filter.mp hj).2, fun i hij => ?_⟩
  by_contra h
  have hi : i ∈ s := by simp [s,h]
  exact (not_lt_of_ge (s.le_max' i hi)) hij

variable {k : Type*} [Field k] {n : ℕ}

/-- An index is a pivot when some vector has top nonzero coordinate there.
The scaling to one is built into the finite index set. -/
def pivotIndices (W : Submodule k (Fin n → k)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j =>
    ∃ x : W, (x : Fin n → k) j = 1 ∧ ∀ i, j < i → (x : Fin n → k) i = 0

theorem mem_pivotIndices {W : Submodule k (Fin n → k)} {j : Fin n} :
    j ∈ pivotIndices W ↔
      ∃ x : W, (x : Fin n → k) j = 1 ∧ ∀ i, j < i → (x : Fin n → k) i = 0 := by
  classical
  simp [pivotIndices]

private theorem last_nonzero_mem_pivots {W : Submodule k (Fin n → k)} (x : W)
    (j : Fin n) (hj : (x : Fin n → k) j ≠ 0)
    (hx : ∀ i, j < i → (x : Fin n → k) i = 0) : j ∈ pivotIndices W := by
  refine mem_pivotIndices.mpr ⟨((x : Fin n → k) j)⁻¹ • x, ?_, ?_⟩
  · change ((x : Fin n → k) j)⁻¹ * (x : Fin n → k) j = 1
    exact inv_mul_cancel₀ hj
  · intro i hi
    change ((x : Fin n → k) j)⁻¹ * (x : Fin n → k) i = 0
    rw [hx i hi,mul_zero]

/-- The restriction to the columns of the reduced echelon chart. -/
def restrictToPivots (W : Submodule k (Fin n → k)) : W →ₗ[k] ((pivotIndices W) → k) where
  toFun w j := (w : Fin n → k) j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem restrictToPivots_injective (W : Submodule k (Fin n → k)) :
    Function.Injective (restrictToPivots W) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w h
  by_contra hw
  have hw' : (w : Fin n → k) ≠ 0 := fun h0 => hw (Subtype.ext h0)
  obtain ⟨j,hj,higher⟩ := exists_last_nonzero (w : Fin n → k) hw'
  let p : pivotIndices W := ⟨j,last_nonzero_mem_pivots w j hj higher⟩
  exact hj (congrFun h p)

private def pivotWitness (W : Submodule k (Fin n → k)) (j : pivotIndices W) : W :=
  (mem_pivotIndices.mp j.property).choose

private theorem pivotWitness_at (W : Submodule k (Fin n → k)) (j : pivotIndices W) :
    (pivotWitness W j : Fin n → k) j.val = 1 :=
  (mem_pivotIndices.mp j.property).choose_spec.1

private theorem pivotWitness_above (W : Submodule k (Fin n → k)) (j : pivotIndices W)
    (i : Fin n) (hi : j.val < i) : (pivotWitness W j : Fin n → k) i = 0 :=
  (mem_pivotIndices.mp j.property).choose_spec.2 _ hi

private def pivotSynthesis (W : Submodule k (Fin n → k)) :
    ((pivotIndices W) → k) →ₗ[k] W where
  toFun x := ∑ j, x j • pivotWitness W j
  map_add' x y := by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, smul_smul]

private theorem pivotSynthesis_injective (W : Submodule k (Fin n → k)) :
    Function.Injective (pivotSynthesis W) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hne
  obtain ⟨j,hj,higher⟩ := exists_last_nonzero x hne
  have hEval := congrArg (fun z : W => (z : Fin n → k) j.val) hx
  change (((∑ i, x i • pivotWitness W i : W) : Fin n → k) j.val) = 0 at hEval
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul] at hEval
  rw [Finset.sum_eq_single j _ (by simp), pivotWitness_at, mul_one] at hEval
  · exact hj hEval
  · intro i _ hij
    rcases lt_or_gt_of_ne hij with hlo | hhi
    · rw [pivotWitness_above W i j.val hlo, mul_zero]
    · rw [higher i hhi, zero_mul]

/-- Every set of pivot coordinates occurs, and determines one vector in the
subspace. The proof uses triangular independence of the pivot witnesses
and does not need a supplied echelon decomposition. -/
theorem restrictToPivots_bijective (W : Submodule k (Fin n → k)) :
    Function.Bijective (restrictToPivots W) := by
  have hf := restrictToPivots_injective W
  have hle := LinearMap.finrank_le_finrank_of_injective (pivotSynthesis_injective W)
  have hdim := le_antisymm (LinearMap.finrank_le_finrank_of_injective hf) hle
  exact ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hf⟩

/-- The column echelon pivot coordinates as a linear equivalence. -/
def pivotCoordinates (W : Submodule k (Fin n → k)) : W ≃ₗ[k] ((pivotIndices W) → k) :=
  LinearEquiv.ofBijective (restrictToPivots W) (restrictToPivots_bijective W)

/-- The normalized pivot column, a genuine vector in the subspace. -/
def normalizedPivotColumn (W : Submodule k (Fin n → k)) (j : pivotIndices W) : W :=
  (pivotCoordinates W).symm (fun i => if i = j then 1 else 0)

theorem normalizedPivotColumn_at (W : Submodule k (Fin n → k)) (j i : pivotIndices W) :
    (normalizedPivotColumn W j : Fin n → k) i.val = if i = j then 1 else 0 := by
  have h := LinearEquiv.apply_symm_apply (pivotCoordinates W) (fun i => if i = j then 1 else 0)
  exact congrFun h i

theorem normalizedPivotColumn_above (W : Submodule k (Fin n → k)) (j : pivotIndices W)
    (i : Fin n) (hi : j.val < i) : (normalizedPivotColumn W j : Fin n → k) i = 0 := by
  by_contra hne
  let x := normalizedPivotColumn W j
  have hx : (x : Fin n → k) ≠ 0 := fun h => hne (congrFun h i)
  obtain ⟨m,hm,hmTop⟩ := exists_last_nonzero (x : Fin n → k) hx
  let m' : pivotIndices W := ⟨m,last_nonzero_mem_pivots x m hm hmTop⟩
  have hmj : m' = j := by
    by_contra hh
    exact hm (by simpa [hh] using normalizedPivotColumn_at W j m')
  have heq : m = j.val := congrArg Subtype.val hmj
  exact hne (hmTop i (by simpa [heq] using hi))

end

end TruthMines.Core.NumberTheory.Automorphic.Minuscule
