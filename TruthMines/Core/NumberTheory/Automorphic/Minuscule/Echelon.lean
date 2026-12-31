/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.CoordinateEchelon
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

/-- A nonzero finite coordinate vector has a greatest nonzero coordinate. -/
theorem exists_last_nonzero_coordinate {ι k : Type*} [Fintype ι] [LinearOrder ι] [Zero k]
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

/-- An index is a pivot when some vector has its top nonzero coordinate there.
Take Core’s echelon coordinate set in the reversed order. -/
def pivotIndices (W : Submodule k (Fin n → k)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter
    (fun j => j ∈ TruthMines.Core.LinearAlgebra.Echelon.poles (OrderDual.toDual : Fin n → (Fin n)ᵒᵈ) W.subtype)

/-- Pivot membership before normalizing the pivot coordinate to one. -/
theorem mem_pivotIndices_iff_poles {W : Submodule k (Fin n → k)} {j : Fin n} :
    j ∈ pivotIndices W ↔ j ∈ TruthMines.Core.LinearAlgebra.Echelon.poles (OrderDual.toDual : Fin n → (Fin n)ᵒᵈ)
      W.subtype := by
  classical
  simp [pivotIndices]

theorem mem_pivotIndices {W : Submodule k (Fin n → k)} {j : Fin n} :
    j ∈ pivotIndices W ↔
      ∃ x : W, (x : Fin n → k) j = 1 ∧ ∀ i, j < i → (x : Fin n → k) i = 0 := by
  rw [mem_pivotIndices_iff_poles]
  change (∃ x : W, (x : Fin n → k) j ≠ 0 ∧ ∀ i, j < i → (x : Fin n → k) i = 0) ↔ _
  constructor
  · rintro ⟨x,hx,ht⟩
    refine ⟨((x : Fin n → k) j)⁻¹ • x, ?_, ?_⟩
    · change ((x : Fin n → k) j)⁻¹ * (x : Fin n → k) j = 1
      exact inv_mul_cancel₀ hx
    · intro i hi
      change ((x : Fin n → k) j)⁻¹ * (x : Fin n → k) i = 0
      rw [ht i hi,mul_zero]
  · rintro ⟨x,hx,ht⟩
    exact ⟨x, hx ▸ one_ne_zero, ht⟩

private theorem last_nonzero_mem_pivots {W : Submodule k (Fin n → k)} (x : W)
    (j : Fin n) (hj : (x : Fin n → k) j ≠ 0)
    (hx : ∀ i, j < i → (x : Fin n → k) i = 0) : j ∈ pivotIndices W :=
  mem_pivotIndices_iff_poles.mpr ⟨x,hj,hx⟩

/-- The shared echelon projection, read on the finite pivot index set. -/
def restrictToPivots (W : Submodule k (Fin n → k)) : W →ₗ[k] ((pivotIndices W) → k) where
  toFun w j := (w : Fin n → k) j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Instantiate Core's coordinate echelon theorem with the reversed coordinate
order; the underlying vector-space projection is not reproved. -/
theorem restrictToPivots_bijective (W : Submodule k (Fin n → k)) :
    Function.Bijective (restrictToPivots W) := by
  have h := TruthMines.Core.LinearAlgebra.Echelon.bijective
    (key := (OrderDual.toDual : Fin n → (Fin n)ᵒᵈ)) (f := W.subtype)
    (fun _ _ hij => hij) Subtype.val_injective
  constructor
  · intro x y hxy
    apply h.injective
    funext j
    exact congrFun hxy ⟨j.val,mem_pivotIndices_iff_poles.mpr j.property⟩
  · intro a
    obtain ⟨x,hx⟩ := h.surjective (fun j => a ⟨j.val,mem_pivotIndices_iff_poles.mpr j.property⟩)
    exact ⟨x,funext fun j => congrFun hx ⟨j.val,mem_pivotIndices_iff_poles.mp j.property⟩⟩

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
  obtain ⟨m,hm,hmTop⟩ := exists_last_nonzero_coordinate (x : Fin n → k) hx
  let m' : pivotIndices W := ⟨m,last_nonzero_mem_pivots x m hm hmTop⟩
  have hmj : m' = j := by
    by_contra hh
    exact hm (by simpa [hh] using normalizedPivotColumn_at W j m')
  have heq : m = j.val := congrArg Subtype.val hmj
  exact hne (hmTop i (by simpa [heq] using hi))

end

end TruthMines.Core.NumberTheory.Automorphic.Minuscule
