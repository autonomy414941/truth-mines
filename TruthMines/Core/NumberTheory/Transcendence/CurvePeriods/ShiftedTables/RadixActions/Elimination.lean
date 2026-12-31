module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Matrix.Mul

/-!
# Elimination with a prescribed field of coefficients

Select independent columns and eliminate all other columns against them.
The resulting square system is invertible over the ambient field, fixes the
selected coordinates and annihilates the remaining ones.
-/

public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

open Module

variable {ι : Type} [Fintype ι]
variable {L V : Type*} [Field L]
  [AddCommGroup V] [Module L V]

private theorem elementary [DecidableEq ι] (s : Finset ι) (A : Matrix ι ι L)
    (hr : ∀ i ∈ s, A.row i = Pi.single i 1)
    (hc : ∀ j ∉ s, ∀ i, A i j = (Pi.single j 1 : ι → L) i) :
    LinearIndependent L A.row := by
  refine Fintype.linearIndependent_iff.mpr fun b hb => ?_
  have h (j : ι) : ∑ i, b i * A i j = 0 := by
    simpa [Finset.sum_apply, Matrix.row_apply] using congrFun hb j
  have hoff (j : ι) (hj : j ∉ s) : b j = 0 := by
    simpa [hc j hj, Pi.single_apply] using h j
  intro j
  have hcol : ∀ i, b i * A i j = b i * (Pi.single j 1 : ι → L) i := by
    intro i
    by_cases hi : i ∈ s
    · have he := congrFun (hr i hi) j
      simp only [Matrix.row_apply] at he
      simp [he, Pi.single_apply, eq_comm]
    · simp [hoff i hi]
  simpa [hcol, Pi.single_apply] using h j

/-- Elimination over `F` acting on vectors in an ambient `L`-space. -/
theorem elimination (F : Type*) [Field F] [Algebra F L] [Module F V] [IsScalarTower F L V]
    (v : ι → V) :
    ∃ (s : Finset ι) (A : Matrix ι ι L),
      s.card = finrank F (Submodule.span F (Set.range v)) ∧ LinearIndependent L A.row ∧
      (∀ i j, A i j ∈ Set.range (algebraMap F L)) ∧
      (∀ i ∈ s, ∀ z, A.mulVec z i = z i) ∧ (∀ i ∉ s, ∑ j, A i j • v j = 0) := by
  classical
  obtain ⟨κ, e, he, hs, hli⟩ := exists_linearIndependent' F v
  let _ := Fintype.ofInjective e he
  let s := Finset.univ.image e
  have hmem (i : ι) : v i ∈ Submodule.span F (Set.range (v ∘ e)) :=
    hs.symm ▸ Submodule.subset_span (Set.mem_range_self i)
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun F).mp (hmem i)
  let a := fun i : ι => if i ∈ s then Pi.single i (1 : F)
    else Pi.single i 1 - ∑ k, c i k • Pi.single (e k) 1
  let A : Matrix ι ι L := Matrix.of fun i j => algebraMap F L (a i j)
  have hr (i : ι) (hi : i ∈ s) : A.row i = Pi.single i 1 := by
    ext j
    simp [A, a, hi, Pi.single_apply]
  have hcol (j : ι) (hj : j ∉ s) (i : ι) : A i j = (Pi.single j 1 : ι → L) i := by
    have hne (k : κ) : j ≠ e k := by
      rintro rfl
      exact hj (Finset.mem_image_of_mem e (Finset.mem_univ _))
    by_cases hi : i ∈ s <;>
      simp [A, a, hi, Pi.single_apply, Finset.sum_apply, hne, eq_comm]
  refine ⟨s, A, ?_, elementary s A hr hcol, fun i j => ⟨a i j, rfl⟩, ?_, ?_⟩
  · rw [← hs, finrank_span_eq_card hli]
    exact (Finset.card_image_of_injective _ he).trans Finset.card_univ
  · intro i hi z
    rw [Matrix.mulVec_apply, hr i hi, single_dotProduct, one_mul]
  · intro i hi
    let f := Fintype.linearCombination F v
    have hf (j : ι) : f (Pi.single j 1) = v j := by
      simp [f, Fintype.linearCombination_apply, Pi.single_apply, ite_smul]
    have hz : f (a i) = 0 := by
      simp only [a, ite_eq_right hi, map_sub, map_sum, map_smul, hf]
      exact sub_eq_zero.mpr (hc i).symm
    simpa only [A, Matrix.of_apply, IsScalarTower.algebraMap_smul, f,
      Fintype.linearCombination_apply] using hz

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
