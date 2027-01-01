module

public import TruthMines.Core.LinearAlgebra.ArcMatrix
public import Mathlib.Data.Matrix.Mul

/-!
# Pairing one-element extensions with a left kernel vector

A column indexed by a set `S` is supported on its one-element extensions.
This reindexes the pairing with that column over the complement of `S`.
-/

@[expose] public section

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

open Finset Matrix TruthMines.Core.LinearAlgebra.ArcMatrix
open scoped BigOperators Matrix

/-- A sum supported on the rows extending `S` is a sum over the new index. -/
theorem sum_rows_insert {m b : ℕ} {A : Type*} [AddCommMonoid A]
    (S : Finset (Fin m)) (hs : S.card + 1 = b)
    (f : Row m b → A) (g : Fin m → A)
    (hzero : ∀ C, ¬ S ⊆ C.val → f C = 0)
    (hinsert : ∀ i (hi : i ∉ S),
      f ⟨insert i S, (card_insert_of_notMem hi).trans hs⟩ = g i) :
    ∑ C, f C = ∑ i ∈ Sᶜ, g i := by
  classical
  let T := univ.filter (fun C : Row m b ↦ S ⊆ C.val)
  have hT : ∑ C, f C = ∑ C ∈ T, f C := by
    symm
    apply sum_subset (filter_subset _ _)
    intro C hC hn
    exact hzero C (fun h ↦ hn (mem_filter.mpr ⟨hC, h⟩))
  rw [hT]
  symm
  let extend (i : Fin m) (hi : i ∈ Sᶜ) : Row m b :=
    ⟨insert i S, (card_insert_of_notMem (mem_compl.mp hi)).trans hs⟩
  apply sum_bij extend
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, subset_insert _ _⟩
  · intro i hi j hj hij
    have heq : insert i S = insert j S := congrArg Subtype.val hij
    have himem : i ∈ insert j S := heq ▸ mem_insert_self i S
    exact (mem_insert.mp himem).resolve_right (mem_compl.mp hi)
  · intro C hC
    obtain ⟨i, hi, heq⟩ := exists_eq_insert_iff.mpr
      ⟨(mem_filter.mp hC).2, hs.trans C.property.symm⟩
    exact ⟨i, mem_compl.mpr hi, Subtype.ext heq⟩
  · exact fun i hi ↦ (hinsert i (mem_compl.mp hi)).symm

/-- A nonzero entry of a left kernel vector excludes the corresponding coordinate
unit from the column space. -/
theorem unit_not_mem_of_annihilates {I J F : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [Field F] (M : Matrix I J F) (w : I → F)
    (hker : ∀ d, ∑ C, w C * M C d = 0) {C₀ : I} (hn : w C₀ ≠ 0) :
    Pi.single C₀ 1 ∉ Set.range M.mulVec := by
  rintro ⟨x, hx⟩
  have hw : w ᵥ* M = 0 := funext hker
  apply hn
  calc
    w C₀ = w ⬝ᵥ Pi.single C₀ 1 := (dotProduct_single_one w C₀).symm
    _ = w ⬝ᵥ M *ᵥ x := by rw [hx]
    _ = 0 := by rw [dotProduct_mulVec, hw, zero_dotProduct]

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
