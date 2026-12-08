module

public import TruthMines.ChowdhuryArcMatrixRankSeparation.NineOrbits

/-! # Sorting the five basis labels of the nine-element frame -/

@[expose] public section

open Matrix Finset TruthMines.ArcMatrix

namespace TruthMines.ChowdhuryArcMatrixRankSeparation

private def permuteFront (π : Equiv.Perm (Fin 5)) (i : Fin 8) : Fin 8 :=
  if h : i.val < 5 then ⟨(π ⟨i.val,h⟩).val, by omega⟩ else i

private def frontPermutation (π : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 8) where
  toFun := permuteFront π
  invFun := permuteFront π.symm
  left_inv i := by
    by_cases hi : i.val < 5
    · simp [permuteFront, hi, (π _).isLt]
    · simp [permuteFront, hi]
  right_inv i := by
    by_cases hi : i.val < 5
    · simp [permuteFront, hi, (π.symm _).isLt]
    · simp [permuteFront, hi]

private def permMatrixRight {F : Type*} [Field F] (π : Equiv.Perm (Fin 5)) :
    Matrix (Fin 5) (Fin 5) F := (1 : Matrix _ _ F).submatrix id π

private theorem permMatrixRight_det {F : Type*} [Field F] (π : Equiv.Perm (Fin 5)) :
    (permMatrixRight (F := F) π).det ≠ 0 := by
  simp [permMatrixRight, Matrix.det_permute']
  exact ((Equiv.Perm.sign π).isUnit.map (Int.castRingHom F)).ne_zero

private theorem sorted_frame_change {F : Type*} [Field F] (a b : Fin 5 → F) (π : Equiv.Perm (Fin 5)) :
    systematicArc (a ∘ π) (b ∘ π) = changeRepresentatives
      ((systematicArc a b).submatrix (frontPermutation π) id) (permMatrixRight π) 1 := by
  classical
  ext i j
  simp only [changeRepresentatives, Matrix.of_apply, Pi.one_apply, one_mul, permMatrixRight,
    Matrix.mul_apply, submatrix_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, id_eq]
  by_cases hi : i.val < 5
  · simp [systematicArc, frontPermutation, permuteFront, hi, (π _).isLt, Matrix.one_apply]
  · simp [systematicArc, frontPermutation, permuteFront, hi, Function.comp_apply]

/-- Each eight-point arc has a frame in the exhaustive census, with the same rank
and a bijection preserving every coordinate-unit test. -/
theorem exists_census_frame (v : Matrix (Fin 8) (Fin 5) K9) (hv : IsArc v) :
    ∃ L ∈ nineCensus, (chowdhury (orbitFrame L) 1).rank = (chowdhury v 1).rank ∧
      ∃ σ : Equiv.Perm (Row 8 4), ∀ C, Pi.single C 1 ∈ Set.range (chowdhury (orbitFrame L) 1).mulVec ↔
        Pi.single (σ C) 1 ∈ Set.range (chowdhury v 1).mulVec := by
  classical
  obtain ⟨a,b,ha,hb,hai,hbi,han,hbn,hs,hu,hr⟩ := exists_systematic_frame v hv
  obtain ⟨π,hπ,hmono⟩ := exists_sorted_tail a ha hai han
  let M := (systematicArc a b).submatrix (frontPermutation π) id
  have hM : IsArc M := ⟨hs.1, fun i ↦ hs.2 (i.trans (frontPermutation π).toEmbedding)⟩
  have hsorted : IsArc (systematicArc (a ∘ π) (b ∘ π)) := by
    rw [sorted_frame_change]
    refine ⟨hs.1, fun i ↦ ?_⟩
    have he : (changeRepresentatives M (permMatrixRight π) 1).submatrix i id =
        M.submatrix i id * permMatrixRight π := by
          apply Matrix.ext
          intro r s
          simp [changeRepresentatives, Matrix.mul_apply]
    rw [he, det_mul]
    exact mul_ne_zero (hM.2 i) (permMatrixRight_det π)
  let L := List.ofFn (fun i => (nineCode (a (π i)), nineCode (b (π i))))
  have hkey : orbitFrame L = systematicArc (a ∘ π) (b ∘ π) := by
    unfold orbitFrame L
    congr 1 <;> funext i <;> fin_cases i <;> exact nine_nineCode _
  refine ⟨L, sortedCensus (a ∘ π) (b ∘ π) (by simp [hπ, ha]) (by simp [hπ, hb])
    (hai.comp π.injective) (hbi.comp π.injective) (fun _ ↦ han _) (fun _ ↦ hbn _) hmono hsorted, ?_⟩
  rw [hkey, sorted_frame_change]
  have hd := permMatrixRight_det (F := K9) π
  have hone : ∀ i : Fin 8, (1 : Fin 8 → K9) i ≠ 0 := fun _ ↦ one_ne_zero
  refine ⟨(rank_changeRepresentatives M (permMatrixRight π) 1 hd hone).trans
    ((rank_reindex_points _ _ _).trans hr), rowPerm (frontPermutation π), fun C ↦ ?_⟩
  exact (coordinateUnit_change_iff M (permMatrixRight π) 1 hd hone C).trans
    ((coordinateUnit_reindex_iff _ _ _ C).trans (hu _))

end TruthMines.ChowdhuryArcMatrixRankSeparation
