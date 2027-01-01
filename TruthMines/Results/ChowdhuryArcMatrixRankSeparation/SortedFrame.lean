module

public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Orbits9

/-! # Sorting the five basis labels of the nine-element frame -/

@[expose] public section

open Matrix Finset TruthMines.Core.LinearAlgebra.ArcMatrix

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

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

/-- Each eight-point arc is projectively equivalent to an entry in the census. -/
theorem exists_census_frame (v : Matrix (Fin 8) (Fin 5) K9) (hv : IsArc v) :
    ∃ L ∈ census9, ProjectivelyEquivalent v (orbitFrame L) := by
  classical
  obtain ⟨a,b,ha,hb,hai,hbi,han,hbn,hs,he⟩ := exists_projective_systematic_frame v hv
  obtain ⟨π,hπ,hmono⟩ := exists_sorted_tail a ha hai han
  have hsort : ProjectivelyEquivalent (systematicArc a b) (systematicArc (a ∘ π) (b ∘ π)) := by
    rw [sorted_frame_change]
    exact (ProjectivelyEquivalent.reindex _ (frontPermutation π)).trans
      (.change _ (permMatrixRight π) 1 (permMatrixRight_det π) (fun _ ↦ one_ne_zero))
  have hsorted := hsort.isArc_iff.mp hs
  let L := List.ofFn (fun i => (encodeK9 (a (π i)), encodeK9 (b (π i))))
  have hkey : orbitFrame L = systematicArc (a ∘ π) (b ∘ π) := by
    unfold orbitFrame L
    congr 1 <;> funext i <;> fin_cases i <;> exact decodeK9_encodeK9 _
  refine ⟨L, sortedCensus (a ∘ π) (b ∘ π) (by simp [hπ, ha]) (by simp [hπ, hb])
    (hai.comp π.injective) (hbi.comp π.injective) (fun _ ↦ han _) (fun _ ↦ hbn _) hmono hsorted, ?_⟩
  rw [hkey]
  exact he.trans hsort

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
