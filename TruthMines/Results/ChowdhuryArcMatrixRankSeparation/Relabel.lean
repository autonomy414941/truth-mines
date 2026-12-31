module

public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Projective
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Permuting the point labels of an arc matrix -/

@[expose] public section

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

open Finset Matrix TruthMines.Core.LinearAlgebra.ArcMatrix

variable {F : Type*} [Field F] {m b e : ℕ}

/-- Transport row labels by a permutation of the underlying point set. -/
def rowPerm (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Row m b) :=
  σ.finsetCongr.subtypeEquiv fun C => by simp [Equiv.finsetCongr_apply]

private def colPerm (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Col m b e) :=
  (σ.finsetCongr.prodCongr σ.finsetCongr).subtypeEquiv fun _ => by
    simp [Equiv.finsetCongr_apply, Finset.disjoint_map]

/-- The permutation comparing the transported increasing list with the
increasing list after transport. It fixes the leading distinguished index. -/
private noncomputable def sortingPermutation (σ : Equiv.Perm (Fin m)) (C : Row m b) :
    Equiv.Perm (Fin (b + 1)) :=
  let D := rowPerm σ C
  let τ := (C.val.orderIsoOfFin C.property).toEquiv.trans
    ((C.val.equivMap σ.toEmbedding).trans (D.val.orderIsoOfFin D.property).toEquiv.symm)
  (finSuccEquiv b).trans (τ.optionCongr.trans (finSuccEquiv b).symm)

private theorem minor_relabel (v : Matrix (Fin m) (Fin (b+1)) F)
    (σ : Equiv.Perm (Fin m)) (C : Row m b) (u : Fin m) :
    minor (v.submatrix σ id) C u =
      (Equiv.Perm.sign (sortingPermutation σ C) : ℤ) * minor v (rowPerm σ C) (σ u) := by
  classical
  let D := rowPerm σ C
  let L : Fin (b+1) → Fin m := Fin.cons (σ u) (D.val.orderEmbOfFin D.property)
  change ((v.submatrix σ id).submatrix (Fin.cons u (C.val.orderEmbOfFin C.property)) id).det =
    _ * (v.submatrix L id).det
  rw [← Matrix.det_permute]
  apply congrArg Matrix.det
  ext i j
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [sortingPermutation, L, Matrix.submatrix]
  · change v (σ (C.val.orderEmbOfFin C.property k)) j =
      v (L ((sortingPermutation σ C) k.succ)) j
    apply congrArg (fun l => v l j)
    simp only [sortingPermutation, Equiv.trans_apply, finSuccEquiv_succ, Equiv.optionCongr_apply, Option.map_some,
      finSuccEquiv_symm_some, L, Fin.cons_succ]
    change σ (C.val.orderEmbOfFin C.property k) =
      ((D.val.orderIsoOfFin D.property)
        ((D.val.orderIsoOfFin D.property).symm
          (C.val.equivMap σ.toEmbedding ((C.val.orderIsoOfFin C.property) k)))).val
    exact (congrArg Subtype.val ((D.val.orderIsoOfFin D.property).apply_symm_apply
      (C.val.equivMap σ.toEmbedding ((C.val.orderIsoOfFin C.property) k)))).symm

private noncomputable def rowSign (σ : Equiv.Perm (Fin m)) (C : Row m b) (e : ℕ) : F :=
  ((Equiv.Perm.sign (sortingPermutation σ C) : ℤ) : F) ^ e

private theorem rowSign_ne_zero (σ : Equiv.Perm (Fin m)) (C : Row m b) (e : ℕ) :
    rowSign (F := F) σ C e ≠ 0 := by
  apply pow_ne_zero
  exact ((Equiv.Perm.sign (sortingPermutation σ C)).isUnit.map (Int.castRingHom F)).ne_zero

private theorem reindexed_entry (v : Matrix (Fin m) (Fin (b+1)) F)
    (σ : Equiv.Perm (Fin m)) (e : ℕ) (C : Row m b) (d : Col m b e) :
    chowdhury (v.submatrix σ id) e C d =
      rowSign σ C e * 1 * (chowdhury v e).submatrix (rowPerm σ) (colPerm σ) C d := by
  classical
  change chowdhury (v.submatrix σ id) e C d =
    rowSign σ C e * 1 * chowdhury v e (rowPerm σ C) (colPerm σ d)
  simp only [chowdhury, rowPerm, colPerm, Equiv.subtypeEquiv_apply,
    Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.finsetCongr_apply,
    Finset.map_subset_map, Finset.disjoint_map]
  split_ifs
  · simp only [minor_relabel, Finset.prod_mul_distrib, Finset.prod_const, d.property.1,
      Finset.prod_map, mul_one]
    rfl
  · rw [mul_zero]

private theorem reindexed_unit (v : Matrix (Fin m) (Fin (b+1)) F)
    (σ : Equiv.Perm (Fin m)) (e : ℕ) (C : Row m b)
    (hC : Pi.single C 1 ∈ Set.range (chowdhury (v.submatrix σ id) e).mulVec) :
    Pi.single (rowPerm σ C) 1 ∈ Set.range (chowdhury v e).mulVec := by
  classical
  let r := @rowPerm m b σ
  let c := @colPerm m b e σ
  obtain ⟨y, hy⟩ := unit_mem_of_scaled (fun D => rowSign_ne_zero σ D e)
    (reindexed_entry v σ e) hC
  refine ⟨y ∘ c.symm, ?_⟩
  rw [Matrix.submatrix_mulVec_equiv] at hy
  ext i
  obtain ⟨i, rfl⟩ := r.surjective i
  have h' := congrFun hy i
  by_cases h : i = C
  · subst i
    simpa [r,c] using h'
  · simpa [r,c,Pi.single_eq_of_ne h, Pi.single_eq_of_ne (r.injective.ne h)] using h'

/-- The coordinate unit at `C` in the relabeled array corresponds to the unit
at the transported row in the original array. -/
theorem coordinateUnit_reindex_iff (v : Matrix (Fin m) (Fin (b+1)) F)
    (σ : Equiv.Perm (Fin m)) (e : ℕ) (C : Row m b) :
    Pi.single C 1 ∈ Set.range (chowdhury (v.submatrix σ id) e).mulVec ↔
    Pi.single (rowPerm σ C) 1 ∈ Set.range (chowdhury v e).mulVec := by
  refine ⟨reindexed_unit v σ e C, fun h => ?_⟩
  have hh := reindexed_unit (v.submatrix σ id) σ.symm e (rowPerm σ C)
    (by simpa [Matrix.submatrix_submatrix] using h)
  have hcancel : rowPerm σ.symm (rowPerm σ C) = C := by
    apply Subtype.ext
    ext i
    simp [rowPerm, Equiv.finsetCongr_apply]
  rwa [hcancel] at hh

/-- Rank is invariant under an arbitrary permutation of the point labels. -/
theorem rank_reindex_points (v : Matrix (Fin m) (Fin (b+1)) F)
    (σ : Equiv.Perm (Fin m)) (e : ℕ) :
    (chowdhury (v.submatrix σ id) e).rank = (chowdhury v e).rank := by
  classical
  let w := fun C : Row m b => rowSign (F := F) σ C e
  have he : chowdhury (v.submatrix σ id) e =
      Matrix.diagonal w * (chowdhury v e).submatrix (rowPerm σ) (colPerm σ) := by
    ext C d
    rw [Matrix.diagonal_mul]
    simpa [w] using reindexed_entry v σ e C d
  have hu : (Matrix.diagonal w).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact prod_ne_zero_iff.mpr fun C _ => rowSign_ne_zero σ C e
  rw [he, Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hu, Matrix.rank_submatrix]

/-- Relabeling all points of the arc preserves the existence of a coordinate
unit in Chowdhury's column space, including the signs from sorting each row. -/
theorem hasUnit_reindex_iff (v : Matrix (Fin m) (Fin (b+1)) F)
    (σ : Equiv.Perm (Fin m)) (e : ℕ) :
    (∃ C : Row m b, Pi.single C 1 ∈ Set.range (chowdhury (v.submatrix σ id) e).mulVec) ↔
      (∃ C : Row m b, Pi.single C 1 ∈ Set.range (chowdhury v e).mulVec) := by
  constructor
  · rintro ⟨C,hC⟩
    exact ⟨rowPerm σ C,(coordinateUnit_reindex_iff v σ e C).mp hC⟩
  · rintro ⟨D,hD⟩
    obtain ⟨C,rfl⟩ := (rowPerm σ).surjective D
    exact ⟨C,(coordinateUnit_reindex_iff v σ e C).mpr hD⟩


end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
