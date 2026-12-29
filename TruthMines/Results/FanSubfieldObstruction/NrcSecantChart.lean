module

public import TruthMines.Results.FanSubfieldObstruction.NrcHeightInterpolation

/-! The geometric determinant ratios of the conjugate secant are interpolation residuals. -/

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity GlynnBoundary

variable {K : Type*} [Field K]

abbrev centered (φ : F9 →+* K) (t : K) (d : Fin 252) := heightBasis φ (height φ t) d

theorem center_det_ne (φ : F9 →+* K) (t : K) (d : Fin 252) :
    detRow (lift φ t) 0 (row d).val ≠ 0 := height_center_det_ne φ (height φ t) d

private theorem specialized_residual (φ : F9 →+* K) (t : K) (d : Fin 252) (p : Fin 10) :
    height φ t p - ∑ i : Fin 5, φ (weights d p i) * height φ t (label d i) =
      φ (slope d p false) + t * φ (slope d p true) := by
  simp [height,slope_ok,dir_eq,Fin.sum_univ_succ]
  ring

theorem coordinates_eq (φ : F9 →+* K) (t : K) (d : Fin 252) (p : Fin 10) :
    (∑ k : Fin 6, (Fin.cons (φ (slope d p false) + t * φ (slope d p true))
      (fun i => φ (weights d p i)) : Fin 6 → K) k • centered φ t d k) = lift φ t p.succ := by
  rw [← specialized_residual]
  exact height_coordinates φ (height φ t) d p

theorem slope_eq (φ : F9 →+* K) (t : K) (d : Fin 252) (p : Fin 10) :
    detRow (lift φ t) p.succ (row d).val / detRow (lift φ t) 0 (row d).val =
      φ (slope d p false) + t * φ (slope d p true) :=
  (height_slope_eq φ (height φ t) d p).trans (specialized_residual φ t d p)

noncomputable def pivot (S : Finset (Fin 11)) : Fin 11 :=
  if hs : S.card = 4 ∧ 0 ∉ S then (pivotLabel (face.symm ⟨S,hs⟩)).succ else 0

theorem pivot_face (s : Fin 210) : pivot (face s).val = (pivotLabel s).succ := by
  simp [pivot, (face s).property]

theorem pivot_ok (S : Finset (Fin 11)) (hs : S.card = 4) (hz : 0 ∉ S) :
    pivot S ∉ insert 0 S := by
  obtain ⟨s,he⟩ := face.surjective (⟨S,hs,hz⟩ : GlynnFace)
  change pivot (⟨S,hs,hz⟩ : GlynnFace).val ∉ insert 0 (⟨S,hs,hz⟩ : GlynnFace).val
  rw [← he, pivot_face]
  simp [pivotLabel_outside]

/-- Index the six possible extensions of a given face without a field-specific incidence matrix. -/
theorem extension_sum (s : Fin 210) (g : Finset (Fin 11) → K) :
    (∑ i ∈ glynnExtensions (face s), g (insert i (face s).val)) =
      ∑ j, g (row (extn s j)).val := by
  classical
  let D := (glynnExtensions (face s)).image (fun i => insert i (face s).val)
  have hinj : Set.InjOn (fun i => insert i (face s).val) (glynnExtensions (face s)) := by
    intro i hi j hj he
    change insert i (face s).val = insert j (face s).val at he
    have hm : i ∈ insert j (face s).val := he ▸ mem_insert_self i (face s).val
    exact (mem_insert.mp hm).resolve_right (mem_sdiff.mp (mem_erase.mp hi).2).2
  have cov : D = univ.image (fun j => (row (extn s j)).val) := by
    ext T
    constructor
    · intro ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      have hn := (mem_sdiff.mp (mem_erase.mp hi).2).2
      let R : GlynnRow := ⟨insert i (face s).val, by rw [card_insert_of_notMem hn,(face s).property.1],
        by simp [(mem_erase.mp hi).1.symm,(face s).property.2]⟩
      obtain ⟨j,hj⟩ := (extension_cover s R).mp (subset_insert _ _)
      exact mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩
    · intro ht
      obtain ⟨j,_,rfl⟩ := mem_image.mp ht
      let R := row (extn s j)
      have hsub := (extension_cover s R).mpr ⟨j,rfl⟩
      obtain ⟨i,hi,he⟩ := exists_eq_insert_iff.mpr ⟨hsub, by rw [(face s).property.1,R.property.1]⟩
      have hiR : i ∈ R.val := he ▸ mem_insert_self i _
      exact mem_image.mpr ⟨i,mem_erase.mpr ⟨fun h => R.property.2 (h ▸ hiR),
        mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩,he⟩
  rw [← sum_image hinj, show (glynnExtensions (face s)).image _ = D from rfl, cov]
  apply sum_image
  exact (Subtype.val_injective.comp (row.injective.comp (extn_inj s))).injOn

end TruthMines.FanSubfieldObstruction.NrcSecant
