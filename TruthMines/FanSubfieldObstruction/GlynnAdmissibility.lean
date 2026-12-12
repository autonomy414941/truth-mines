import TruthMines.FanSubfieldObstruction.GlynnInterpolation
import TruthMines.FanSubfieldObstruction.GlynnRationalLines

/-!
# The 210 forbidden height hyperplanes

An unordered six-set containing the center always has a nonzero minor.
Each other six-set contributes one base-field linear form, the residual
at its least point after interpolation on the other five.
-/

namespace TruthMines.FanSubfieldObstruction.GlynnBoundary

open Finset Matrix TruthMines.ArcMatrixKernelRigidity

private def headLabel (s : Fin 210) : Fin 10 := Fin.ofNat 10 (GlynnMinorData.sixHead s.val)
private def tailRow (s : Fin 210) : Fin 252 := Fin.ofNat 252 (GlynnMinorData.sixTail s.val)
private def six (s : Fin 210) := minorLabels (headLabel s).succ (tailRow s)

/-- A linear form cutting out the heights degenerate on the given six-set. -/
def forbiddenForm (s : Fin 210) (h : Fin 10 → F9) : F9 :=
  residualHeight (.id F9) (tailRow s) (headLabel s) h

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem injective_six : ∀ s, Function.Injective (six s) := by decide +kernel
private theorem support_six : ∀ s, univ.image (six s) = univ \ insert 0 (face s.rev).val := by
  decide +kernel
private theorem support_center : ∀ d, univ.image (minorLabels 0 d) = insert 0 (row d).val := by
  decide +kernel

private theorem minor_ne_iff (h : Fin 10 → F9) (s : Fin 210) :
    (Matrix.of (fun i => glynnLift (.id F9) h (six s i))).det ≠ 0 ↔ forbiddenForm s h ≠ 0 := by
  rw [six, sampled_det, forbiddenForm, ← minor_ratio_eq_residual]
  simp [center_det_ne]

private theorem dir_eq (h : Fin 10 → F9) (s : Fin 210) :
    (fun i => glynnDirection h (six s i)) = fun i => glynnLift (.id F9) h (six s i) := by
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> rfl

private theorem reorder {f g : Fin 6 → Fin 11} (hf : Function.Injective f)
    (he : univ.image f = univ.image g) (v : Fin 11 → Fin 6 → F9)
    (hg : (Matrix.of (fun i => v (g i))).det ≠ 0) : (Matrix.of (fun i => v (f i))).det ≠ 0 := by
  classical
  have hh (i) : ∃ j, g j = f i := by
    have hm : f i ∈ univ.image g := he ▸ mem_image_of_mem f (mem_univ i)
    simpa using hm
  choose σ hσ using hh
  have hi : Function.Injective σ := fun i j eq => hf ((hσ i).symm.trans ((congrArg g eq).trans (hσ j)))
  let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hi)
  have hm : Matrix.of (fun i => v (f i)) = (Matrix.of (fun i => v (g i))).submatrix e id := by
    apply Matrix.ext
    intro i j
    exact congrArg (fun k => v k j) (hσ i).symm
  rw [hm, Matrix.det_permute]
  exact mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign e) with he | he <;> rw [he] <;> decide) hg

/-- The 210 residuals characterize admissibility, including all permutations
of each six-set and all six-sets through the center. -/
theorem admissible_iff_forbidden_forms (line : GlynnChartLine) :
    line.Admissible ↔ ∀ s, forbiddenForm s line.origin ≠ 0 ∨ forbiddenForm s line.direction ≠ 0 := by
  constructor
  · intro h s
    have hs := h (six s) (injective_six s)
    rwa [dir_eq, minor_ne_iff, minor_ne_iff] at hs
  · intro h f hf
    let S := univ.image f
    have hc : S.card = 6 := by simp [S,card_image_of_injective _ hf]
    by_cases hz : 0 ∈ S
    · let C : GlynnRow := ⟨S.erase 0, by simp [card_erase_of_mem hz, hc], by simp⟩
      obtain ⟨d,hd⟩ := row.surjective C
      have he : S = univ.image (minorLabels 0 d) := by rw [support_center,hd]; exact (insert_erase hz).symm
      exact Or.inl (reorder hf he _ (by rw [sampled_det]; exact center_det_ne _ _ _))
    · let T := univ \ insert 0 S
      have hT : T.card = 4 := by simp [T,card_sdiff_of_subset,card_insert_of_notMem hz,hc]
      let D : GlynnFace := ⟨T,hT,by simp [T]⟩
      obtain ⟨s,hs⟩ := face.surjective D
      have he : S = univ.image (six s.rev) := by
        rw [support_six,Fin.rev_rev,hs]
        change S = univ \ insert 0 (univ \ insert 0 S)
        ext x
        by_cases hx : x = 0 <;> simp [hx,hz]
      rcases h s.rev with ha | hb
      · exact Or.inl (reorder hf he _ ((minor_ne_iff _ _).mpr ha))
      · apply Or.inr
        apply reorder hf he
        rw [dir_eq]
        exact (minor_ne_iff _ _).mpr hb

end TruthMines.FanSubfieldObstruction.GlynnBoundary
