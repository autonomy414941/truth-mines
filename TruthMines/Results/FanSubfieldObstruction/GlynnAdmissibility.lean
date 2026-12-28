module

public import TruthMines.Results.FanSubfieldObstruction.GlynnInterpolation
public import TruthMines.Results.FanSubfieldObstruction.GlynnRationalLines

/-!
# The 210 forbidden height hyperplanes

An unordered six-set containing the center always has a nonzero minor.
Each other six-set contributes one base-field linear form, the residual
at its least point after interpolation on the other five.
-/

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.GlynnBoundary

open Finset Matrix TruthMines.ArcMatrixKernelRigidity

def headLabel (s : Fin 210) : Fin 10 := Fin.ofNat 10 (GlynnMinorData.sixHead s.val)
def tailRow (s : Fin 210) : Fin 252 := Fin.ofNat 252 (GlynnMinorData.sixTail s.val)
private def six (s : Fin 210) := minorLabels (headLabel s).succ (tailRow s)

/-- A linear form cutting out the heights degenerate on the given six-set. -/
def forbiddenForm (s : Fin 210) (h : Fin 10 → F9) : F9 :=
  residualHeight (.id F9) (tailRow s) (headLabel s) h

theorem forbiddenForm_eq (s : Fin 210) (h : Fin 10 → F9) :
    forbiddenForm s h =
      h (Fin.ofNat 10 (GlynnMinorData.sixHead s.val)) -
        ∑ k : Fin 5,
          interpolationWeights (Fin.ofNat 252 (GlynnMinorData.sixTail s.val))
            (Fin.ofNat 10 (GlynnMinorData.sixHead s.val)) k *
            h (label (Fin.ofNat 252 (GlynnMinorData.sixTail s.val)) k) :=
  rfl

private def checkSix (s : Nat) : Bool :=
  let h := GlynnMinorData.sixHead s % 10
  let t := GlynnMinorData.sixTail s % 252
  let r := GlynnIncidenceData.rowMask t
  let f := GlynnIncidenceData.faceMask (209 - s)
  !(r.testBit (h + 1)) && ((2 ^ (h + 1) ||| r) == (2047 ^^^ (1 ||| f)))

private theorem check_six : allRange 0 210 checkSix = true := rfl

private theorem six_props (s : Fin 210) :
    (GlynnIncidenceData.rowMask (tailRow s).val).testBit (headLabel s).succ.val = false ∧
    (2 ^ (headLabel s).succ.val ||| GlynnIncidenceData.rowMask (tailRow s).val) =
      (2047 ^^^ (1 ||| GlynnIncidenceData.faceMask s.rev.val)) := by
  have h := allRange_sound check_six s.val s.isLt
  simp only [Nat.zero_add, checkSix, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  have hrev : s.rev.val = 209 - s.val := by simp [Fin.val_rev]
  have hhead : (headLabel s).succ.val = GlynnMinorData.sixHead s.val % 10 + 1 := rfl
  have htail : (tailRow s).val = GlynnMinorData.sixTail s.val % 252 := rfl
  rw [hrev, hhead, htail]
  exact h

private theorem image_minorLabels (u : Fin 11) (d : Fin 252) :
    univ.image (minorLabels u d) = insert u (row d).val := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j =>
      right
      rw [minorLabels, Fin.cons_succ, ← ordered_label]
      exact (row d).val.orderEmbOfFin_mem (row d).property.1 j
  · rintro (rfl | hx)
    · exact ⟨0, rfl⟩
    · have hm : x ∈ Set.range ((row d).val.orderEmbOfFin (row d).property.1) := by
        rwa [Finset.range_orderEmbOfFin]
      obtain ⟨j, hj⟩ := hm
      exact ⟨j.succ, by rw [minorLabels, Fin.cons_succ, ← ordered_label, hj]⟩

private theorem injective_six : ∀ s, Function.Injective (six s) := by
  intro s i j hij
  have hnot : (headLabel s).succ ∉ (row (tailRow s)).val := by
    rw [mem_row_iff, (six_props s).1]
    decide
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      exfalso
      simp only [six, minorLabels, Fin.cons_zero, Fin.cons_succ] at hij
      rw [← ordered_label] at hij
      exact hnot (hij ▸ (row (tailRow s)).val.orderEmbOfFin_mem _ j)
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      exfalso
      simp only [six, minorLabels, Fin.cons_zero, Fin.cons_succ] at hij
      rw [← ordered_label] at hij
      exact hnot (hij.symm ▸ (row (tailRow s)).val.orderEmbOfFin_mem _ i)
    | succ j =>
      simp only [six, minorLabels, Fin.cons_succ] at hij
      rw [← ordered_label, ← ordered_label] at hij
      exact congrArg Fin.succ (((row (tailRow s)).val.orderEmbOfFin _).injective hij)

private theorem support_six : ∀ s, univ.image (six s) = univ \ insert 0 (face s.rev).val := by
  intro s
  rw [six, image_minorLabels]
  ext x
  simp only [mem_insert, mem_sdiff, mem_univ, true_and, mem_row_iff, mem_face_iff]
  have hbit := congrArg (fun n => n.testBit x.val) (six_props s).2
  have hbit1 : Nat.testBit 1 x.val = decide (0 = x.val) := by
    cases x.val with
    | zero => rfl
    | succ n => simp [Nat.testBit_succ]
  rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_xor, Nat.testBit_or,
      show (2047 : Nat) = 2 ^ 11 - 1 by rfl, Nat.testBit_two_pow_sub_one, hbit1] at hbit
  simp only [x.isLt, decide_true, Bool.true_xor] at hbit
  have hEq : x = (headLabel s).succ ↔ (headLabel s).succ.val = x.val := by
    rw [Fin.ext_iff, eq_comm]
  have hZero : x = 0 ↔ 0 = x.val := by
    rw [Fin.ext_iff, eq_comm]; rfl
  have hb (a b c d : Bool) (h : (a || b) = !(c || d)) :
      (a = true ∨ b = true) ↔ ¬(c = true ∨ d = true) := by
    cases a <;> cases b <;> cases c <;> cases d <;> first | exact absurd h (by decide) | decide
  simpa only [hEq, hZero, decide_eq_true_eq] using hb _ _ _ _ hbit

private theorem support_center : ∀ d, univ.image (minorLabels 0 d) = insert 0 (row d).val :=
  image_minorLabels 0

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
