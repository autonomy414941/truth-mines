import TruthMines.HadwigerCoveringFourDim.CriticalBallsAndFullDiagonalTube

/-!
# Double-Critical Apex `12`-Dimensional Polar Balls and Near-Eighth `3`-vs-`1` Band Closure

This module closes the `12`-dimensional open `ℓ_∞`-neighborhoods around the `S_4` orbit of the
non-symmetric double-critical apex `(3 / 8, 7 / 12)` (`eps = 1 / 8, alpha = 2 / 3`) and eliminates
the singular near-eighth band `(1 / 8 - 1 / 2147483648, 1 / 8] × [0, 1]` on the `3`-vs-`1` cone:

1. **Four `S_4`-Hub-Indexed `12`-Dimensional Open `ℓ_∞`-Balls Around `(3 / 8, 7 / 12)`**:
   Perturbs the non-symmetric `(wZero, wOne, wTwo, uDF)` determinant contradiction across explicit
   `12`-dimensional open `ℓ_∞`-balls of radius `1 / 1073741824` around all four `S_4`-hub conjugates
   of `(3 / 8, 7 / 12)`.
2. **Universal Near-Eighth `3`-vs-`1` Band Closure (`1 / 8 - 1 / 2147483648 < eps ≤ 1 / 8`)**:
   Combines `diagFace_branch`, `sharp_adjFace_branch`, and the `12`-dimensional apex open ball to
   close `100%` of `0 ≤ alpha ≤ 1` near `eps = 1 / 8`.
-/

set_option autoImplicit false

namespace TruthMines.HadwigerCoveringFourDim

open scoped BigOperators Matrix

noncomputable section

/-! ## Section 1: Four `S_4`-Hub-Indexed `12`-Dimensional Open `ℓ_∞`-Balls Around `(3 / 8, 7 / 12)` -/

/-- Reference `12`-dimensional contact matrix at the double-critical apex
`(eps = 1 / 8, alpha = 2 / 3)` with hub facet `3`. -/
def doubleCriticalApexRefMatrix : Fin 4 → (Fin 4 → ℝ) :=
  fun j k =>
    if k = j then 1
    else if j = 3 then (7 / 12 : ℝ)
    else (3 / 8 : ℝ)

/-- `doubleCriticalApexRefMatrix` satisfies `IsThreeVsOneContactMatrix · (1 / 8) (2 / 3)`. -/
theorem isThreeVsOneContactMatrix_doubleCriticalApexRefMatrix :
    IsThreeVsOneContactMatrix doubleCriticalApexRefMatrix (1 / 8 : ℝ) (2 / 3 : ℝ) := by
  refine ⟨fun j => by simp [doubleCriticalApexRefMatrix], ?_, ?_⟩
  · intro i k hik hiThree
    dsimp [doubleCriticalApexRefMatrix]
    simp only [hik.symm, hiThree, ↓reduceIte]
    norm_num
  · intro k hkThree
    dsimp [doubleCriticalApexRefMatrix]
    simp only [hkThree, ↓reduceIte]
    norm_num

def apexDetThreeCols (colP colQ colR : Fin 4) (rowA rowB rowC : Fin 4 → ℝ) : ℝ :=
  rowA colP * rowB colQ * rowC colR +
  rowA colQ * rowB colR * rowC colP +
  rowA colR * rowB colP * rowC colQ -
  rowA colP * rowB colR * rowC colQ -
  rowA colQ * rowB colP * rowC colR -
  rowA colR * rowB colQ * rowC colP

theorem apex_det_four_rows_eq (rowA rowB rowC rowD : Fin 4 → ℝ) :
    (Matrix.of ![rowA, rowB, rowC, rowD]).det =
      -rowD 0 * apexDetThreeCols 1 2 3 rowA rowB rowC +
       rowD 1 * apexDetThreeCols 0 2 3 rowA rowB rowC -
       rowD 2 * apexDetThreeCols 0 1 3 rowA rowB rowC +
       rowD 3 * apexDetThreeCols 0 1 2 rowA rowB rowC := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.submatrix_apply, Fin.succAbove_zero,
    Matrix.det_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  dsimp [Fin.succAbove, apexDetThreeCols]
  norm_num
  ring

private lemma apex_entry_abs_sub_le
    {c cRef : Fin 4 → (Fin 4 → ℝ)} {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hRefTop : ∀ j : Fin 4, cRef j j = 1)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c j k - cRef j k| < δ)
    (j k : Fin 4) :
    |c j k - cRef j k| ≤ δ := by
  by_cases hkj : k = j
  · subst hkj; rw [hcTop k, hRefTop k, sub_self, abs_zero]; exact hδ
  · exact le_of_lt (hBall j k hkj)

private lemma apex_chord_diff_abs_le
    {c cRef : Fin 4 → (Fin 4 → ℝ)} {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hRefTop : ∀ j : Fin 4, cRef j j = 1)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c j k - cRef j k| < δ)
    {u : Fin 4 → ℝ} (huAbs : ∀ r : Fin 4, |u r| ≤ 1)
    (p q : Fin 4) :
    |(∑ r : Fin 4, u r * (c p r - c q r)) -
      (∑ r : Fin 4, u r * (cRef p r - cRef q r))| ≤ 8 * δ := by
  have hTerm : ∀ r : Fin 4,
      |u r * ((c p r - cRef p r) - (c q r - cRef q r))| ≤ 2 * δ := by
    intro r
    have hP := apex_entry_abs_sub_le hδ hcTop hRefTop hBall p r
    have hQ := apex_entry_abs_sub_le hδ hcTop hRefTop hBall q r
    have hSub : |(c p r - cRef p r) - (c q r - cRef q r)| ≤ 2 * δ := by
      calc |(c p r - cRef p r) - (c q r - cRef q r)|
          ≤ |c p r - cRef p r| + |c q r - cRef q r| := abs_sub _ _
        _ ≤ δ + δ := add_le_add hP hQ
        _ = 2 * δ := by ring
    rw [abs_mul]
    calc |u r| * |(c p r - cRef p r) - (c q r - cRef q r)|
        ≤ 1 * (2 * δ) := mul_le_mul (huAbs r) hSub (abs_nonneg _) zero_le_one
      _ = 2 * δ := one_mul _
  have hId : (∑ r : Fin 4, u r * (c p r - c q r)) -
      (∑ r : Fin 4, u r * (cRef p r - cRef q r)) =
      ∑ r : Fin 4, u r * ((c p r - cRef p r) - (c q r - cRef q r)) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hId, Fin.sum_univ_four]
  have hZ := abs_le.mp (hTerm 0)
  have hO := abs_le.mp (hTerm 1)
  have hTw := abs_le.mp (hTerm 2)
  have hTh := abs_le.mp (hTerm 3)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma apex_support_chords_of_ball
    {PointPool : Set (Fin 4 → ℝ)} {c cRef : Fin 4 → (Fin 4 → ℝ)} {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hRefTop : ∀ j : Fin 4, cRef j j = 1)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c j k - cRef j k| < δ)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u : Fin 4 → ℝ} (huAbs : ∀ r : Fin 4, |u r| ≤ 1)
    {tipIdx : Fin 4}
    (hSup : ∀ y ∈ PointPool, (∑ r : Fin 4, u r * y r) ≤ ∑ r : Fin 4, u r * c tipIdx r) :
    0 ≤ u tipIdx ∧
    (∀ m : Fin 4, (∑ r : Fin 4, u r * (cRef m r - cRef tipIdx r)) ≤ 8 * δ) ∧
    (∀ m : Fin 4, (∑ r : Fin 4, u r * ((cRef m r - stdBasis m r) - cRef tipIdx r)) ≤ 8 * δ) := by
  have hLead : 0 ≤ u tipIdx := by
    have hSub := hSup (c tipIdx - stdBasis tipIdx) (hChords tipIdx).2
    have hId : (∑ r : Fin 4, u r * c tipIdx r) -
        (∑ r : Fin 4, u r * (c tipIdx - stdBasis tipIdx) r) = u tipIdx := by
      fin_cases tipIdx <;> { simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue]; norm_num; ring }
    linarith only [hSub, hId]
  refine ⟨hLead, fun m => ?_, fun m => ?_⟩
  · have hUpper := hSup (c m) (hChords m).1
    have hDiff := (abs_le.mp (apex_chord_diff_abs_le hδ hcTop hRefTop hBall huAbs m tipIdx)).1
    have hId : (∑ r : Fin 4, u r * (c m r - c tipIdx r)) =
        (∑ r : Fin 4, u r * c m r) - (∑ r : Fin 4, u r * c tipIdx r) := by
      simp only [Fin.sum_univ_four]; ring
    linarith only [hUpper, hDiff, hId]
  · have hUpper := hSup (c m - stdBasis m) (hChords m).2
    have hDiff := (abs_le.mp (apex_chord_diff_abs_le hδ hcTop hRefTop hBall huAbs m tipIdx)).1
    have hIdC : (∑ r : Fin 4, u r * ((c m - stdBasis m) r)) - (∑ r : Fin 4, u r * c tipIdx r) =
        (∑ r : Fin 4, u r * (c m r - c tipIdx r)) - u m := by
      fin_cases m <;> { simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue]; norm_num; ring }
    have hIdRef : (∑ r : Fin 4, u r * ((cRef m r - stdBasis m r) - cRef tipIdx r)) =
        (∑ r : Fin 4, u r * (cRef m r - cRef tipIdx r)) - u m := by
      fin_cases m <;> { simp only [Fin.sum_univ_four, stdBasis, Fin.isValue]; norm_num; ring }
    linarith only [hUpper, hDiff, hIdC, hIdRef]

private lemma apex_contactQuarterDir_lower_of_ball
    {c cRef : Fin 4 → (Fin 4 → ℝ)} {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hRefTop : ∀ j : Fin 4, cRef j j = 1)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c j k - cRef j k| < δ)
    {u : Fin 4 → ℝ} (huAbs : ∀ r : Fin 4, |u r| ≤ 1)
    {boxIdx : Fin 88}
    (hDir : 0 ≤ ∑ r : Fin 4, u r * contactQuarterDir c boxIdx r) :
    -4 * δ ≤ ∑ r : Fin 4, u r * contactQuarterDir cRef boxIdx r := by
  have hValid := symmetricQuarterBox_valid boxIdx
  have hSideRat := symmetricQuarterBox_sideSum boxIdx
  have hWidthNonneg : ∀ k : Fin 4, 0 ≤ ((symmetricQuarterBox boxIdx).width k : ℝ) := by
    intro k
    have hk := (hValid k).2.1
    dsimp [QBox.width]
    exact_mod_cast sub_nonneg.mpr hk
  have hWidthSum : (∑ k : Fin 4, ((symmetricQuarterBox boxIdx).width k : ℝ)) = 1 := by
    dsimp [QBox.sideSum] at hSideRat
    exact_mod_cast hSideRat
  have hCoordErr : ∀ r : Fin 4,
      |u r * (contactQuarterDir c boxIdx r - contactQuarterDir cRef boxIdx r)| ≤ δ := by
    intro r
    have hDiffId : contactQuarterDir c boxIdx r - contactQuarterDir cRef boxIdx r =
        ∑ k : Fin 4, ((symmetricQuarterBox boxIdx).width k : ℝ) * (c k r - cRef k r) := by
      dsimp [contactQuarterDir]
      simp only [Fin.sum_univ_four]
      ring
    have hDirAbs : |contactQuarterDir c boxIdx r - contactQuarterDir cRef boxIdx r| ≤ δ := by
      rw [hDiffId]
      calc |∑ k : Fin 4, ((symmetricQuarterBox boxIdx).width k : ℝ) * (c k r - cRef k r)|
          ≤ ∑ k : Fin 4, |((symmetricQuarterBox boxIdx).width k : ℝ) * (c k r - cRef k r)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin 4, ((symmetricQuarterBox boxIdx).width k : ℝ) * δ := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_of_nonneg (hWidthNonneg k)]
            exact mul_le_mul_of_nonneg_left
              (apex_entry_abs_sub_le hδ hcTop hRefTop hBall k r) (hWidthNonneg k)
        _ = (∑ k : Fin 4, ((symmetricQuarterBox boxIdx).width k : ℝ)) * δ :=
            (Finset.sum_mul _ _ _).symm
        _ = δ := by rw [hWidthSum, one_mul]
    rw [abs_mul]
    calc |u r| * |contactQuarterDir c boxIdx r - contactQuarterDir cRef boxIdx r|
        ≤ 1 * δ := mul_le_mul (huAbs r) hDirAbs (abs_nonneg _) zero_le_one
      _ = δ := one_mul _
  have hId : (∑ r : Fin 4, u r * contactQuarterDir c boxIdx r) -
      (∑ r : Fin 4, u r * contactQuarterDir cRef boxIdx r) =
      ∑ r : Fin 4, u r * (contactQuarterDir c boxIdx r - contactQuarterDir cRef boxIdx r) := by
    simp only [Fin.sum_univ_four]; ring
  simp only [Fin.sum_univ_four] at hDir hId ⊢
  have hZ := (abs_le.mp (hCoordErr 0)).2
  have hO := (abs_le.mp (hCoordErr 1)).2
  have hTw := (abs_le.mp (hCoordErr 2)).2
  have hTh := (abs_le.mp (hCoordErr 3)).2
  linarith only [hDir, hId, hZ, hO, hTw, hTh]

private lemma apex_ball_diagFace_ray_approx
    {PointPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {δ : ℝ}
    (hδPos : 0 ≤ δ) (hδSmall : δ ≤ (1 / 1073741824 : ℝ))
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c j k - doubleCriticalApexRefMatrix j k| < δ)
    (hCube : ∀ x ∈ PointPool, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u yMin : Fin 4 → ℝ} (huAbs : ∀ r : Fin 4, |u r| ≤ 1)
    (hyMinMem : yMin ∈ PointPool)
    (hSup : ∀ y ∈ PointPool, (∑ r : Fin 4, u r * y r) ≤ ∑ r : Fin 4, u r * c 0 r)
    (hDir : 0 ≤ ∑ r : Fin 4, u r * contactQuarterDir c diagFaceSourceZeroBoxIndex r)
    (hWid : (∑ r : Fin 4, u r * (c 0 r - yMin r)) = 1) :
    (571 / 1000 : ℝ) ≤ u 0 ∧
    ∀ k : Fin 4, |u k - (![(1 : ℝ), 1, 1, 0] : Fin 4 → ℝ) k * u 0| ≤ 2125 * δ := by
  have hcRef := isThreeVsOneContactMatrix_doubleCriticalApexRefMatrix
  obtain ⟨huZeroNonneg, hChordTop, hChordBase⟩ :=
    apex_support_chords_of_ball hδPos hcTop hcRef.1 hBall hChords huAbs hSup
  have hDirRef :=
    apex_contactQuarterDir_lower_of_ball hδPos hcTop hcRef.1 hBall huAbs hDir
  obtain ⟨dZ, dO, dTw, dTh⟩ := threeVsOne_contactQuarterDir_diagFaceSourceZero hcRef
  have hCOne := hChordTop 1
  have hCTwo := hChordTop 2
  have hBThree := hChordBase 3
  simp only [Fin.sum_univ_four, stdBasis, Fin.isValue, doubleCriticalApexRefMatrix] at hCOne hCTwo hBThree
  norm_num at hCOne hCTwo hBThree
  rw [Fin.sum_univ_four, dZ, dO, dTw, dTh] at hDirRef
  norm_num at hDirRef
  have hDiffOne : |u 1 - u 0| ≤ 2125 * δ :=
    abs_le.mpr ⟨by linarith only [hCOne, hCTwo, hBThree, hDirRef, hδPos],
      by linarith only [hCOne, hδPos]⟩
  have hDiffTwo : |u 2 - u 0| ≤ 2125 * δ :=
    abs_le.mpr ⟨by linarith only [hCOne, hCTwo, hBThree, hDirRef, hδPos],
      by linarith only [hCTwo, hδPos]⟩
  have hAbsThree : |u 3| ≤ 2125 * δ :=
    abs_le.mpr ⟨by linarith only [hCOne, hCTwo, hBThree, hDirRef, hδPos],
      by linarith only [hCOne, hCTwo, hDirRef, hδPos]⟩
  have hRayAll : ∀ k : Fin 4,
      |u k - (![(1 : ℝ), 1, 1, 0] : Fin 4 → ℝ) k * u 0| ≤ 2125 * δ := by
    intro k
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · norm_num
      exact hδPos
    · simpa using hDiffOne
    · simpa using hDiffTwo
    · simpa using hAbsThree
  have hCoordApprox : ∀ k : Fin 4,
      u k * (c 0 k - yMin k) ≤
        (![(1 : ℝ), 1, 1, 0] : Fin 4 → ℝ) k * u 0 *
          (doubleCriticalApexRefMatrix 0 k - yMin k) + 2126 * δ := by
    intro k
    let rayVal : ℝ := (![(1 : ℝ), 1, 1, 0] : Fin 4 → ℝ) k * u 0
    have hId : u k * (c 0 k - yMin k) -
        rayVal * (doubleCriticalApexRefMatrix 0 k - yMin k) =
        (u k - rayVal) * (c 0 k - yMin k) +
        rayVal * (c 0 k - doubleCriticalApexRefMatrix 0 k) := by ring
    have hcCube := hCube (c 0) (hChords 0).1 k
    have hyCube := hCube yMin hyMinMem k
    have hCYAbs : |c 0 k - yMin k| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hcCube.1, hyCube.2], by linarith only [hcCube.2, hyCube.1]⟩
    have hRayAbs : |rayVal| ≤ 1 := by
      dsimp [rayVal]
      have hCoeffAbs : |(![(1 : ℝ), 1, 1, 0] : Fin 4 → ℝ) k| ≤ 1 := by
        fin_cases k <;> norm_num
      rw [abs_mul]
      calc |(![(1 : ℝ), 1, 1, 0] : Fin 4 → ℝ) k| * |u 0|
          ≤ 1 * 1 := mul_le_mul hCoeffAbs (huAbs 0) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hFirstAbs : |(u k - rayVal) * (c 0 k - yMin k)| ≤ 2125 * δ := by
      rw [abs_mul]
      calc |u k - rayVal| * |c 0 k - yMin k|
          ≤ (2125 * δ) * 1 := mul_le_mul (hRayAll k) hCYAbs (abs_nonneg _) (by linarith only [hδPos])
        _ = 2125 * δ := mul_one _
    have hSecondAbs : |rayVal * (c 0 k - doubleCriticalApexRefMatrix 0 k)| ≤ δ := by
      rw [abs_mul]
      calc |rayVal| * |c 0 k - doubleCriticalApexRefMatrix 0 k|
          ≤ 1 * δ := mul_le_mul hRayAbs
              (apex_entry_abs_sub_le hδPos hcTop hcRef.1 hBall 0 k) (abs_nonneg _) zero_le_one
        _ = δ := one_mul _
    have hF := (abs_le.mp hFirstAbs).2
    have hS := (abs_le.mp hSecondAbs).2
    linarith only [hId, hF, hS]
  have hWZero := hCoordApprox 0
  have hWOne := hCoordApprox 1
  have hWTwo := hCoordApprox 2
  have hWThree := hCoordApprox 3
  rw [Fin.sum_univ_four] at hWid
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    doubleCriticalApexRefMatrix, ↓reduceIte] at hWZero hWOne hWTwo hWThree
  norm_num at hWZero hWOne hWTwo hWThree
  have hyZ := (hCube yMin hyMinMem 0).1
  have hyO := (hCube yMin hyMinMem 1).1
  have hyTw := (hCube yMin hyMinMem 2).1
  have huZeroGe : (571 / 1000 : ℝ) ≤ u 0 := by
    nlinarith only [hWid, hWZero, hWOne, hWTwo, hWThree, hyZ, hyO, hyTw, huZeroNonneg, hδSmall]
  exact ⟨huZeroGe, hRayAll⟩

private lemma apex_ball_hub_zero_bounds
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {δ : ℝ}
    (hδPos : 0 ≤ δ) (hδSmall : δ ≤ (1 / 1073741824 : ℝ))
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c j k - doubleCriticalApexRefMatrix j k| < δ)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    {w : Fin 4 → ℝ} (hwMem : w ∈ PolarPool)
    (hwEq : (∑ k : Fin 4, w k * (c 3 k - c 0 k)) = 1) :
    (533 / 1000 : ℝ) ≤ w 3 ∧ w 3 ≤ 1 ∧
    (1 / 10 : ℝ) ≤ w 1 - w 0 ∧ w 1 - w 0 ≤ (8 / 5 : ℝ) + 13 * δ ∧
    (1 / 10 : ℝ) ≤ w 2 - w 0 ∧ w 2 - w 0 ≤ (8 / 5 : ℝ) + 13 * δ ∧
    (24 / 5 : ℝ) - 3 * w 3 - 40 * δ ≤ (w 1 - w 0) + (w 2 - w 0) := by
  have hcRef := isThreeVsOneContactMatrix_doubleCriticalApexRefMatrix
  have hwAbs : ∀ r : Fin 4, |w r| ≤ 1 := polar_coord_abs_le_one hChords hPolar hwMem
  have hP := (abs_le.mp (hwAbs 3)).2
  have hPairErr := abs_le.mp (apex_chord_diff_abs_le hδPos hcTop hcRef.1 hBall hwAbs 3 0)
  have hXRaw := (abs_le.mp (hPolar w hwMem (c 1) (hChords 1).1 (c 0) (hChords 0).1)).2
  have hXErr := (abs_le.mp (apex_chord_diff_abs_le hδPos hcTop hcRef.1 hBall hwAbs 1 0)).1
  have hYRaw := (abs_le.mp (hPolar w hwMem (c 2) (hChords 2).1 (c 0) (hChords 0).1)).2
  have hYErr := (abs_le.mp (apex_chord_diff_abs_le hδPos hcTop hcRef.1 hBall hwAbs 2 0)).1
  rw [hwEq] at hPairErr
  simp only [Fin.sum_univ_four, Fin.isValue, doubleCriticalApexRefMatrix] at hPairErr hXRaw hXErr hYRaw hYErr
  norm_num at hPairErr hXErr hYErr
  exact ⟨by linarith only [hPairErr.2, hXRaw, hXErr, hYRaw, hYErr, hδSmall],
    hP,
    by linarith only [hPairErr.2, hP, hYRaw, hYErr, hδSmall],
    by linarith only [hXRaw, hXErr, hδPos],
    by linarith only [hPairErr.2, hP, hXRaw, hXErr, hδSmall],
    by linarith only [hYRaw, hYErr, hδPos],
    by linarith only [hPairErr.2, hδPos]⟩

private lemma apex_ball_hub_one_bounds
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {δ : ℝ}
    (hδPos : 0 ≤ δ) (hδSmall : δ ≤ (1 / 1073741824 : ℝ))
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c j k - doubleCriticalApexRefMatrix j k| < δ)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    {w : Fin 4 → ℝ} (hwMem : w ∈ PolarPool)
    (hwEq : (∑ k : Fin 4, w k * (c 3 k - c 1 k)) = 1) :
    (533 / 1000 : ℝ) ≤ w 3 ∧ w 3 ≤ 1 ∧
    (1 / 10 : ℝ) ≤ w 2 - w 1 ∧ w 2 - w 1 ≤ (8 / 5 : ℝ) + 13 * δ ∧
    (1 / 10 : ℝ) ≤ w 0 - w 1 ∧ w 0 - w 1 ≤ (8 / 5 : ℝ) + 13 * δ ∧
    (24 / 5 : ℝ) - 3 * w 3 - 40 * δ ≤ (w 2 - w 1) + (w 0 - w 1) := by
  have hcRef := isThreeVsOneContactMatrix_doubleCriticalApexRefMatrix
  have hwAbs : ∀ r : Fin 4, |w r| ≤ 1 := polar_coord_abs_le_one hChords hPolar hwMem
  have hP := (abs_le.mp (hwAbs 3)).2
  have hPairErr := abs_le.mp (apex_chord_diff_abs_le hδPos hcTop hcRef.1 hBall hwAbs 3 1)
  have hXRaw := (abs_le.mp (hPolar w hwMem (c 2) (hChords 2).1 (c 1) (hChords 1).1)).2
  have hXErr := (abs_le.mp (apex_chord_diff_abs_le hδPos hcTop hcRef.1 hBall hwAbs 2 1)).1
  have hYRaw := (abs_le.mp (hPolar w hwMem (c 0) (hChords 0).1 (c 1) (hChords 1).1)).2
  have hYErr := (abs_le.mp (apex_chord_diff_abs_le hδPos hcTop hcRef.1 hBall hwAbs 0 1)).1
  rw [hwEq] at hPairErr
  simp only [Fin.sum_univ_four, Fin.isValue, doubleCriticalApexRefMatrix] at hPairErr hXRaw hXErr hYRaw hYErr
  norm_num at hPairErr hXErr hYErr
  exact ⟨by linarith only [hPairErr.2, hXRaw, hXErr, hYRaw, hYErr, hδSmall],
    hP,
    by linarith only [hPairErr.2, hP, hYRaw, hYErr, hδSmall],
    by linarith only [hXRaw, hXErr, hδPos],
    by linarith only [hPairErr.2, hP, hXRaw, hXErr, hδSmall],
    by linarith only [hYRaw, hYErr, hδPos],
    by linarith only [hPairErr.2, hδPos]⟩

private lemma apex_ball_hub_two_bounds
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {δ : ℝ}
    (hδPos : 0 ≤ δ) (hδSmall : δ ≤ (1 / 1073741824 : ℝ))
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c j k - doubleCriticalApexRefMatrix j k| < δ)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    {w : Fin 4 → ℝ} (hwMem : w ∈ PolarPool)
    (hwEq : (∑ k : Fin 4, w k * (c 3 k - c 2 k)) = 1) :
    (533 / 1000 : ℝ) ≤ w 3 ∧ w 3 ≤ 1 ∧
    (1 / 10 : ℝ) ≤ w 0 - w 2 ∧ w 0 - w 2 ≤ (8 / 5 : ℝ) + 13 * δ ∧
    (1 / 10 : ℝ) ≤ w 1 - w 2 ∧ w 1 - w 2 ≤ (8 / 5 : ℝ) + 13 * δ ∧
    (24 / 5 : ℝ) - 3 * w 3 - 40 * δ ≤ (w 0 - w 2) + (w 1 - w 2) := by
  have hcRef := isThreeVsOneContactMatrix_doubleCriticalApexRefMatrix
  have hwAbs : ∀ r : Fin 4, |w r| ≤ 1 := polar_coord_abs_le_one hChords hPolar hwMem
  have hP := (abs_le.mp (hwAbs 3)).2
  have hPairErr := abs_le.mp (apex_chord_diff_abs_le hδPos hcTop hcRef.1 hBall hwAbs 3 2)
  have hXRaw := (abs_le.mp (hPolar w hwMem (c 0) (hChords 0).1 (c 2) (hChords 2).1)).2
  have hXErr := (abs_le.mp (apex_chord_diff_abs_le hδPos hcTop hcRef.1 hBall hwAbs 0 2)).1
  have hYRaw := (abs_le.mp (hPolar w hwMem (c 1) (hChords 1).1 (c 2) (hChords 2).1)).2
  have hYErr := (abs_le.mp (apex_chord_diff_abs_le hδPos hcTop hcRef.1 hBall hwAbs 1 2)).1
  rw [hwEq] at hPairErr
  simp only [Fin.sum_univ_four, Fin.isValue, doubleCriticalApexRefMatrix] at hPairErr hXRaw hXErr hYRaw hYErr
  norm_num at hPairErr hXErr hYErr
  exact ⟨by linarith only [hPairErr.2, hXRaw, hXErr, hYRaw, hYErr, hδSmall],
    hP,
    by linarith only [hPairErr.2, hP, hYRaw, hYErr, hδSmall],
    by linarith only [hXRaw, hXErr, hδPos],
    by linarith only [hPairErr.2, hP, hXRaw, hXErr, hδSmall],
    by linarith only [hYRaw, hYErr, hδPos],
    by linarith only [hPairErr.2, hδPos]⟩

theorem apex_ideal_det_identities {wZero wOne wTwo : Fin 4 → ℝ} {uLead : ℝ} :
    (let idDF : Fin 4 → ℝ := fun k => (![(1 : ℝ), 1, 1, 0] : Fin 4 → ℝ) k * uLead;
    -(Matrix.of ![wZero, wOne, idDF, stdBasis 2]).det =
      uLead * (wOne 3 * (wZero 1 - wZero 0) + wZero 3 * (wOne 0 - wOne 1)) ∧
    -(Matrix.of ![wOne, wTwo, idDF, stdBasis 0]).det =
      uLead * (wTwo 3 * (wOne 2 - wOne 1) + wOne 3 * (wTwo 1 - wTwo 2)) ∧
    -(Matrix.of ![wTwo, wZero, idDF, stdBasis 1]).det =
      uLead * (wZero 3 * (wTwo 0 - wTwo 2) + wTwo 3 * (wZero 2 - wZero 0)) ∧
    -(Matrix.of ![wZero, wOne, wTwo, idDF]).det =
      uLead * (wZero 3 * ((wOne 2 - wOne 1) * (wTwo 0 - wTwo 2) -
          (wOne 2 - wOne 1) * (wTwo 1 - wTwo 2) + (wOne 0 - wOne 1) * (wTwo 1 - wTwo 2)) +
        wOne 3 * ((wTwo 0 - wTwo 2) * (wZero 1 - wZero 0) -
          (wTwo 0 - wTwo 2) * (wZero 2 - wZero 0) + (wTwo 1 - wTwo 2) * (wZero 2 - wZero 0)) +
        wTwo 3 * ((wZero 1 - wZero 0) * (wOne 2 - wOne 1) -
          (wZero 1 - wZero 0) * (wOne 0 - wOne 1) + (wZero 2 - wZero 0) * (wOne 0 - wOne 1)))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    { rw [apex_det_four_rows_eq]
      dsimp [apexDetThreeCols, stdBasis]
      norm_num
      try ring }

theorem quad_factor_common_ge {a b c d : ℝ}
    (haLo : (23 / 20 : ℝ) ≤ a) (haHi : a ≤ (801 / 500 : ℝ))
    (hbLo : (23 / 20 : ℝ) ≤ b) (hcLo : (23 / 20 : ℝ) ≤ c)
    (hdLo : (23 / 20 : ℝ) ≤ d) (hdHi : d ≤ (801 / 500 : ℝ)) :
    (279549 / 250000 : ℝ) ≤ a * b - a * d + c * d := by
  have hId : (a * b - a * d + c * d) - (279549 / 250000 : ℝ) =
      (226 / 500 : ℝ) * ((801 / 500 : ℝ) - a) + (23 / 20 : ℝ) * (b - (23 / 20 : ℝ)) +
      (a - (23 / 20 : ℝ)) * ((b - (23 / 20 : ℝ)) + ((801 / 500 : ℝ) - d)) +
      (c - (23 / 20 : ℝ)) * d := by ring
  have hTermThree : 0 ≤ (a - (23 / 20 : ℝ)) * ((b - (23 / 20 : ℝ)) + ((801 / 500 : ℝ) - d)) :=
    mul_nonneg (by linarith only [haLo]) (by linarith only [hbLo, hdHi])
  have hTermFour : 0 ≤ (c - (23 / 20 : ℝ)) * d :=
    mul_nonneg (by linarith only [hcLo]) (by linarith only [hdLo])
  linarith only [hId, haHi, hbLo, hTermThree, hTermFour]

private lemma multilinear_perturbed_apex_pos {pA pB pC : ℝ}
    (hALo : (17 / 25 : ℝ) ≤ pA) (hAHi : pA ≤ 1)
    (hBLo : (533 / 1000 : ℝ) ≤ pB) (hBHi : pB ≤ 1)
    (hCLo : (533 / 1000 : ℝ) ≤ pC) (hCHi : pC ≤ 1) :
    (1006 / 1000 : ℝ) * (pA + pB + pC) <
      (571 / 1000 : ℝ) * (pB * pC * ((24 / 5 : ℝ) - 3 * pA) +
        pC * pA * ((24 / 5 : ℝ) - 3 * pB) + pA * pB * ((24 / 5 : ℝ) - 3 * pC)) := by
  let lA : ℝ := (pA - 17 / 25) / (8 / 25)
  let rA : ℝ := (1 - pA) / (8 / 25)
  let lB : ℝ := (pB - 533 / 1000) / (467 / 1000)
  let rB : ℝ := (1 - pB) / (467 / 1000)
  let lC : ℝ := (pC - 533 / 1000) / (467 / 1000)
  let rC : ℝ := (1 - pC) / (467 / 1000)
  have hId : (571 / 1000 : ℝ) * (pB * pC * ((24 / 5 : ℝ) - 3 * pA) +
        pC * pA * ((24 / 5 : ℝ) - 3 * pB) + pA * pB * ((24 / 5 : ℝ) - 3 * pC)) -
        (1006 / 1000 : ℝ) * (pA + pB + pC) =
      (403788573 / 25000000000 : ℝ) * (rA * rB * rC) +
      (28638599 / 125000000 : ℝ) * (rA * rB * lC) +
      (28638599 / 125000000 : ℝ) * (rA * lB * rC) +
      (34711 / 125000 : ℝ) * (rA * lB * lC) +
      (809972801 / 5000000000 : ℝ) * (lA * rB * rC) +
      (1876039 / 5000000 : ℝ) * (lA * rB * lC) +
      (1876039 / 5000000 : ℝ) * (lA * lB * rC) +
      (327 / 5000 : ℝ) * (lA * lB * lC) := by
    dsimp [lA, rA, lB, rB, lC, rC]; ring
  have hSumOne : rA * rB * rC + rA * rB * lC + rA * lB * rC + rA * lB * lC +
      lA * rB * rC + lA * rB * lC + lA * lB * rC + lA * lB * lC = 1 := by
    dsimp [lA, rA, lB, rB, lC, rC]; ring
  have hlA : 0 ≤ lA := div_nonneg (by linarith only [hALo]) (by norm_num)
  have hrA : 0 ≤ rA := div_nonneg (by linarith only [hAHi]) (by norm_num)
  have hlB : 0 ≤ lB := div_nonneg (by linarith only [hBLo]) (by norm_num)
  have hrB : 0 ≤ rB := div_nonneg (by linarith only [hBHi]) (by norm_num)
  have hlC : 0 ≤ lC := div_nonneg (by linarith only [hCLo]) (by norm_num)
  have hrC : 0 ≤ rC := div_nonneg (by linarith only [hCHi]) (by norm_num)
  have hPRRR : 0 ≤ rA * rB * rC := mul_nonneg (mul_nonneg hrA hrB) hrC
  have hPRRL : 0 ≤ rA * rB * lC := mul_nonneg (mul_nonneg hrA hrB) hlC
  have hPRLR : 0 ≤ rA * lB * rC := mul_nonneg (mul_nonneg hrA hlB) hrC
  have hPRLL : 0 ≤ rA * lB * lC := mul_nonneg (mul_nonneg hrA hlB) hlC
  have hPLRR : 0 ≤ lA * rB * rC := mul_nonneg (mul_nonneg hlA hrB) hrC
  have hPLRL : 0 ≤ lA * rB * lC := mul_nonneg (mul_nonneg hlA hrB) hlC
  have hPLLR : 0 ≤ lA * lB * rC := mul_nonneg (mul_nonneg hlA hlB) hrC
  have hPLLL : 0 ≤ lA * lB * lC := mul_nonneg (mul_nonneg hlA hlB) hlC
  linarith only [hId, hSumOne, hPRRR, hPRRL, hPRLR, hPRLL, hPLRR, hPLRL, hPLLR, hPLLL]

/-- **Direct `12`-Dimensional Polar Refutation Around the Hub-`3` Double-Critical Apex `(3 / 8, 7 / 12)`**:
For any `12`-dimensional contact matrix `c` (`c j j = 1`) within open `ℓ_∞`-distance
`1 / 1073741824` (`2^{-30}`) of `doubleCriticalApexRefMatrix`, `HasSubcaseTwoBPolarCertificate c`
is impossible (without `S_4` permutations). -/
theorem not_hasSubcaseTwoBPolarCertificate_of_general_double_critical_apex_hub_three
    {c : Fin 4 → (Fin 4 → ℝ)}
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hBall : ∀ j k : Fin 4, k ≠ j →
      |c j k - doubleCriticalApexRefMatrix j k| < (1 / 1073741824 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  rintro ⟨_, _, _, PointPool, PolarPool, hCube, hChords, hPolar, hMaxDet, hBasis,
    hPairs, hBlocks⟩
  let δ : ℝ := (1 / 1073741824 : ℝ)
  let η : ℝ := 2125 * δ
  have hδPos : 0 ≤ δ := by dsimp [δ]; norm_num
  have hδLe : δ ≤ (1 / 1073741824 : ℝ) := le_rfl
  have hηPos : 0 ≤ η := by dsimp [η, δ]; norm_num
  obtain ⟨uDF, huDFMem, yMin, hyMinMem, hSupDF, hDirDF, hWidDF⟩ :=
    hBlocks 0 diagFaceSourceZeroBoxIndex
  have huDFAbs : ∀ r : Fin 4, |uDF r| ≤ 1 := polar_coord_abs_le_one hChords hPolar huDFMem
  obtain ⟨huDFLo, hRayDF⟩ := apex_ball_diagFace_ray_approx hδPos hδLe hcTop hBall
    hCube hChords huDFAbs hyMinMem hSupDF hDirDF hWidDF
  obtain ⟨wZero, hwZeroMem, hwZeroEq⟩ := hPairs 3 0 (by decide)
  obtain ⟨wOne, hwOneMem, hwOneEq⟩ := hPairs 3 1 (by decide)
  obtain ⟨wTwo, hwTwoMem, hwTwoEq⟩ := hPairs 3 2 (by decide)
  obtain ⟨hpZLo, hpZHi, hXZLo, hXZHi, hYZLo, hYZHi, hSumZ⟩ :=
    apex_ball_hub_zero_bounds hδPos hδLe hcTop hBall hChords hPolar hwZeroMem hwZeroEq
  obtain ⟨hpOLo, hpOHi, hXOLo, hXOHi, hYOLo, hYOHi, hSumO⟩ :=
    apex_ball_hub_one_bounds hδPos hδLe hcTop hBall hChords hPolar hwOneMem hwOneEq
  obtain ⟨hpTwLo, hpTwHi, hXTwLo, hXTwHi, hYTwLo, hYTwHi, hSumTw⟩ :=
    apex_ball_hub_two_bounds hδPos hδLe hcTop hBall hChords hPolar hwTwoMem hwTwoEq
  let idDF : Fin 4 → ℝ := fun k => (![(1 : ℝ), 1, 1, 0] : Fin 4 → ℝ) k * uDF 0
  have hLeThreeOfPolar : ∀ {v : Fin 4 → ℝ}, v ∈ PolarPool → ∀ k : Fin 4, |v k| ≤ 3 :=
    fun hv k => le_trans (polar_coord_abs_le_one hChords hPolar hv k) (by norm_num)
  have hIdDFAbs : ∀ k : Fin 4, |idDF k| ≤ 3 := by
    intro k
    dsimp [idDF]
    have hCoeff : |(![(1 : ℝ), 1, 1, 0] : Fin 4 → ℝ) k| ≤ 1 := by fin_cases k <;> norm_num
    rw [abs_mul]
    calc |(![(1 : ℝ), 1, 1, 0] : Fin 4 → ℝ) k| * |uDF 0|
        ≤ 1 * 1 := mul_le_mul hCoeff (huDFAbs 0) (abs_nonneg _) zero_le_one
      _ ≤ 3 := by norm_num
  have hZeroDiff : ∀ {v : Fin 4 → ℝ} (k : Fin 4), |v k - v k| ≤ η := by
    intro v k; rw [sub_self, abs_zero]; exact hηPos
  have hBasisZero : stdBasis 0 ∈ PolarPool := hBasis 0
  have hBasisOne : stdBasis 1 ∈ PolarPool := hBasis 1
  have hBasisTwo : stdBasis 2 ∈ PolarPool := hBasis 2
  have hDetZOBound : -(Matrix.of ![wZero, wOne, idDF, stdBasis 2]).det ≤ 1 + 2592 * η := by
    have hRaw := (abs_le.mp (hMaxDet ![wZero, wOne, uDF, stdBasis 2] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwZeroMem | ⟨1, _⟩ => hwOneMem
      | ⟨2, _⟩ => huDFMem | ⟨3, _⟩ => hBasisTwo)).1
    have hLip := (abs_le.mp (abs_det_four_sub_le hηPos
      (hLeThreeOfPolar hwZeroMem) (hLeThreeOfPolar hwOneMem)
      (hLeThreeOfPolar huDFMem) (hLeThreeOfPolar hBasisTwo)
      (hLeThreeOfPolar hwZeroMem) (hLeThreeOfPolar hwOneMem)
      hIdDFAbs (hLeThreeOfPolar hBasisTwo)
      hZeroDiff hZeroDiff hRayDF hZeroDiff)).2
    linarith only [hRaw, hLip]
  have hDetOTwBound : -(Matrix.of ![wOne, wTwo, idDF, stdBasis 0]).det ≤ 1 + 2592 * η := by
    have hRaw := (abs_le.mp (hMaxDet ![wOne, wTwo, uDF, stdBasis 0] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwOneMem | ⟨1, _⟩ => hwTwoMem
      | ⟨2, _⟩ => huDFMem | ⟨3, _⟩ => hBasisZero)).1
    have hLip := (abs_le.mp (abs_det_four_sub_le hηPos
      (hLeThreeOfPolar hwOneMem) (hLeThreeOfPolar hwTwoMem)
      (hLeThreeOfPolar huDFMem) (hLeThreeOfPolar hBasisZero)
      (hLeThreeOfPolar hwOneMem) (hLeThreeOfPolar hwTwoMem)
      hIdDFAbs (hLeThreeOfPolar hBasisZero)
      hZeroDiff hZeroDiff hRayDF hZeroDiff)).2
    linarith only [hRaw, hLip]
  have hDetTwZBound : -(Matrix.of ![wTwo, wZero, idDF, stdBasis 1]).det ≤ 1 + 2592 * η := by
    have hRaw := (abs_le.mp (hMaxDet ![wTwo, wZero, uDF, stdBasis 1] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwTwoMem | ⟨1, _⟩ => hwZeroMem
      | ⟨2, _⟩ => huDFMem | ⟨3, _⟩ => hBasisOne)).1
    have hLip := (abs_le.mp (abs_det_four_sub_le hηPos
      (hLeThreeOfPolar hwTwoMem) (hLeThreeOfPolar hwZeroMem)
      (hLeThreeOfPolar huDFMem) (hLeThreeOfPolar hBasisOne)
      (hLeThreeOfPolar hwTwoMem) (hLeThreeOfPolar hwZeroMem)
      hIdDFAbs (hLeThreeOfPolar hBasisOne)
      hZeroDiff hZeroDiff hRayDF hZeroDiff)).2
    linarith only [hRaw, hLip]
  have hDetFourBound : -(Matrix.of ![wZero, wOne, wTwo, idDF]).det ≤ 1 + 2592 * η := by
    have hRaw := (abs_le.mp (hMaxDet ![wZero, wOne, wTwo, uDF] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwZeroMem | ⟨1, _⟩ => hwOneMem
      | ⟨2, _⟩ => hwTwoMem | ⟨3, _⟩ => huDFMem)).1
    have hLip := (abs_le.mp (abs_det_four_sub_le hηPos
      (hLeThreeOfPolar hwZeroMem) (hLeThreeOfPolar hwOneMem)
      (hLeThreeOfPolar hwTwoMem) (hLeThreeOfPolar huDFMem)
      (hLeThreeOfPolar hwZeroMem) (hLeThreeOfPolar hwOneMem)
      (hLeThreeOfPolar hwTwoMem) hIdDFAbs
      hZeroDiff hZeroDiff hZeroDiff hRayDF)).2
    linarith only [hRaw, hLip]
  obtain ⟨hIdZO, hIdOTw, hIdTwZ, hIdFour⟩ :=
    apex_ideal_det_identities (wZero := wZero) (wOne := wOne) (wTwo := wTwo) (uLead := uDF 0)
  dsimp [idDF] at hDetZOBound hDetOTwBound hDetTwZBound hDetFourBound
  rw [hIdZO] at hDetZOBound
  rw [hIdOTw] at hDetOTwBound
  rw [hIdTwZ] at hDetTwZBound
  rw [hIdFour] at hDetFourBound
  by_cases hAllSmall :
      wZero 3 ≤ (17 / 25 : ℝ) ∧ wOne 3 ≤ (17 / 25 : ℝ) ∧ wTwo 3 ≤ (17 / 25 : ℝ)
  · obtain ⟨hZS, hOS, hTwS⟩ := hAllSmall
    have hQZero := quad_factor_common_ge
      (a := wOne 2 - wOne 1) (b := wTwo 0 - wTwo 2)
      (c := wOne 0 - wOne 1) (d := wTwo 1 - wTwo 2)
      (by dsimp [δ] at hSumO hYOHi; norm_num at hSumO hYOHi; linarith only [hSumO, hOS, hYOHi])
      (by dsimp [δ] at hXOHi; norm_num at hXOHi; linarith only [hXOHi])
      (by dsimp [δ] at hSumTw hYTwHi; norm_num at hSumTw hYTwHi; linarith only [hSumTw, hTwS, hYTwHi])
      (by dsimp [δ] at hSumO hXOHi; norm_num at hSumO hXOHi; linarith only [hSumO, hOS, hXOHi])
      (by dsimp [δ] at hSumTw hXTwHi; norm_num at hSumTw hXTwHi; linarith only [hSumTw, hTwS, hXTwHi])
      (by dsimp [δ] at hYTwHi; norm_num at hYTwHi; linarith only [hYTwHi])
    have hQOne := quad_factor_common_ge
      (a := wTwo 0 - wTwo 2) (b := wZero 1 - wZero 0)
      (c := wTwo 1 - wTwo 2) (d := wZero 2 - wZero 0)
      (by dsimp [δ] at hSumTw hYTwHi; norm_num at hSumTw hYTwHi; linarith only [hSumTw, hTwS, hYTwHi])
      (by dsimp [δ] at hXTwHi; norm_num at hXTwHi; linarith only [hXTwHi])
      (by dsimp [δ] at hSumZ hYZHi; norm_num at hSumZ hYZHi; linarith only [hSumZ, hZS, hYZHi])
      (by dsimp [δ] at hSumTw hXTwHi; norm_num at hSumTw hXTwHi; linarith only [hSumTw, hTwS, hXTwHi])
      (by dsimp [δ] at hSumZ hXZHi; norm_num at hSumZ hXZHi; linarith only [hSumZ, hZS, hXZHi])
      (by dsimp [δ] at hYZHi; norm_num at hYZHi; linarith only [hYZHi])
    have hQTwo := quad_factor_common_ge
      (a := wZero 1 - wZero 0) (b := wOne 2 - wOne 1)
      (c := wZero 2 - wZero 0) (d := wOne 0 - wOne 1)
      (by dsimp [δ] at hSumZ hYZHi; norm_num at hSumZ hYZHi; linarith only [hSumZ, hZS, hYZHi])
      (by dsimp [δ] at hXZHi; norm_num at hXZHi; linarith only [hXZHi])
      (by dsimp [δ] at hSumO hYOHi; norm_num at hSumO hYOHi; linarith only [hSumO, hOS, hYOHi])
      (by dsimp [δ] at hSumZ hXZHi; norm_num at hSumZ hXZHi; linarith only [hSumZ, hZS, hXZHi])
      (by dsimp [δ] at hSumO hXOHi; norm_num at hSumO hXOHi; linarith only [hSumO, hOS, hXOHi])
      (by dsimp [δ] at hYOHi; norm_num at hYOHi; linarith only [hYOHi])
    have hMZero := mul_le_mul_of_nonneg_left hQZero (by linarith only [hpZLo])
    have hMOne := mul_le_mul_of_nonneg_left hQOne (by linarith only [hpOLo])
    have hMTwo := mul_le_mul_of_nonneg_left hQTwo (by linarith only [hpTwLo])
    dsimp [η, δ] at hDetFourBound
    norm_num at hDetFourBound
    nlinarith only [huDFLo, hpZLo, hpOLo, hpTwLo, hMZero, hMOne, hMTwo, hDetFourBound]
  · have hDZO : (571 / 1000 : ℝ) *
        (wOne 3 * (wZero 1 - wZero 0) + wZero 3 * (wOne 0 - wOne 1)) ≤ 1 + 2592 * η := by
      have hNonneg : 0 ≤ wOne 3 * (wZero 1 - wZero 0) + wZero 3 * (wOne 0 - wOne 1) :=
        add_nonneg (mul_nonneg (by linarith only [hpOLo]) (by linarith only [hXZLo]))
          (mul_nonneg (by linarith only [hpZLo]) (by linarith only [hYOLo]))
      exact le_trans (mul_le_mul_of_nonneg_right huDFLo hNonneg) hDetZOBound
    have hDOTw : (571 / 1000 : ℝ) *
        (wTwo 3 * (wOne 2 - wOne 1) + wOne 3 * (wTwo 1 - wTwo 2)) ≤ 1 + 2592 * η := by
      have hNonneg : 0 ≤ wTwo 3 * (wOne 2 - wOne 1) + wOne 3 * (wTwo 1 - wTwo 2) :=
        add_nonneg (mul_nonneg (by linarith only [hpTwLo]) (by linarith only [hXOLo]))
          (mul_nonneg (by linarith only [hpOLo]) (by linarith only [hYTwLo]))
      exact le_trans (mul_le_mul_of_nonneg_right huDFLo hNonneg) hDetOTwBound
    have hDTwZ : (571 / 1000 : ℝ) *
        (wZero 3 * (wTwo 0 - wTwo 2) + wTwo 3 * (wZero 2 - wZero 0)) ≤ 1 + 2592 * η := by
      have hNonneg : 0 ≤ wZero 3 * (wTwo 0 - wTwo 2) + wTwo 3 * (wZero 2 - wZero 0) :=
        add_nonneg (mul_nonneg (by linarith only [hpZLo]) (by linarith only [hXTwLo]))
          (mul_nonneg (by linarith only [hpTwLo]) (by linarith only [hYZLo]))
      exact le_trans (mul_le_mul_of_nonneg_right huDFLo hNonneg) hDetTwZBound
    have hWeightedLe :
        (571 / 1000 : ℝ) * (wOne 3 * wTwo 3 * ((24 / 5 : ℝ) - 3 * wZero 3) +
          wTwo 3 * wZero 3 * ((24 / 5 : ℝ) - 3 * wOne 3) +
          wZero 3 * wOne 3 * ((24 / 5 : ℝ) - 3 * wTwo 3)) ≤
          (1006 / 1000 : ℝ) * (wZero 3 + wOne 3 + wTwo 3) := by
      have hWFirst := mul_le_mul_of_nonneg_left hDZO (by linarith only [hpTwLo])
      have hWSecond := mul_le_mul_of_nonneg_left hDOTw (by linarith only [hpZLo])
      have hWThird := mul_le_mul_of_nonneg_left hDTwZ (by linarith only [hpOLo])
      have hProdZO : 0 ≤ wZero 3 * wOne 3 :=
        mul_nonneg (by linarith only [hpZLo]) (by linarith only [hpOLo])
      have hProdOTw : 0 ≤ wOne 3 * wTwo 3 :=
        mul_nonneg (by linarith only [hpOLo]) (by linarith only [hpTwLo])
      have hProdTwZ : 0 ≤ wTwo 3 * wZero 3 :=
        mul_nonneg (by linarith only [hpTwLo]) (by linarith only [hpZLo])
      have hProdZOLe : wZero 3 * wOne 3 ≤ 1 := by nlinarith only [hpZLo, hpZHi, hpOLo, hpOHi]
      have hProdOTwLe : wOne 3 * wTwo 3 ≤ 1 := by nlinarith only [hpOLo, hpOHi, hpTwLo, hpTwHi]
      have hProdTwZLe : wTwo 3 * wZero 3 ≤ 1 := by nlinarith only [hpTwLo, hpTwHi, hpZLo, hpZHi]
      have hSZ := mul_le_mul_of_nonneg_left hSumZ hProdOTw
      have hSO := mul_le_mul_of_nonneg_left hSumO hProdTwZ
      have hSTw := mul_le_mul_of_nonneg_left hSumTw hProdZO
      dsimp [η, δ] at hWFirst hWSecond hWThird hSZ hSO hSTw
      norm_num at hWFirst hWSecond hWThird hSZ hSO hSTw
      linarith only [hWFirst, hWSecond, hWThird, hSZ, hSO, hSTw,
        hProdZOLe, hProdOTwLe, hProdTwZLe, hpZLo, hpOLo, hpTwLo]
    have hWeightedGt :
        (1006 / 1000 : ℝ) * (wZero 3 + wOne 3 + wTwo 3) <
          (571 / 1000 : ℝ) * (wOne 3 * wTwo 3 * ((24 / 5 : ℝ) - 3 * wZero 3) +
            wTwo 3 * wZero 3 * ((24 / 5 : ℝ) - 3 * wOne 3) +
            wZero 3 * wOne 3 * ((24 / 5 : ℝ) - 3 * wTwo 3)) := by
      by_cases hZGe : (17 / 25 : ℝ) ≤ wZero 3
      · exact multilinear_perturbed_apex_pos hZGe hpZHi hpOLo hpOHi hpTwLo hpTwHi
      · by_cases hOGe : (17 / 25 : ℝ) ≤ wOne 3
        · have hCyc := multilinear_perturbed_apex_pos hOGe hpOHi hpTwLo hpTwHi hpZLo hpZHi
          linarith only [hCyc]
        · have hTwGe : (17 / 25 : ℝ) ≤ wTwo 3 := by
            by_contra hTwNot
            exact hAllSmall ⟨le_of_lt (not_le.mp hZGe), le_of_lt (not_le.mp hOGe),
              le_of_lt (not_le.mp hTwNot)⟩
          have hCyc := multilinear_perturbed_apex_pos hTwGe hpTwHi hpZLo hpZHi hpOLo hpOHi
          linarith only [hCyc]
    linarith only [hWeightedLe, hWeightedGt]

/-- **General `12`-Dimensional Open `ℓ_∞`-Balls Around the `S_4` Orbit of `(3 / 8, 7 / 12)`**:
For any hub facet `h : Fin 4` and any asymmetric `12`-dimensional contact matrix `c` (`c k k = 1`)
satisfying `|c i j - 3 / 8| < 1 / 1073741824` (`i ≠ j`, `i ≠ h`) and
`|c h j - 7 / 12| < 1 / 1073741824` (`j ≠ h`), `HasSymmetricGroupPolarCertificate c` is impossible. -/
theorem not_hasSymmetricGroupPolarCertificate_of_general_double_critical_apex_ball
    {c : Fin 4 → (Fin 4 → ℝ)} (h : Fin 4)
    (hcTop : ∀ k : Fin 4, c k k = 1)
    (hcInner : ∀ i j : Fin 4, i ≠ j → i ≠ h → |c i j - 3 / 8| < (1 / 1073741824 : ℝ))
    (hcHub : ∀ j : Fin 4, j ≠ h → |c h j - 7 / 12| < (1 / 1073741824 : ℝ)) :
    ¬ HasSymmetricGroupPolarCertificate c := by
  intro hCert
  let τ : Equiv.Perm (Fin 4) := Equiv.swap h 3
  have hSubCert : HasSubcaseTwoBPolarCertificate (permutedContactMatrix τ c) :=
    hasSubcaseTwoBPolarCertificate_of_symmetricGroup
      (hasSymmetricGroupPolarCertificate_permuted τ hCert)
  have hcPTop : ∀ k : Fin 4, permutedContactMatrix τ c k k = 1 :=
    fun k => hcTop (τ k)
  have hTauThree : τ 3 = h := Equiv.swap_apply_right h 3
  refine not_hasSubcaseTwoBPolarCertificate_of_general_double_critical_apex_hub_three
    hcPTop ?_ hSubCert
  intro j k hkj
  dsimp [permutedContactMatrix, doubleCriticalApexRefMatrix]
  simp only [hkj, ↓reduceIte]
  by_cases hjThree : j = 3
  · subst hjThree
    simp only [↓reduceIte, hTauThree]
    refine hcHub (τ k) fun hEqH => hkj ?_
    apply τ.injective; rw [hEqH, hTauThree]
  · simp only [hjThree, ↓reduceIte]
    refine hcInner (τ j) (τ k) (fun hEq => hkj (τ.injective hEq.symm)) ?_
    intro hEqH; apply hjThree; apply τ.injective; rw [hEqH, hTauThree]

/-- Unconditional `H_4 ≤ 91` on four `S_4`-hub-indexed `12`-dimensional open `ℓ_∞`-balls around
the non-symmetric double-critical apex `(3 / 8, 7 / 12)`. -/
theorem coveredBySmallerHomothets_ninety_one_of_general_double_critical_apex_ball
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} (h : Fin 4)
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hcInner : ∀ i j : Fin 4, i ≠ j → i ≠ h → |c i j - 3 / 8| < (1 / 1073741824 : ℝ))
    (hcHub : ∀ j : Fin 4, j ≠ h → |c h j - 7 / 12| < (1 / 1073741824 : ℝ)) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    (not_hasSymmetricGroupPolarCertificate_of_general_double_critical_apex_ball
      h hcTop hcInner hcHub)

/-! ## Section 2: Universal Near-Eighth `3`-vs-`1` Band Closure (`1 / 8 - 1 / 2147483648 < eps ≤ 1 / 8`) -/

/-- **Unconditional `H_4 ≤ 91` Across the Entire Near-Eighth Band `(1 / 8 - 1 / 2147483648, 1 / 8] × [0, 1]`**:
Eliminates the singular `eps → 1 / 8` corner of the `3`-vs-`1` window uniformly for **all**
`0 ≤ alpha ≤ 1` by combining `diagFace_branch`, `sharp_adjFace_branch`, and the `12`-dimensional
open `ℓ_∞`-ball around `(3 / 8, 7 / 12)`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_near_eighth_band
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {eps alpha : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsLo : (1 / 8 : ℝ) - (1 / 2147483648 : ℝ) < eps) (hepsHi : eps ≤ (1 / 8 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 := by
  have hepsPos : 0 < eps := by linarith only [hepsLo]
  have hepsLtSixth : eps < (1 / 6 : ℝ) := by linarith only [hepsHi]
  by_cases hDiag : alpha * (3 - 12 * eps) < 1
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_diagFace_branch
      hcomp hconv hint hcube ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hepsLtSixth halphaLo halphaHi hDiag
  · by_cases hAdj : 1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps)
    · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_sharp_adjFace_branch
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
        hepsPos (by linarith only [hepsHi]) halphaLo halphaHi hAdj
    · have hAlphaCurve : 1 ≤ alpha * (3 - 12 * eps) := not_lt.mp hDiag
      have hAlphaPos : 0 < alpha := by
        by_contra hNotPos
        have hAlphaZero : alpha = 0 := le_antisymm (not_lt.mp hNotPos) halphaLo
        rw [hAlphaZero, zero_mul] at hAlphaCurve
        linarith only [hAlphaCurve]
      have hAdjLe : 6 * eps + 4 * alpha * eps * (1 - 2 * eps) ≤ 1 := not_lt.mp hAdj
      have hHubLo : -(1 / 1073741824 : ℝ) < (1 / 2 + alpha * eps) - (7 / 12 : ℝ) := by
        have hId : 3 * ((1 / 2 + alpha * eps) - (7 / 12 : ℝ)) =
            (1 / 4 : ℝ) * (alpha * (3 - 12 * eps) - 1) + 6 * alpha * (eps - (1 / 8 : ℝ)) := by ring
        nlinarith only [hId, hAlphaCurve, hAlphaPos, halphaHi, hepsLo, hepsHi]
      have hHubHi : (1 / 2 + alpha * eps) - (7 / 12 : ℝ) < (1 / 1073741824 : ℝ) := by
        have hId : 12 * (1 - 2 * eps) * ((1 / 2 + alpha * eps) - (7 / 12 : ℝ)) =
            3 * (6 * eps + 4 * alpha * eps * (1 - 2 * eps) - 1) + 16 * ((1 / 8 : ℝ) - eps) := by ring
        nlinarith only [hId, hAdjLe, hepsLo, hepsHi]
      refine coveredBySmallerHomothets_ninety_one_of_general_double_critical_apex_ball
        hcomp hconv hint hcube hMaxDet ha hLower (h := 3) hcMem hc.1 hcRel hcUniq hεPos hεCone
        ?_ ?_
      · intro i j hij hiThree
        rw [hc.2.1 i j hij hiThree]
        exact abs_lt.mpr ⟨by linarith only [hepsHi], by linarith only [hepsLo]⟩
      · intro j hjThree
        rw [hc.2.2 j hjThree]
        exact abs_lt.mpr ⟨hHubLo, hHubHi⟩

end

end TruthMines.HadwigerCoveringFourDim
