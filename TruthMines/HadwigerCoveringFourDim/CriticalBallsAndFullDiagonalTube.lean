import TruthMines.HadwigerCoveringFourDim.ThreeVsOneSubEighthAndGlobalTubes

/-!
# Critical `12`-Dimensional Polar Balls, Full Diagonal Open Tube, and Global Non-Midpoint Cones

This module removes all remaining critical-point gaps on the `12`-dimensional symmetric diagonal
tube and strengthens the global `12`-dimensional contact-space partition:

1. **Universal `4 × 4` Polar Determinant Lipschitz Toolkit**:
   Proves `|u k| ≤ 1` for every `u ∈ PolarPool`, perturbed chord and `contactQuarterDir` bounds on
   arbitrary `12`-dimensional `ℓ_∞`-balls `|c j k - cRef j k| < δ` (`k ≠ j`), and a universal row
   telescoping bound `|det(row) - det(ideal)| ≤ 2592 * η` for bounded `4 × 4` matrices.
2. **Critical `12`-Dimensional Open Balls at `t = 1 / 4` and `t = 1 / 3` & Unbroken `(0, 1)` Tube**:
   Perturbs the five-box `256 / 189 > 1` determinant obstruction at `t = 1 / 4` and the six-box
   `27 / 16 > 1` determinant obstruction at `t = 1 / 3` across explicit `12`-dimensional open
   `ℓ_∞`-balls of radius `1 / 4194304` without `S_4` permutations, completing an unbroken
   `12`-dimensional open `ℓ_∞`-neighborhood `fullDiagonalOpenTubeRadius t > 0` around **every**
   `t ∈ (0, 1)`.
3. **Global `12`-Dimensional High-Pair Polyhedral Cones and `diagFace` Open Cones**:
   Adds six large `12`-dimensional open high-pair polyhedral cones
   (`1 < c i j + c j i - ∑_{r ≠ i, j} |c i r - c j r|`) and four `S_4`-hub-indexed `12`-dimensional
   open asymmetric `diagFace` hypercubes around `(3 / 8, 1 / 2)` (radius `1 / 1024`).
-/

set_option autoImplicit false

namespace TruthMines.HadwigerCoveringFourDim

open scoped BigOperators Matrix

noncomputable section

/-! ## Section 1: Universal `4 × 4` Polar Determinant Lipschitz & Quarter-Box Perturbation Toolkit -/

private def ballDetThreeCols (colP colQ colR : Fin 4) (rowA rowB rowC : Fin 4 → ℝ) : ℝ :=
  rowA colP * rowB colQ * rowC colR +
  rowA colQ * rowB colR * rowC colP +
  rowA colR * rowB colP * rowC colQ -
  rowA colP * rowB colR * rowC colQ -
  rowA colQ * rowB colP * rowC colR -
  rowA colR * rowB colQ * rowC colP

private lemma ball_det_four_rows_eq (rowA rowB rowC rowD : Fin 4 → ℝ) :
    (Matrix.of ![rowA, rowB, rowC, rowD]).det =
      -rowD 0 * ballDetThreeCols 1 2 3 rowA rowB rowC +
       rowD 1 * ballDetThreeCols 0 2 3 rowA rowB rowC -
       rowD 2 * ballDetThreeCols 0 1 3 rowA rowB rowC +
       rowD 3 * ballDetThreeCols 0 1 2 rowA rowB rowC := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.submatrix_apply, Fin.succAbove_zero,
    Matrix.det_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  dsimp [Fin.succAbove, ballDetThreeCols]
  norm_num
  ring

private lemma abs_mul_three_le_twenty_seven {x y z : ℝ}
    (hx : |x| ≤ 3) (hy : |y| ≤ 3) (hz : |z| ≤ 3) :
    |x * y * z| ≤ 27 := by
  rw [abs_mul, abs_mul]
  have hxy : |x| * |y| ≤ 3 * 3 := mul_le_mul hx hy (abs_nonneg _) (by norm_num)
  have hxyz : (|x| * |y|) * |z| ≤ (3 * 3) * 3 :=
    mul_le_mul hxy hz (abs_nonneg _) (by norm_num)
  linarith only [hxyz]

private lemma abs_ballDetThreeCols_le (colP colQ colR : Fin 4) {rowA rowB rowC : Fin 4 → ℝ}
    (hA : ∀ k : Fin 4, |rowA k| ≤ 3)
    (hB : ∀ k : Fin 4, |rowB k| ≤ 3)
    (hC : ∀ k : Fin 4, |rowC k| ≤ 3) :
    |ballDetThreeCols colP colQ colR rowA rowB rowC| ≤ 162 := by
  dsimp [ballDetThreeCols]
  have hFirst := abs_le.mp (abs_mul_three_le_twenty_seven (hA colP) (hB colQ) (hC colR))
  have hSecond := abs_le.mp (abs_mul_three_le_twenty_seven (hA colQ) (hB colR) (hC colP))
  have hThird := abs_le.mp (abs_mul_three_le_twenty_seven (hA colR) (hB colP) (hC colQ))
  have hFourth := abs_le.mp (abs_mul_three_le_twenty_seven (hA colP) (hB colR) (hC colQ))
  have hFifth := abs_le.mp (abs_mul_three_le_twenty_seven (hA colQ) (hB colP) (hC colR))
  have hSixth := abs_le.mp (abs_mul_three_le_twenty_seven (hA colR) (hB colQ) (hC colP))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_det_last_err_le {rowA rowB rowC errD : Fin 4 → ℝ} {η : ℝ}
    (hη : 0 ≤ η)
    (hA : ∀ k : Fin 4, |rowA k| ≤ 3)
    (hB : ∀ k : Fin 4, |rowB k| ≤ 3)
    (hC : ∀ k : Fin 4, |rowC k| ≤ 3)
    (hErr : ∀ k : Fin 4, |errD k| ≤ η) :
    |(Matrix.of ![rowA, rowB, rowC, errD]).det| ≤ 648 * η := by
  rw [ball_det_four_rows_eq]
  have hTerm : ∀ {s c : ℝ}, |s| ≤ η → |c| ≤ 162 → |s * c| ≤ 162 * η := by
    intro s c hs hc
    rw [abs_mul]
    calc |s| * |c| ≤ η * 162 := mul_le_mul hs hc (abs_nonneg _) hη
      _ = 162 * η := by ring
  have hZ := abs_le.mp (hTerm (hErr 0) (abs_ballDetThreeCols_le 1 2 3 hA hB hC))
  have hO := abs_le.mp (hTerm (hErr 1) (abs_ballDetThreeCols_le 0 2 3 hA hB hC))
  have hTw := abs_le.mp (hTerm (hErr 2) (abs_ballDetThreeCols_le 0 1 3 hA hB hC))
  have hTh := abs_le.mp (hTerm (hErr 3) (abs_ballDetThreeCols_le 0 1 2 hA hB hC))
  have hIdL : -errD 0 * ballDetThreeCols 1 2 3 rowA rowB rowC +
      errD 1 * ballDetThreeCols 0 2 3 rowA rowB rowC -
      errD 2 * ballDetThreeCols 0 1 3 rowA rowB rowC +
      errD 3 * ballDetThreeCols 0 1 2 rowA rowB rowC =
      -(errD 0 * ballDetThreeCols 1 2 3 rowA rowB rowC) +
      (errD 1 * ballDetThreeCols 0 2 3 rowA rowB rowC) -
      (errD 2 * ballDetThreeCols 0 1 3 rowA rowB rowC) +
      (errD 3 * ballDetThreeCols 0 1 2 rowA rowB rowC) := by ring
  rw [hIdL]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Universal `4 × 4` Determinant Lipschitz Bound**:
If four `4`-vectors `rowA, rowB, rowC, rowD` lie within `ℓ_∞`-distance `η ≥ 0` of `idA, idB, idC, idD`
and all coordinates of all eight vectors have magnitude at most `3`, then their `4 × 4` determinants
differ by at most `2592 * η`. -/
theorem abs_det_four_sub_le {rowA rowB rowC rowD idA idB idC idD : Fin 4 → ℝ} {η : ℝ}
    (hη : 0 ≤ η)
    (_hRowA : ∀ k : Fin 4, |rowA k| ≤ 3) (hRowB : ∀ k : Fin 4, |rowB k| ≤ 3)
    (hRowC : ∀ k : Fin 4, |rowC k| ≤ 3) (hRowD : ∀ k : Fin 4, |rowD k| ≤ 3)
    (hIdA : ∀ k : Fin 4, |idA k| ≤ 3) (hIdB : ∀ k : Fin 4, |idB k| ≤ 3)
    (hIdC : ∀ k : Fin 4, |idC k| ≤ 3) (_hIdD : ∀ k : Fin 4, |idD k| ≤ 3)
    (hDiffA : ∀ k : Fin 4, |rowA k - idA k| ≤ η)
    (hDiffB : ∀ k : Fin 4, |rowB k - idB k| ≤ η)
    (hDiffC : ∀ k : Fin 4, |rowC k - idC k| ≤ η)
    (hDiffD : ∀ k : Fin 4, |rowD k - idD k| ≤ η) :
    |(Matrix.of ![rowA, rowB, rowC, rowD]).det -
      (Matrix.of ![idA, idB, idC, idD]).det| ≤ 2592 * η := by
  let errA : Fin 4 → ℝ := fun k => rowA k - idA k
  let errB : Fin 4 → ℝ := fun k => rowB k - idB k
  let errC : Fin 4 → ℝ := fun k => rowC k - idC k
  let errD : Fin 4 → ℝ := fun k => rowD k - idD k
  have hTele : (Matrix.of ![rowA, rowB, rowC, rowD]).det -
      (Matrix.of ![idA, idB, idC, idD]).det =
      -(Matrix.of ![rowB, rowC, rowD, errA]).det +
       (Matrix.of ![idA, rowC, rowD, errB]).det -
       (Matrix.of ![idA, idB, rowD, errC]).det +
       (Matrix.of ![idA, idB, idC, errD]).det := by
    simp only [ball_det_four_rows_eq, ballDetThreeCols, errA, errB, errC, errD]
    ring
  rw [hTele]
  have hFirst := abs_le.mp (abs_det_last_err_le hη hRowB hRowC hRowD hDiffA)
  have hSecond := abs_le.mp (abs_det_last_err_le hη hIdA hRowC hRowD hDiffB)
  have hThird := abs_le.mp (abs_det_last_err_le hη hIdA hIdB hRowD hDiffC)
  have hFourth := abs_le.mp (abs_det_last_err_le hη hIdA hIdB hIdC hDiffD)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every vector `w ∈ PolarPool` has all four coordinates bounded by `1` in absolute value. -/
theorem polar_coord_abs_le_one
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)}
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ r : Fin 4, w r * (x r - y r)| ≤ 1)
    {w : Fin 4 → ℝ} (hw : w ∈ PolarPool) (k : Fin 4) :
    |w k| ≤ 1 := by
  have hBound := hPolar w hw (c k) (hChords k).1 (c k - stdBasis k) (hChords k).2
  have hSimp : (∑ r : Fin 4, w r * (c k r - (c k - stdBasis k) r)) = w k := by
    fin_cases k <;> simp [stdBasis]
  rwa [hSimp] at hBound

private lemma contact_entry_abs_sub_le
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

private lemma perturbed_chord_diff_abs_le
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
    have hP := contact_entry_abs_sub_le hδ hcTop hRefTop hBall p r
    have hQ := contact_entry_abs_sub_le hδ hcTop hRefTop hBall q r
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

private lemma perturbed_support_chords_of_ball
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
    have hDiff := (abs_le.mp (perturbed_chord_diff_abs_le hδ hcTop hRefTop hBall huAbs m tipIdx)).1
    have hId : (∑ r : Fin 4, u r * (c m r - c tipIdx r)) =
        (∑ r : Fin 4, u r * c m r) - (∑ r : Fin 4, u r * c tipIdx r) := by
      simp only [Fin.sum_univ_four]; ring
    linarith only [hUpper, hDiff, hId]
  · have hUpper := hSup (c m - stdBasis m) (hChords m).2
    have hDiff := (abs_le.mp (perturbed_chord_diff_abs_le hδ hcTop hRefTop hBall huAbs m tipIdx)).1
    have hIdC : (∑ r : Fin 4, u r * ((c m - stdBasis m) r)) - (∑ r : Fin 4, u r * c tipIdx r) =
        (∑ r : Fin 4, u r * (c m r - c tipIdx r)) - u m := by
      fin_cases m <;> { simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue]; norm_num; ring }
    have hIdRef : (∑ r : Fin 4, u r * ((cRef m r - stdBasis m r) - cRef tipIdx r)) =
        (∑ r : Fin 4, u r * (cRef m r - cRef tipIdx r)) - u m := by
      fin_cases m <;> { simp only [Fin.sum_univ_four, stdBasis, Fin.isValue]; norm_num; ring }
    linarith only [hUpper, hDiff, hIdC, hIdRef]

private lemma perturbed_contactQuarterDir_lower_of_ball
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
              (contact_entry_abs_sub_le hδ hcTop hRefTop hBall k r) (hWidthNonneg k)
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

private lemma lead_coord_ge_one_thirteenth_of_ray_approx
    {PointPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)}
    (hCube : ∀ x ∈ PointPool, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u yMin ray : Fin 4 → ℝ} {tipIdx : Fin 4} {η : ℝ}
    (hyMinMem : yMin ∈ PointPool)
    (huLeadNonneg : 0 ≤ u tipIdx)
    (hηBound : η ≤ (1 / 1000 : ℝ))
    (hRayAbs : ∀ k : Fin 4, |ray k| ≤ 3)
    (hRayApprox : ∀ k : Fin 4, |u k - ray k * u tipIdx| ≤ η)
    (hWid : (∑ k : Fin 4, u k * (c tipIdx k - yMin k)) = 1) :
    (1 / 13 : ℝ) ≤ u tipIdx := by
  have hTermLe : ∀ k : Fin 4, u k * (c tipIdx k - yMin k) ≤ 3 * u tipIdx + η := by
    intro k
    have hcCube := hCube (c tipIdx) (hChords tipIdx).1 k
    have hyCube := hCube yMin hyMinMem k
    have hDiffAbs : |c tipIdx k - yMin k| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hcCube.1, hyCube.2], by linarith only [hcCube.2, hyCube.1]⟩
    have huBound : |u k| ≤ 3 * u tipIdx + η := by
      calc |u k| = |(u k - ray k * u tipIdx) + ray k * u tipIdx| := by ring_nf
        _ ≤ |u k - ray k * u tipIdx| + |ray k * u tipIdx| := abs_add_le _ _
        _ ≤ η + |ray k| * |u tipIdx| := by
            rw [abs_mul]; linarith only [hRayApprox k]
        _ = η + |ray k| * u tipIdx := by rw [abs_of_nonneg huLeadNonneg]
        _ ≤ η + 3 * u tipIdx := by
            have hMul := mul_le_mul_of_nonneg_right (hRayAbs k) huLeadNonneg
            linarith only [hMul]
        _ = 3 * u tipIdx + η := by ring
    have hProdAbs : |u k * (c tipIdx k - yMin k)| ≤ 3 * u tipIdx + η := by
      rw [abs_mul]
      have hNonneg : 0 ≤ 3 * u tipIdx + η := le_trans (abs_nonneg _) huBound
      calc |u k| * |c tipIdx k - yMin k|
          ≤ (3 * u tipIdx + η) * 1 := mul_le_mul huBound hDiffAbs (abs_nonneg _) hNonneg
        _ = 3 * u tipIdx + η := mul_one _
    exact (abs_le.mp hProdAbs).2
  rw [Fin.sum_univ_four] at hWid
  have hZ := hTermLe 0
  have hO := hTermLe 1
  have hTw := hTermLe 2
  have hTh := hTermLe 3
  linarith only [hWid, hZ, hO, hTw, hTh, hηBound]

private lemma perturbed_halfspace_of_ray_approx
    {PointPool : Set (Fin 4 → ℝ)} {c cRef : Fin 4 → (Fin 4 → ℝ)} {δ η : ℝ}
    (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hRefTop : ∀ j : Fin 4, cRef j j = 1)
    (hRefCube : ∀ k : Fin 4, ∀ r : Fin 4, 0 ≤ cRef k r ∧ cRef k r ≤ 1)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c j k - cRef j k| < δ)
    (hCube : ∀ x ∈ PointPool, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    {u ray : Fin 4 → ℝ} {tipIdx : Fin 4}
    (huAbs : ∀ k : Fin 4, |u k| ≤ 1)
    (huLeadLo : (1 / 13 : ℝ) ≤ u tipIdx)
    (hRayApprox : ∀ k : Fin 4, |u k - ray k * u tipIdx| ≤ η)
    (hSup : ∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c tipIdx k)
    {y : Fin 4 → ℝ} (hyMem : y ∈ PointPool) :
    (∑ k : Fin 4, ray k * y k) ≤ (∑ k : Fin 4, ray k * cRef tipIdx k) + 52 * (δ + η) := by
  have hSupY := hSup y hyMem
  have hShiftTip : ∀ k : Fin 4, |u k * (c tipIdx k - cRef tipIdx k)| ≤ δ := by
    intro k
    rw [abs_mul]
    calc |u k| * |c tipIdx k - cRef tipIdx k|
        ≤ 1 * δ := mul_le_mul (huAbs k)
            (contact_entry_abs_sub_le hδ hcTop hRefTop hBall tipIdx k)
            (abs_nonneg _) zero_le_one
      _ = δ := one_mul _
  have hShiftRay : ∀ k : Fin 4,
      |(ray k * u tipIdx - u k) * (y k - cRef tipIdx k)| ≤ η := by
    intro k
    have hyC := hCube y hyMem k
    have hRefC := hRefCube tipIdx k
    have hDiffAbs : |y k - cRef tipIdx k| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hyC.1, hRefC.2], by linarith only [hyC.2, hRefC.1]⟩
    have hRaySub : |ray k * u tipIdx - u k| ≤ η := by
      rw [abs_sub_comm]; exact hRayApprox k
    rw [abs_mul]
    calc |ray k * u tipIdx - u k| * |y k - cRef tipIdx k|
        ≤ η * 1 := mul_le_mul hRaySub hDiffAbs (abs_nonneg _) hη
      _ = η := mul_one _
  have hScaledLe : u tipIdx * ((∑ k : Fin 4, ray k * y k) -
      (∑ k : Fin 4, ray k * cRef tipIdx k)) ≤ 4 * (δ + η) := by
    have hId : u tipIdx * ((∑ k : Fin 4, ray k * y k) -
        (∑ k : Fin 4, ray k * cRef tipIdx k)) =
        ((∑ k : Fin 4, u k * y k) - (∑ k : Fin 4, u k * c tipIdx k)) +
        (∑ k : Fin 4, u k * (c tipIdx k - cRef tipIdx k)) +
        (∑ k : Fin 4, (ray k * u tipIdx - u k) * (y k - cRef tipIdx k)) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hId]
    simp only [Fin.sum_univ_four] at hSupY ⊢
    have hTZ := (abs_le.mp (hShiftTip 0)).2
    have hTO := (abs_le.mp (hShiftTip 1)).2
    have hTTw := (abs_le.mp (hShiftTip 2)).2
    have hTTh := (abs_le.mp (hShiftTip 3)).2
    have hRZ := (abs_le.mp (hShiftRay 0)).2
    have hRO := (abs_le.mp (hShiftRay 1)).2
    have hRTw := (abs_le.mp (hShiftRay 2)).2
    have hRTh := (abs_le.mp (hShiftRay 3)).2
    linarith
  by_cases hPos : 0 ≤ (∑ k : Fin 4, ray k * y k) - (∑ k : Fin 4, ray k * cRef tipIdx k)
  · have hLowerMul : (1 / 13 : ℝ) *
        ((∑ k : Fin 4, ray k * y k) - (∑ k : Fin 4, ray k * cRef tipIdx k)) ≤
        u tipIdx * ((∑ k : Fin 4, ray k * y k) - (∑ k : Fin 4, ray k * cRef tipIdx k)) :=
      mul_le_mul_of_nonneg_right huLeadLo hPos
    linarith only [hLowerMul, hScaledLe]
  · linarith only [hPos, hδ, hη]

private lemma lead_coord_mul_width_ge
    {PointPool : Set (Fin 4 → ℝ)} {c cRef : Fin 4 → (Fin 4 → ℝ)} {δ η widthBound : ℝ}
    (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hRefTop : ∀ j : Fin 4, cRef j j = 1)
    (hRefCube : ∀ k : Fin 4, ∀ r : Fin 4, 0 ≤ cRef k r ∧ cRef k r ≤ 1)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c j k - cRef j k| < δ)
    (hCube : ∀ x ∈ PointPool, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    {u yMin ray : Fin 4 → ℝ} {tipIdx : Fin 4}
    (hyMinMem : yMin ∈ PointPool)
    (huAbs : ∀ k : Fin 4, |u k| ≤ 1)
    (huLeadNonneg : 0 ≤ u tipIdx)
    (hRayApprox : ∀ k : Fin 4, |u k - ray k * u tipIdx| ≤ η)
    (hWid : (∑ k : Fin 4, u k * (c tipIdx k - yMin k)) = 1)
    (hRayWidLe : (∑ k : Fin 4, ray k * (cRef tipIdx k - yMin k)) ≤ widthBound) :
    1 - 4 * (δ + η) ≤ widthBound * u tipIdx := by
  have hShiftTip : ∀ k : Fin 4, |u k * (c tipIdx k - cRef tipIdx k)| ≤ δ := by
    intro k
    rw [abs_mul]
    calc |u k| * |c tipIdx k - cRef tipIdx k|
        ≤ 1 * δ := mul_le_mul (huAbs k)
            (contact_entry_abs_sub_le hδ hcTop hRefTop hBall tipIdx k)
            (abs_nonneg _) zero_le_one
      _ = δ := one_mul _
  have hShiftRay : ∀ k : Fin 4,
      |(u k - ray k * u tipIdx) * (cRef tipIdx k - yMin k)| ≤ η := by
    intro k
    have hyC := hCube yMin hyMinMem k
    have hRefC := hRefCube tipIdx k
    have hDiffAbs : |cRef tipIdx k - yMin k| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hRefC.1, hyC.2], by linarith only [hRefC.2, hyC.1]⟩
    rw [abs_mul]
    calc |u k - ray k * u tipIdx| * |cRef tipIdx k - yMin k|
        ≤ η * 1 := mul_le_mul (hRayApprox k) hDiffAbs (abs_nonneg _) hη
      _ = η := mul_one _
  have hDecomp : (∑ k : Fin 4, u k * (c tipIdx k - yMin k)) =
      u tipIdx * (∑ k : Fin 4, ray k * (cRef tipIdx k - yMin k)) +
      (∑ k : Fin 4, u k * (c tipIdx k - cRef tipIdx k)) +
      (∑ k : Fin 4, (u k - ray k * u tipIdx) * (cRef tipIdx k - yMin k)) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hDecomp] at hWid
  have hMulLe : u tipIdx * (∑ k : Fin 4, ray k * (cRef tipIdx k - yMin k)) ≤
      widthBound * u tipIdx := by
    have hComm := mul_le_mul_of_nonneg_left hRayWidLe huLeadNonneg
    linarith [show u tipIdx * widthBound = widthBound * u tipIdx by ring, hComm]
  simp only [Fin.sum_univ_four] at hWid
  have hTZ := (abs_le.mp (hShiftTip 0)).2
  have hTO := (abs_le.mp (hShiftTip 1)).2
  have hTTw := (abs_le.mp (hShiftTip 2)).2
  have hTTh := (abs_le.mp (hShiftTip 3)).2
  have hRZ := (abs_le.mp (hShiftRay 0)).2
  have hRO := (abs_le.mp (hShiftRay 1)).2
  have hRTw := (abs_le.mp (hShiftRay 2)).2
  have hRTh := (abs_le.mp (hShiftRay 3)).2
  simp only [Fin.sum_univ_four] at hMulLe
  linarith

/-! ## Section 2: Critical `12`-Dimensional Open Balls (`t = 1 / 4`, `t = 1 / 3`) & Unbroken `(0, 1)` Tube -/

private def symRefContact (t : ℝ) : Fin 4 → (Fin 4 → ℝ) :=
  fun j k => if k = j then 1 else t

private lemma symRefContact_top (t : ℝ) (j : Fin 4) : symRefContact t j j = 1 := by
  simp [symRefContact]

private lemma symRefContact_off (t : ℝ) {j k : Fin 4} (hkj : k ≠ j) :
    symRefContact t j k = t := by
  simp [symRefContact, hkj]

private lemma symRefContact_cube {t : ℝ} (htLo : 0 ≤ t) (htHi : t ≤ 1)
    (j k : Fin 4) : 0 ≤ symRefContact t j k ∧ symRefContact t j k ≤ 1 := by
  dsimp [symRefContact]
  split_ifs <;> exact ⟨by linarith, by linarith⟩

private lemma selected_quarterBox_specs :
    (∀ k : Fin 4, (symmetricQuarterBox 1).width k = ![1 / 4, 1 / 4, 1 / 4, 1 / 4] k ∧
      (symmetricQuarterBox 1).center k = ![7 / 8, 1 / 8, 1 / 8, 1 / 8] k) ∧
    (∀ k : Fin 4, (symmetricQuarterBox 17).width k = ![1 / 2, 0, 1 / 4, 1 / 4] k ∧
      (symmetricQuarterBox 17).center k = ![1 / 2, 1, 1 / 8, 1 / 8] k) ∧
    (∀ k : Fin 4, (symmetricQuarterBox 41).width k = ![0, 1 / 4, 1 / 4, 1 / 2] k ∧
      (symmetricQuarterBox 41).center k = ![1, 1 / 8, 1 / 8, 1 / 2] k) ∧
    (∀ k : Fin 4, (symmetricQuarterBox 49).width k = ![1 / 2, 0, 1 / 2, 0] k ∧
      (symmetricQuarterBox 49).center k = ![1 / 2, 1, 1 / 2, 0] k) ∧
    (∀ k : Fin 4, (symmetricQuarterBox 54).width k = ![0, 1 / 2, 0, 1 / 2] k ∧
      (symmetricQuarterBox 54).center k = ![1, 1 / 2, 0, 1 / 2] k) ∧
    (∀ k : Fin 4, (symmetricQuarterBox 68).width k = ![0, 1 / 2, 1 / 2, 0] k ∧
      (symmetricQuarterBox 68).center k = ![1, 1 / 2, 1 / 4, 0] k) ∧
    (∀ k : Fin 4, (symmetricQuarterBox 74).width k = ![0, 0, 1 / 2, 1 / 2] k ∧
      (symmetricQuarterBox 74).center k = ![1, 0, 1 / 2, 1 / 4] k) := by
  decide +kernel

private lemma symRefContact_selected_dirs (t : ℝ) :
    contactQuarterDir (symRefContact t) ⟨1, by decide⟩ =
      ![(3 / 4 : ℝ) * t - 3 / 4, (3 / 4 : ℝ) * t, (3 / 4 : ℝ) * t, (3 / 4 : ℝ) * t] ∧
    contactQuarterDir (symRefContact t) ⟨17, by decide⟩ =
      ![t / 2 - 1 / 4, t - 1, (3 / 4 : ℝ) * t, (3 / 4 : ℝ) * t] ∧
    contactQuarterDir (symRefContact t) ⟨41, by decide⟩ =
      ![t - 1, (3 / 4 : ℝ) * t, (3 / 4 : ℝ) * t, t / 2 - 1 / 4] ∧
    contactQuarterDir (symRefContact t) ⟨49, by decide⟩ =
      ![t / 2 - 1 / 4, t - 1, t / 2 - 1 / 4, t] ∧
    contactQuarterDir (symRefContact t) ⟨54, by decide⟩ =
      ![t - 1, t / 2 - 1 / 4, t, t / 2 - 1 / 4] ∧
    contactQuarterDir (symRefContact t) ⟨68, by decide⟩ =
      ![t - 1, t / 2 - 1 / 4, t / 2, t] ∧
    contactQuarterDir (symRefContact t) ⟨74, by decide⟩ =
      ![t - 1, t, t / 2 - 1 / 4, t / 2] := by
  obtain ⟨hBOne, hBSeventeen, hBFortyOne, hBFortyNine, hBFiftyFour, hBSixtyEight, hBSeventyFour⟩ :=
    selected_quarterBox_specs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext j; fin_cases j <;> (
      dsimp [contactQuarterDir, symRefContact, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue]
      rw [(hBOne 0).1, (hBOne 1).1, (hBOne 2).1, (hBOne 3).1]
      first | rw [(hBOne 0).2] | rw [(hBOne 1).2] | rw [(hBOne 2).2] | rw [(hBOne 3).2]
      norm_num; ring)
  · ext j; fin_cases j <;> (
      dsimp [contactQuarterDir, symRefContact, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue]
      rw [(hBSeventeen 0).1, (hBSeventeen 1).1, (hBSeventeen 2).1, (hBSeventeen 3).1]
      first | rw [(hBSeventeen 0).2] | rw [(hBSeventeen 1).2] | rw [(hBSeventeen 2).2] | rw [(hBSeventeen 3).2]
      norm_num; ring)
  · ext j; fin_cases j <;> (
      dsimp [contactQuarterDir, symRefContact, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue]
      rw [(hBFortyOne 0).1, (hBFortyOne 1).1, (hBFortyOne 2).1, (hBFortyOne 3).1]
      first | rw [(hBFortyOne 0).2] | rw [(hBFortyOne 1).2] | rw [(hBFortyOne 2).2] | rw [(hBFortyOne 3).2]
      norm_num; ring)
  · ext j; fin_cases j <;> (
      dsimp [contactQuarterDir, symRefContact, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue]
      rw [(hBFortyNine 0).1, (hBFortyNine 1).1, (hBFortyNine 2).1, (hBFortyNine 3).1]
      first | rw [(hBFortyNine 0).2] | rw [(hBFortyNine 1).2] | rw [(hBFortyNine 2).2] | rw [(hBFortyNine 3).2]
      norm_num; ring)
  · ext j; fin_cases j <;> (
      dsimp [contactQuarterDir, symRefContact, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue]
      rw [(hBFiftyFour 0).1, (hBFiftyFour 1).1, (hBFiftyFour 2).1, (hBFiftyFour 3).1]
      first | rw [(hBFiftyFour 0).2] | rw [(hBFiftyFour 1).2] | rw [(hBFiftyFour 2).2] | rw [(hBFiftyFour 3).2]
      norm_num; ring)
  · ext j; fin_cases j <;> (
      dsimp [contactQuarterDir, symRefContact, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue]
      rw [(hBSixtyEight 0).1, (hBSixtyEight 1).1, (hBSixtyEight 2).1, (hBSixtyEight 3).1]
      first | rw [(hBSixtyEight 0).2] | rw [(hBSixtyEight 1).2] | rw [(hBSixtyEight 2).2] | rw [(hBSixtyEight 3).2]
      norm_num; ring)
  · ext j; fin_cases j <;> (
      dsimp [contactQuarterDir, symRefContact, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue]
      rw [(hBSeventyFour 0).1, (hBSeventyFour 1).1, (hBSeventyFour 2).1, (hBSeventyFour 3).1]
      first | rw [(hBSeventyFour 0).2] | rw [(hBSeventyFour 1).2] | rw [(hBSeventyFour 2).2] | rw [(hBSeventyFour 3).2]
      norm_num; ring)

private lemma symRef_tipZero_perturbed_chords
    {PointPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {t δ : ℝ}
    (hδ : 0 ≤ δ) (hcTop : ∀ j : Fin 4, c j j = 1)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c j k - t| < δ)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u : Fin 4 → ℝ} (huAbs : ∀ r : Fin 4, |u r| ≤ 1)
    (hSup : ∀ y ∈ PointPool, (∑ r : Fin 4, u r * y r) ≤ ∑ r : Fin 4, u r * c 0 r) :
    0 ≤ u 0 ∧
    (1 - t) * (u 1 - u 0) ≤ 8 * δ ∧ (1 - t) * (-u 0) - t * u 1 ≤ 8 * δ ∧
    (1 - t) * (u 2 - u 0) ≤ 8 * δ ∧ (1 - t) * (-u 0) - t * u 2 ≤ 8 * δ ∧
    (1 - t) * (u 3 - u 0) ≤ 8 * δ ∧ (1 - t) * (-u 0) - t * u 3 ≤ 8 * δ := by
  have hBallRef : ∀ j k : Fin 4, k ≠ j → |c j k - symRefContact t j k| < δ := by
    intro j k hkj; rw [symRefContact_off t hkj]; exact hBall j k hkj
  obtain ⟨hLead, hC, hB⟩ := perturbed_support_chords_of_ball hδ hcTop (symRefContact_top t)
    hBallRef hChords huAbs hSup
  have hCOne := hC 1; have hBOne := hB 1
  have hCTwo := hC 2; have hBTwo := hB 2
  have hCThree := hC 3; have hBThree := hB 3
  simp only [Fin.sum_univ_four, symRefContact, stdBasis, Fin.isValue, ↓reduceIte]
    at hCOne hBOne hCTwo hBTwo hCThree hBThree
  norm_num at hCOne hBOne hCTwo hBTwo hCThree hBThree
  exact ⟨hLead, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma symRef_tipOne_perturbed_chords
    {PointPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {t δ : ℝ}
    (hδ : 0 ≤ δ) (hcTop : ∀ j : Fin 4, c j j = 1)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c j k - t| < δ)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u : Fin 4 → ℝ} (huAbs : ∀ r : Fin 4, |u r| ≤ 1)
    (hSup : ∀ y ∈ PointPool, (∑ r : Fin 4, u r * y r) ≤ ∑ r : Fin 4, u r * c 1 r) :
    0 ≤ u 1 ∧
    (1 - t) * (u 0 - u 1) ≤ 8 * δ ∧ (1 - t) * (-u 1) - t * u 0 ≤ 8 * δ ∧
    (1 - t) * (u 2 - u 1) ≤ 8 * δ ∧ (1 - t) * (-u 1) - t * u 2 ≤ 8 * δ ∧
    (1 - t) * (u 3 - u 1) ≤ 8 * δ ∧ (1 - t) * (-u 1) - t * u 3 ≤ 8 * δ := by
  have hBallRef : ∀ j k : Fin 4, k ≠ j → |c j k - symRefContact t j k| < δ := by
    intro j k hkj; rw [symRefContact_off t hkj]; exact hBall j k hkj
  obtain ⟨hLead, hC, hB⟩ := perturbed_support_chords_of_ball hδ hcTop (symRefContact_top t)
    hBallRef hChords huAbs hSup
  have hCZero := hC 0; have hBZero := hB 0
  have hCTwo := hC 2; have hBTwo := hB 2
  have hCThree := hC 3; have hBThree := hB 3
  simp only [Fin.sum_univ_four, symRefContact, stdBasis, Fin.isValue, ↓reduceIte]
    at hCZero hBZero hCTwo hBTwo hCThree hBThree
  norm_num at hCZero hBZero hCTwo hBTwo hCThree hBThree
  exact ⟨hLead, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma quarter_ray_approx_of_farkas
    {PointPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hcTop : ∀ j : Fin 4, c j j = 1)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c j k - (1 / 4 : ℝ)| < δ)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u : Fin 4 → ℝ} (huAbs : ∀ r : Fin 4, |u r| ≤ 1) :
    ((∀ y ∈ PointPool, (∑ r : Fin 4, u r * y r) ≤ ∑ r : Fin 4, u r * c 0 r) →
      (0 ≤ ∑ r : Fin 4, u r * contactQuarterDir c ⟨1, by decide⟩ r) →
      ∀ k : Fin 4, |u k - (![(1 : ℝ), 1, 1, 1] : Fin 4 → ℝ) k * u 0| ≤ 120 * δ) ∧
    ((∀ y ∈ PointPool, (∑ r : Fin 4, u r * y r) ≤ ∑ r : Fin 4, u r * c 0 r) →
      (0 ≤ ∑ r : Fin 4, u r * contactQuarterDir c ⟨41, by decide⟩ r) →
      ∀ k : Fin 4, |u k - (![(1 : ℝ), 1, 1, -3] : Fin 4 → ℝ) k * u 0| ≤ 120 * δ) ∧
    ((∀ y ∈ PointPool, (∑ r : Fin 4, u r * y r) ≤ ∑ r : Fin 4, u r * c 0 r) →
      (0 ≤ ∑ r : Fin 4, u r * contactQuarterDir c ⟨68, by decide⟩ r) →
      ∀ k : Fin 4, |u k - (![(1 : ℝ), -3, 1, 1] : Fin 4 → ℝ) k * u 0| ≤ 120 * δ) ∧
    ((∀ y ∈ PointPool, (∑ r : Fin 4, u r * y r) ≤ ∑ r : Fin 4, u r * c 0 r) →
      (0 ≤ ∑ r : Fin 4, u r * contactQuarterDir c ⟨74, by decide⟩ r) →
      ∀ k : Fin 4, |u k - (![(1 : ℝ), 1, -3, 1] : Fin 4 → ℝ) k * u 0| ≤ 120 * δ) ∧
    ((∀ y ∈ PointPool, (∑ r : Fin 4, u r * y r) ≤ ∑ r : Fin 4, u r * c 1 r) →
      (0 ≤ ∑ r : Fin 4, u r * contactQuarterDir c ⟨17, by decide⟩ r) →
      ∀ k : Fin 4, |u k - (![(-3 : ℝ), 1, 1, 1] : Fin 4 → ℝ) k * u 1| ≤ 120 * δ) := by
  have hBallRef : ∀ j k : Fin 4, k ≠ j → |c j k - symRefContact (1 / 4 : ℝ) j k| < δ := by
    intro j k hkj; rw [symRefContact_off (1 / 4 : ℝ) hkj]; exact hBall j k hkj
  obtain ⟨hDirOne, hDirSeventeen, hDirFortyOne, _, _, hDirSixtyEight, hDirSeventyFour⟩ :=
    symRefContact_selected_dirs (1 / 4 : ℝ)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hSup hDir k
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ :=
      symRef_tipZero_perturbed_chords hδ hcTop hBall hChords huAbs hSup
    have hDP := perturbed_contactQuarterDir_lower_of_ball hδ hcTop
      (symRefContact_top (1 / 4 : ℝ)) hBallRef huAbs hDir
    rw [hDirOne, Fin.sum_univ_four] at hDP; dsimp at hDP
    norm_num at hAHi hALo hBHi hBLo hCHi hCLo hDP
    fin_cases k <;> dsimp <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hSup hDir k
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ :=
      symRef_tipZero_perturbed_chords hδ hcTop hBall hChords huAbs hSup
    have hDP := perturbed_contactQuarterDir_lower_of_ball hδ hcTop
      (symRefContact_top (1 / 4 : ℝ)) hBallRef huAbs hDir
    rw [hDirFortyOne, Fin.sum_univ_four] at hDP; dsimp at hDP
    norm_num at hAHi hALo hBHi hBLo hCHi hCLo hDP
    fin_cases k <;> dsimp <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hSup hDir k
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ :=
      symRef_tipZero_perturbed_chords hδ hcTop hBall hChords huAbs hSup
    have hDP := perturbed_contactQuarterDir_lower_of_ball hδ hcTop
      (symRefContact_top (1 / 4 : ℝ)) hBallRef huAbs hDir
    rw [hDirSixtyEight, Fin.sum_univ_four] at hDP; dsimp at hDP
    norm_num at hAHi hALo hBHi hBLo hCHi hCLo hDP
    fin_cases k <;> dsimp <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hSup hDir k
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ :=
      symRef_tipZero_perturbed_chords hδ hcTop hBall hChords huAbs hSup
    have hDP := perturbed_contactQuarterDir_lower_of_ball hδ hcTop
      (symRefContact_top (1 / 4 : ℝ)) hBallRef huAbs hDir
    rw [hDirSeventyFour, Fin.sum_univ_four] at hDP; dsimp at hDP
    norm_num at hAHi hALo hBHi hBLo hCHi hCLo hDP
    fin_cases k <;> dsimp <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hSup hDir k
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ :=
      symRef_tipOne_perturbed_chords hδ hcTop hBall hChords huAbs hSup
    have hDP := perturbed_contactQuarterDir_lower_of_ball hδ hcTop
      (symRefContact_top (1 / 4 : ℝ)) hBallRef huAbs hDir
    rw [hDirSeventeen, Fin.sum_univ_four] at hDP; dsimp at hDP
    norm_num at hAHi hALo hBHi hBLo hCHi hCLo hDP
    fin_cases k <;> dsimp <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **General `12`-Dimensional Open `ℓ_∞`-Ball Around `t = 1 / 4` (`256 / 189 > 1`)**:
No `12`-dimensional contact matrix `c` (`c j j = 1`) with `|c j k - 1 / 4| < 1 / 4194304` (`k ≠ j`)
admits a Subcase-2b polar certificate (without `S_4` permutations). -/
theorem not_hasSubcaseTwoBPolarCertificate_of_general_quarter_ball
    {c : Fin 4 → (Fin 4 → ℝ)}
    (hcBall : ∀ j k : Fin 4, k ≠ j → |c j k - (1 / 4 : ℝ)| < (1 / 4194304 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  rintro ⟨hcTop, _, _, PointPool, PolarPool, hCube, hChords, hPolar, hMaxDet, _, _, hBlocks⟩
  let δ : ℝ := 1 / 4194304
  let η : ℝ := 120 * δ
  have hδ : 0 ≤ δ := by dsimp [δ]; norm_num
  have hη : 0 ≤ η := by dsimp [η, δ]; norm_num
  have hηSmall : η ≤ (1 / 1000 : ℝ) := by dsimp [η, δ]; norm_num
  have hRefTop := symRefContact_top (1 / 4 : ℝ)
  have hRefCube := symRefContact_cube (t := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hBallRef : ∀ j k : Fin 4, k ≠ j → |c j k - symRefContact (1 / 4 : ℝ) j k| < δ := by
    intro j k hkj; rw [symRefContact_off (1 / 4 : ℝ) hkj]; exact hcBall j k hkj
  obtain ⟨uCorner, huCornerMem, yCorner, hyCornerMem, hSupCorner, hDirCorner, hWidCorner⟩ :=
    hBlocks 0 ⟨1, by decide⟩
  obtain ⟨uEdge, huEdgeMem, yEdge, hyEdgeMem, hSupEdge, hDirEdge, hWidEdge⟩ :=
    hBlocks 0 ⟨41, by decide⟩
  obtain ⟨uAdjFirst, huAdjFirstMem, yAdjFirst, hyAdjFirstMem, hSupAdjFirst, hDirAdjFirst,
    hWidAdjFirst⟩ := hBlocks 0 ⟨68, by decide⟩
  obtain ⟨uAdjSecond, huAdjSecondMem, yAdjSecond, hyAdjSecondMem, hSupAdjSecond, hDirAdjSecond,
    hWidAdjSecond⟩ := hBlocks 0 ⟨74, by decide⟩
  obtain ⟨uTipOne, huTipOneMem, yTipOne, hyTipOneMem, hSupTipOne, hDirTipOne, hWidTipOne⟩ :=
    hBlocks 1 ⟨17, by decide⟩
  have hAbsCorner := polar_coord_abs_le_one hChords hPolar huCornerMem
  have hAbsEdge := polar_coord_abs_le_one hChords hPolar huEdgeMem
  have hAbsAdjFirst := polar_coord_abs_le_one hChords hPolar huAdjFirstMem
  have hAbsAdjSecond := polar_coord_abs_le_one hChords hPolar huAdjSecondMem
  have hAbsTipOne := polar_coord_abs_le_one hChords hPolar huTipOneMem
  have hRayCorner := (quarter_ray_approx_of_farkas hδ hcTop hcBall hChords hAbsCorner).1
    hSupCorner hDirCorner
  have hRayEdge := (quarter_ray_approx_of_farkas hδ hcTop hcBall hChords hAbsEdge).2.1
    hSupEdge hDirEdge
  have hRayAdjFirst := (quarter_ray_approx_of_farkas hδ hcTop hcBall hChords hAbsAdjFirst).2.2.1
    hSupAdjFirst hDirAdjFirst
  have hRayAdjSecond := (quarter_ray_approx_of_farkas hδ hcTop hcBall hChords hAbsAdjSecond).2.2.2.1
    hSupAdjSecond hDirAdjSecond
  have hRayTipOne := (quarter_ray_approx_of_farkas hδ hcTop hcBall hChords hAbsTipOne).2.2.2.2
    hSupTipOne hDirTipOne
  have hLeadCornerNonneg := (symRef_tipZero_perturbed_chords hδ hcTop hcBall hChords hAbsCorner hSupCorner).1
  have hLeadEdgeNonneg := (symRef_tipZero_perturbed_chords hδ hcTop hcBall hChords hAbsEdge hSupEdge).1
  have hLeadAdjFirstNonneg := (symRef_tipZero_perturbed_chords hδ hcTop hcBall hChords hAbsAdjFirst hSupAdjFirst).1
  have hLeadAdjSecondNonneg := (symRef_tipZero_perturbed_chords hδ hcTop hcBall hChords hAbsAdjSecond hSupAdjSecond).1
  have hLeadTipOneNonneg := (symRef_tipOne_perturbed_chords hδ hcTop hcBall hChords hAbsTipOne hSupTipOne).1
  have hEdgePre := lead_coord_ge_one_thirteenth_of_ray_approx hCube hChords hyEdgeMem
    hLeadEdgeNonneg hηSmall (fun k => by fin_cases k <;> norm_num) hRayEdge hWidEdge
  have hAdjFirstPre := lead_coord_ge_one_thirteenth_of_ray_approx hCube hChords hyAdjFirstMem
    hLeadAdjFirstNonneg hηSmall (fun k => by fin_cases k <;> norm_num) hRayAdjFirst hWidAdjFirst
  have hAdjSecondPre := lead_coord_ge_one_thirteenth_of_ray_approx hCube hChords hyAdjSecondMem
    hLeadAdjSecondNonneg hηSmall (fun k => by fin_cases k <;> norm_num) hRayAdjSecond hWidAdjSecond
  have hTipOnePre := lead_coord_ge_one_thirteenth_of_ray_approx hCube hChords hyTipOneMem
    hLeadTipOneNonneg hηSmall (fun k => by fin_cases k <;> norm_num) hRayTipOne hWidTipOne
  -- `uCorner 0 ≥ 57 / 100`:
  have hCornerLo : (57 / 100 : ℝ) ≤ uCorner 0 := by
    have hW := lead_coord_mul_width_ge hδ hη hcTop hRefTop hRefCube hBallRef hCube hyCornerMem
      hAbsCorner hLeadCornerNonneg hRayCorner hWidCorner (widthBound := 7 / 4) (by
        have hyZ := (hCube yCorner hyCornerMem 0).1
        have hyO := (hCube yCorner hyCornerMem 1).1
        have hyTw := (hCube yCorner hyCornerMem 2).1
        have hyTh := (hCube yCorner hyCornerMem 3).1
        simp only [Fin.sum_univ_four, symRefContact, Fin.isValue, ↓reduceIte]
        norm_num; linarith)
    dsimp [η, δ] at hW; norm_num at hW; linarith
  -- Halfspace bounds on `PointPool`:
  have hHalfEdge : ∀ y ∈ PointPool, y 0 + y 1 + y 2 - 3 * y 3 ≤ 3 / 4 + 52 * (δ + η) := by
    intro y hy
    have hH := perturbed_halfspace_of_ray_approx hδ hη hcTop hRefTop hRefCube hBallRef hCube
      hAbsEdge hEdgePre hRayEdge hSupEdge hy
    simp only [Fin.sum_univ_four, symRefContact, Fin.isValue, ↓reduceIte] at hH
    dsimp [η, δ] at hH ⊢; norm_num at hH ⊢; linarith
  have hHalfAdjFirst : ∀ y ∈ PointPool, y 0 - 3 * y 1 + y 2 + y 3 ≤ 3 / 4 + 52 * (δ + η) := by
    intro y hy
    have hH := perturbed_halfspace_of_ray_approx hδ hη hcTop hRefTop hRefCube hBallRef hCube
      hAbsAdjFirst hAdjFirstPre hRayAdjFirst hSupAdjFirst hy
    simp only [Fin.sum_univ_four, symRefContact, Fin.isValue, ↓reduceIte] at hH
    dsimp [η, δ] at hH ⊢; norm_num at hH ⊢; linarith
  have hHalfAdjSecond : ∀ y ∈ PointPool, y 0 + y 1 - 3 * y 2 + y 3 ≤ 3 / 4 + 52 * (δ + η) := by
    intro y hy
    have hH := perturbed_halfspace_of_ray_approx hδ hη hcTop hRefTop hRefCube hBallRef hCube
      hAbsAdjSecond hAdjSecondPre hRayAdjSecond hSupAdjSecond hy
    simp only [Fin.sum_univ_four, symRefContact, Fin.isValue, ↓reduceIte] at hH
    dsimp [η, δ] at hH ⊢; norm_num at hH ⊢; linarith
  have hHalfTipOne : ∀ y ∈ PointPool, -3 * y 0 + y 1 + y 2 + y 3 ≤ 3 / 4 + 52 * (δ + η) := by
    intro y hy
    have hH := perturbed_halfspace_of_ray_approx hδ hη hcTop hRefTop hRefCube hBallRef hCube
      hAbsTipOne hTipOnePre hRayTipOne hSupTipOne hy
    simp only [Fin.sum_univ_four, symRefContact, Fin.isValue, ↓reduceIte] at hH
    dsimp [η, δ] at hH ⊢; norm_num at hH ⊢; linarith
  -- `33 / 100 ≤ uEdge 0, uAdjFirst 0, uAdjSecond 0`:
  have hEdgeLo : (33 / 100 : ℝ) ≤ uEdge 0 := by
    have hW := lead_coord_mul_width_ge hδ hη hcTop hRefTop hRefCube hBallRef hCube hyEdgeMem
      hAbsEdge hLeadEdgeNonneg hRayEdge hWidEdge (widthBound := 3 + 156 * (δ + η)) (by
        have hA := hHalfAdjFirst yEdge hyEdgeMem
        have hB := hHalfAdjSecond yEdge hyEdgeMem
        have hC := hHalfTipOne yEdge hyEdgeMem
        simp only [Fin.sum_univ_four, symRefContact, Fin.isValue, ↓reduceIte]
        dsimp [η, δ] at hA hB hC ⊢; norm_num at hA hB hC ⊢; linarith)
    dsimp [η, δ] at hW; norm_num at hW; linarith
  have hAdjFirstLo : (33 / 100 : ℝ) ≤ uAdjFirst 0 := by
    have hW := lead_coord_mul_width_ge hδ hη hcTop hRefTop hRefCube hBallRef hCube hyAdjFirstMem
      hAbsAdjFirst hLeadAdjFirstNonneg hRayAdjFirst hWidAdjFirst (widthBound := 3 + 156 * (δ + η)) (by
        have hA := hHalfEdge yAdjFirst hyAdjFirstMem
        have hB := hHalfAdjSecond yAdjFirst hyAdjFirstMem
        have hC := hHalfTipOne yAdjFirst hyAdjFirstMem
        simp only [Fin.sum_univ_four, symRefContact, Fin.isValue, ↓reduceIte]
        dsimp [η, δ] at hA hB hC ⊢; norm_num at hA hB hC ⊢; linarith)
    dsimp [η, δ] at hW; norm_num at hW; linarith
  have hAdjSecondLo : (33 / 100 : ℝ) ≤ uAdjSecond 0 := by
    have hW := lead_coord_mul_width_ge hδ hη hcTop hRefTop hRefCube hBallRef hCube hyAdjSecondMem
      hAbsAdjSecond hLeadAdjSecondNonneg hRayAdjSecond hWidAdjSecond (widthBound := 3 + 156 * (δ + η)) (by
        have hA := hHalfEdge yAdjSecond hyAdjSecondMem
        have hB := hHalfAdjFirst yAdjSecond hyAdjSecondMem
        have hC := hHalfTipOne yAdjSecond hyAdjSecondMem
        simp only [Fin.sum_univ_four, symRefContact, Fin.isValue, ↓reduceIte]
        dsimp [η, δ] at hA hB hC ⊢; norm_num at hA hB hC ⊢; linarith)
    dsimp [η, δ] at hW; norm_num at hW; linarith
  -- Compare actual `4 × 4` determinant with ideal ray matrix determinant via `abs_det_four_sub_le`:
  let idCorner : Fin 4 → ℝ := fun k => (![(1 : ℝ), 1, 1, 1] : Fin 4 → ℝ) k * uCorner 0
  let idEdge : Fin 4 → ℝ := fun k => (![(1 : ℝ), 1, 1, -3] : Fin 4 → ℝ) k * uEdge 0
  let idAdjFirst : Fin 4 → ℝ := fun k => (![(1 : ℝ), -3, 1, 1] : Fin 4 → ℝ) k * uAdjFirst 0
  let idAdjSecond : Fin 4 → ℝ := fun k => (![(1 : ℝ), 1, -3, 1] : Fin 4 → ℝ) k * uAdjSecond 0
  have hLip := abs_det_four_sub_le (idA := idCorner) (idB := idEdge)
    (idC := idAdjFirst) (idD := idAdjSecond) hη
    (fun k => le_trans (hAbsCorner k) (by norm_num))
    (fun k => le_trans (hAbsEdge k) (by norm_num))
    (fun k => le_trans (hAbsAdjFirst k) (by norm_num))
    (fun k => le_trans (hAbsAdjSecond k) (by norm_num))
    (fun k => by
      change |((![(1 : ℝ), 1, 1, 1] : Fin 4 → ℝ) k) * uCorner 0| ≤ 3
      rw [abs_mul]; fin_cases k <;> { dsimp; norm_num; linarith [hAbsCorner 0] })
    (fun k => by
      change |((![(1 : ℝ), 1, 1, -3] : Fin 4 → ℝ) k) * uEdge 0| ≤ 3
      rw [abs_mul]; fin_cases k <;> { dsimp; norm_num; linarith [hAbsEdge 0] })
    (fun k => by
      change |((![(1 : ℝ), -3, 1, 1] : Fin 4 → ℝ) k) * uAdjFirst 0| ≤ 3
      rw [abs_mul]; fin_cases k <;> { dsimp; norm_num; linarith [hAbsAdjFirst 0] })
    (fun k => by
      change |((![(1 : ℝ), 1, -3, 1] : Fin 4 → ℝ) k) * uAdjSecond 0| ≤ 3
      rw [abs_mul]; fin_cases k <;> { dsimp; norm_num; linarith [hAbsAdjSecond 0] })
    hRayCorner hRayEdge hRayAdjFirst hRayAdjSecond
  have hIdEval : (Matrix.of ![idCorner, idEdge, idAdjFirst, idAdjSecond]).det =
      -64 * (uCorner 0 * uEdge 0 * uAdjFirst 0 * uAdjSecond 0) := by
    rw [ball_det_four_rows_eq]; dsimp [ballDetThreeCols, idCorner, idEdge, idAdjFirst, idAdjSecond]
    ring
  have hPairFirst : (1881 / 10000 : ℝ) ≤ uCorner 0 * uEdge 0 := by
    nlinarith only [hCornerLo, hEdgeLo]
  have hPairSecond : (1089 / 10000 : ℝ) ≤ uAdjFirst 0 * uAdjSecond 0 := by
    nlinarith only [hAdjFirstLo, hAdjSecondLo]
  have hProdGe : (2 / 100 : ℝ) ≤ uCorner 0 * uEdge 0 * uAdjFirst 0 * uAdjSecond 0 := by
    have hSub : (2 / 100 : ℝ) ≤ (uCorner 0 * uEdge 0) * (uAdjFirst 0 * uAdjSecond 0) := by
      nlinarith only [hPairFirst, hPairSecond]
    linarith only [hSub]
  have hDetMax : |(Matrix.of ![uCorner, uEdge, uAdjFirst, uAdjSecond]).det| ≤ 1 := by
    refine hMaxDet ![uCorner, uEdge, uAdjFirst, uAdjSecond] fun idx => ?_
    fin_cases idx <;> assumption
  have hLipHi := (abs_le.mp hLip).2
  have hDetLo := (abs_le.mp hDetMax).1
  rw [hIdEval] at hLipHi
  dsimp [η, δ] at hLipHi
  linarith only [hProdGe, hLipHi, hDetLo]

/-- Unconditional `H_4 ≤ 91` on the `12`-dimensional open `ℓ_∞`-ball around `t = 1 / 4`. -/
theorem coveredBySmallerHomothets_ninety_one_of_general_quarter_ball
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hcBall : ∀ j k : Fin 4, k ≠ j → |c j k - (1 / 4 : ℝ)| < (1 / 4194304 : ℝ)) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_general_quarter_ball hcBall
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

private lemma third_ray_approx_of_farkas
    {PointPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hcTop : ∀ j : Fin 4, c j j = 1)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c j k - (1 / 3 : ℝ)| < δ)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u : Fin 4 → ℝ} (huAbs : ∀ r : Fin 4, |u r| ≤ 1) :
    ((∀ y ∈ PointPool, (∑ r : Fin 4, u r * y r) ≤ ∑ r : Fin 4, u r * c 0 r) →
      (0 ≤ ∑ r : Fin 4, u r * contactQuarterDir c ⟨41, by decide⟩ r) →
      ∀ k : Fin 4, |u k - (![(1 : ℝ), 1, 1, -2] : Fin 4 → ℝ) k * u 0| ≤ 168 * δ) ∧
    ((∀ y ∈ PointPool, (∑ r : Fin 4, u r * y r) ≤ ∑ r : Fin 4, u r * c 0 r) →
      (0 ≤ ∑ r : Fin 4, u r * contactQuarterDir c ⟨68, by decide⟩ r) →
      ∀ k : Fin 4, |u k - (![(1 : ℝ), -2, 1, 1] : Fin 4 → ℝ) k * u 0| ≤ 168 * δ) ∧
    ((∀ y ∈ PointPool, (∑ r : Fin 4, u r * y r) ≤ ∑ r : Fin 4, u r * c 0 r) →
      (0 ≤ ∑ r : Fin 4, u r * contactQuarterDir c ⟨74, by decide⟩ r) →
      ∀ k : Fin 4, |u k - (![(1 : ℝ), 1, -2, 1] : Fin 4 → ℝ) k * u 0| ≤ 168 * δ) ∧
    ((∀ y ∈ PointPool, (∑ r : Fin 4, u r * y r) ≤ ∑ r : Fin 4, u r * c 1 r) →
      (0 ≤ ∑ r : Fin 4, u r * contactQuarterDir c ⟨17, by decide⟩ r) →
      ∀ k : Fin 4, |u k - (![(-2 : ℝ), 1, 1, 1] : Fin 4 → ℝ) k * u 1| ≤ 168 * δ) ∧
    ((∀ y ∈ PointPool, (∑ r : Fin 4, u r * y r) ≤ ∑ r : Fin 4, u r * c 0 r) →
      (0 ≤ ∑ r : Fin 4, u r * contactQuarterDir c ⟨54, by decide⟩ r) →
      ∀ k : Fin 4, |u k - (![(1 : ℝ), -2, 1, -2] : Fin 4 → ℝ) k * u 0| ≤ 168 * δ) ∧
    ((∀ y ∈ PointPool, (∑ r : Fin 4, u r * y r) ≤ ∑ r : Fin 4, u r * c 1 r) →
      (0 ≤ ∑ r : Fin 4, u r * contactQuarterDir c ⟨49, by decide⟩ r) →
      ∀ k : Fin 4, |u k - (![(-2 : ℝ), 1, -2, 1] : Fin 4 → ℝ) k * u 1| ≤ 168 * δ) := by
  have hBallRef : ∀ j k : Fin 4, k ≠ j → |c j k - symRefContact (1 / 3 : ℝ) j k| < δ := by
    intro j k hkj; rw [symRefContact_off (1 / 3 : ℝ) hkj]; exact hBall j k hkj
  obtain ⟨_, hDirSeventeen, hDirFortyOne, hDirFortyNine, hDirFiftyFour, hDirSixtyEight,
    hDirSeventyFour⟩ := symRefContact_selected_dirs (1 / 3 : ℝ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hSup hDir k
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ :=
      symRef_tipZero_perturbed_chords hδ hcTop hBall hChords huAbs hSup
    have hDP := perturbed_contactQuarterDir_lower_of_ball hδ hcTop
      (symRefContact_top (1 / 3 : ℝ)) hBallRef huAbs hDir
    rw [hDirFortyOne, Fin.sum_univ_four] at hDP; dsimp at hDP
    norm_num at hAHi hALo hBHi hBLo hCHi hCLo hDP
    fin_cases k <;> dsimp <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hSup hDir k
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ :=
      symRef_tipZero_perturbed_chords hδ hcTop hBall hChords huAbs hSup
    have hDP := perturbed_contactQuarterDir_lower_of_ball hδ hcTop
      (symRefContact_top (1 / 3 : ℝ)) hBallRef huAbs hDir
    rw [hDirSixtyEight, Fin.sum_univ_four] at hDP; dsimp at hDP
    norm_num at hAHi hALo hBHi hBLo hCHi hCLo hDP
    fin_cases k <;> dsimp <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hSup hDir k
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ :=
      symRef_tipZero_perturbed_chords hδ hcTop hBall hChords huAbs hSup
    have hDP := perturbed_contactQuarterDir_lower_of_ball hδ hcTop
      (symRefContact_top (1 / 3 : ℝ)) hBallRef huAbs hDir
    rw [hDirSeventyFour, Fin.sum_univ_four] at hDP; dsimp at hDP
    norm_num at hAHi hALo hBHi hBLo hCHi hCLo hDP
    fin_cases k <;> dsimp <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hSup hDir k
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ :=
      symRef_tipOne_perturbed_chords hδ hcTop hBall hChords huAbs hSup
    have hDP := perturbed_contactQuarterDir_lower_of_ball hδ hcTop
      (symRefContact_top (1 / 3 : ℝ)) hBallRef huAbs hDir
    rw [hDirSeventeen, Fin.sum_univ_four] at hDP; dsimp at hDP
    norm_num at hAHi hALo hBHi hBLo hCHi hCLo hDP
    fin_cases k <;> dsimp <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hSup hDir k
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ :=
      symRef_tipZero_perturbed_chords hδ hcTop hBall hChords huAbs hSup
    have hDP := perturbed_contactQuarterDir_lower_of_ball hδ hcTop
      (symRefContact_top (1 / 3 : ℝ)) hBallRef huAbs hDir
    rw [hDirFiftyFour, Fin.sum_univ_four] at hDP; dsimp at hDP
    norm_num at hAHi hALo hBHi hBLo hCHi hCLo hDP
    fin_cases k <;> dsimp <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hSup hDir k
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ :=
      symRef_tipOne_perturbed_chords hδ hcTop hBall hChords huAbs hSup
    have hDP := perturbed_contactQuarterDir_lower_of_ball hδ hcTop
      (symRefContact_top (1 / 3 : ℝ)) hBallRef huAbs hDir
    rw [hDirFortyNine, Fin.sum_univ_four] at hDP; dsimp at hDP
    norm_num at hAHi hALo hBHi hBLo hCHi hCLo hDP
    fin_cases k <;> dsimp <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **General `12`-Dimensional Open `ℓ_∞`-Ball Around `t = 1 / 3` (`27 / 16 > 1`)**:
No `12`-dimensional contact matrix `c` (`c j j = 1`) with `|c j k - 1 / 3| < 1 / 4194304` (`k ≠ j`)
admits a Subcase-2b polar certificate (without `S_4` permutations). -/
theorem not_hasSubcaseTwoBPolarCertificate_of_general_third_ball
    {c : Fin 4 → (Fin 4 → ℝ)}
    (hcBall : ∀ j k : Fin 4, k ≠ j → |c j k - (1 / 3 : ℝ)| < (1 / 4194304 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  rintro ⟨hcTop, _, _, PointPool, PolarPool, hCube, hChords, hPolar, hMaxDet, _, _, hBlocks⟩
  let δ : ℝ := 1 / 4194304
  let η : ℝ := 168 * δ
  have hδ : 0 ≤ δ := by dsimp [δ]; norm_num
  have hη : 0 ≤ η := by dsimp [η, δ]; norm_num
  have hηSmall : η ≤ (1 / 1000 : ℝ) := by dsimp [η, δ]; norm_num
  have hRefTop := symRefContact_top (1 / 3 : ℝ)
  have hRefCube := symRefContact_cube (t := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  have hBallRef : ∀ j k : Fin 4, k ≠ j → |c j k - symRefContact (1 / 3 : ℝ) j k| < δ := by
    intro j k hkj; rw [symRefContact_off (1 / 3 : ℝ) hkj]; exact hcBall j k hkj
  obtain ⟨uEdge, huEdgeMem, yEdge, hyEdgeMem, hSupEdge, hDirEdge, hWidEdge⟩ :=
    hBlocks 0 ⟨41, by decide⟩
  obtain ⟨uAdjFirst, huAdjFirstMem, yAdjFirst, hyAdjFirstMem, hSupAdjFirst, hDirAdjFirst,
    hWidAdjFirst⟩ := hBlocks 0 ⟨68, by decide⟩
  obtain ⟨uAdjSecond, huAdjSecondMem, yAdjSecond, hyAdjSecondMem, hSupAdjSecond, hDirAdjSecond,
    hWidAdjSecond⟩ := hBlocks 0 ⟨74, by decide⟩
  obtain ⟨uTipOne, huTipOneMem, yTipOne, hyTipOneMem, hSupTipOne, hDirTipOne, hWidTipOne⟩ :=
    hBlocks 1 ⟨17, by decide⟩
  obtain ⟨uDiagZero, huDiagZeroMem, yDiagZero, hyDiagZeroMem, hSupDiagZero, hDirDiagZero,
    hWidDiagZero⟩ := hBlocks 0 ⟨54, by decide⟩
  obtain ⟨uDiagOne, huDiagOneMem, yDiagOne, hyDiagOneMem, hSupDiagOne, hDirDiagOne,
    hWidDiagOne⟩ := hBlocks 1 ⟨49, by decide⟩
  have hAbsEdge := polar_coord_abs_le_one hChords hPolar huEdgeMem
  have hAbsAdjFirst := polar_coord_abs_le_one hChords hPolar huAdjFirstMem
  have hAbsAdjSecond := polar_coord_abs_le_one hChords hPolar huAdjSecondMem
  have hAbsTipOne := polar_coord_abs_le_one hChords hPolar huTipOneMem
  have hAbsDiagZero := polar_coord_abs_le_one hChords hPolar huDiagZeroMem
  have hAbsDiagOne := polar_coord_abs_le_one hChords hPolar huDiagOneMem
  have hRayEdge := (third_ray_approx_of_farkas hδ hcTop hcBall hChords hAbsEdge).1
    hSupEdge hDirEdge
  have hRayAdjFirst := (third_ray_approx_of_farkas hδ hcTop hcBall hChords hAbsAdjFirst).2.1
    hSupAdjFirst hDirAdjFirst
  have hRayAdjSecond := (third_ray_approx_of_farkas hδ hcTop hcBall hChords hAbsAdjSecond).2.2.1
    hSupAdjSecond hDirAdjSecond
  have hRayTipOne := (third_ray_approx_of_farkas hδ hcTop hcBall hChords hAbsTipOne).2.2.2.1
    hSupTipOne hDirTipOne
  have hRayDiagZero := (third_ray_approx_of_farkas hδ hcTop hcBall hChords hAbsDiagZero).2.2.2.2.1
    hSupDiagZero hDirDiagZero
  have hRayDiagOne := (third_ray_approx_of_farkas hδ hcTop hcBall hChords hAbsDiagOne).2.2.2.2.2
    hSupDiagOne hDirDiagOne
  have hLeadEdgeNonneg := (symRef_tipZero_perturbed_chords hδ hcTop hcBall hChords hAbsEdge hSupEdge).1
  have hLeadAdjFirstNonneg := (symRef_tipZero_perturbed_chords hδ hcTop hcBall hChords hAbsAdjFirst hSupAdjFirst).1
  have hLeadAdjSecondNonneg := (symRef_tipZero_perturbed_chords hδ hcTop hcBall hChords hAbsAdjSecond hSupAdjSecond).1
  have hLeadTipOneNonneg := (symRef_tipOne_perturbed_chords hδ hcTop hcBall hChords hAbsTipOne hSupTipOne).1
  have hLeadDiagZeroNonneg := (symRef_tipZero_perturbed_chords hδ hcTop hcBall hChords hAbsDiagZero hSupDiagZero).1
  have hLeadDiagOneNonneg := (symRef_tipOne_perturbed_chords hδ hcTop hcBall hChords hAbsDiagOne hSupDiagOne).1
  have hEdgePre := lead_coord_ge_one_thirteenth_of_ray_approx hCube hChords hyEdgeMem
    hLeadEdgeNonneg hηSmall (fun k => by fin_cases k <;> norm_num) hRayEdge hWidEdge
  have hAdjFirstPre := lead_coord_ge_one_thirteenth_of_ray_approx hCube hChords hyAdjFirstMem
    hLeadAdjFirstNonneg hηSmall (fun k => by fin_cases k <;> norm_num) hRayAdjFirst hWidAdjFirst
  have hAdjSecondPre := lead_coord_ge_one_thirteenth_of_ray_approx hCube hChords hyAdjSecondMem
    hLeadAdjSecondNonneg hηSmall (fun k => by fin_cases k <;> norm_num) hRayAdjSecond hWidAdjSecond
  have hTipOnePre := lead_coord_ge_one_thirteenth_of_ray_approx hCube hChords hyTipOneMem
    hLeadTipOneNonneg hηSmall (fun k => by fin_cases k <;> norm_num) hRayTipOne hWidTipOne
  have hDiagZeroPre := lead_coord_ge_one_thirteenth_of_ray_approx hCube hChords hyDiagZeroMem
    hLeadDiagZeroNonneg hηSmall (fun k => by fin_cases k <;> norm_num) hRayDiagZero hWidDiagZero
  have hDiagOnePre := lead_coord_ge_one_thirteenth_of_ray_approx hCube hChords hyDiagOneMem
    hLeadDiagOneNonneg hηSmall (fun k => by fin_cases k <;> norm_num) hRayDiagOne hWidDiagOne
  -- Perturbed halfspace bounds across `PointPool`:
  have hHalfEdge : ∀ y ∈ PointPool, y 0 + y 1 + y 2 - 2 * y 3 ≤ 1 + 52 * (δ + η) := by
    intro y hy
    have hH := perturbed_halfspace_of_ray_approx hδ hη hcTop hRefTop hRefCube hBallRef hCube
      hAbsEdge hEdgePre hRayEdge hSupEdge hy
    simp only [Fin.sum_univ_four, symRefContact, Fin.isValue, ↓reduceIte] at hH
    dsimp [η, δ] at hH ⊢; norm_num at hH ⊢; linarith
  have hHalfAdjFirst : ∀ y ∈ PointPool, y 0 - 2 * y 1 + y 2 + y 3 ≤ 1 + 52 * (δ + η) := by
    intro y hy
    have hH := perturbed_halfspace_of_ray_approx hδ hη hcTop hRefTop hRefCube hBallRef hCube
      hAbsAdjFirst hAdjFirstPre hRayAdjFirst hSupAdjFirst hy
    simp only [Fin.sum_univ_four, symRefContact, Fin.isValue, ↓reduceIte] at hH
    dsimp [η, δ] at hH ⊢; norm_num at hH ⊢; linarith
  have hHalfAdjSecond : ∀ y ∈ PointPool, y 0 + y 1 - 2 * y 2 + y 3 ≤ 1 + 52 * (δ + η) := by
    intro y hy
    have hH := perturbed_halfspace_of_ray_approx hδ hη hcTop hRefTop hRefCube hBallRef hCube
      hAbsAdjSecond hAdjSecondPre hRayAdjSecond hSupAdjSecond hy
    simp only [Fin.sum_univ_four, symRefContact, Fin.isValue, ↓reduceIte] at hH
    dsimp [η, δ] at hH ⊢; norm_num at hH ⊢; linarith
  have hHalfTipOne : ∀ y ∈ PointPool, -2 * y 0 + y 1 + y 2 + y 3 ≤ 1 + 52 * (δ + η) := by
    intro y hy
    have hH := perturbed_halfspace_of_ray_approx hδ hη hcTop hRefTop hRefCube hBallRef hCube
      hAbsTipOne hTipOnePre hRayTipOne hSupTipOne hy
    simp only [Fin.sum_univ_four, symRefContact, Fin.isValue, ↓reduceIte] at hH
    dsimp [η, δ] at hH ⊢; norm_num at hH ⊢; linarith
  have hHalfDiagZero : ∀ y ∈ PointPool, y 0 - 2 * y 1 + y 2 - 2 * y 3 ≤ 52 * (δ + η) := by
    intro y hy
    have hH := perturbed_halfspace_of_ray_approx hδ hη hcTop hRefTop hRefCube hBallRef hCube
      hAbsDiagZero hDiagZeroPre hRayDiagZero hSupDiagZero hy
    simp only [Fin.sum_univ_four, symRefContact, Fin.isValue, ↓reduceIte] at hH
    dsimp [η, δ] at hH ⊢; norm_num at hH ⊢; linarith
  have hHalfDiagOne : ∀ y ∈ PointPool, -2 * y 0 + y 1 - 2 * y 2 + y 3 ≤ 52 * (δ + η) := by
    intro y hy
    have hH := perturbed_halfspace_of_ray_approx hδ hη hcTop hRefTop hRefCube hBallRef hCube
      hAbsDiagOne hDiagOnePre hRayDiagOne hSupDiagOne hy
    simp only [Fin.sum_univ_four, symRefContact, Fin.isValue, ↓reduceIte] at hH
    dsimp [η, δ] at hH ⊢; norm_num at hH ⊢; linarith
  -- Pairwise halfspace sums give `49 / 100 ≤ lead coord` for all four `[1, 1, 1, -2]`-type rays:
  have hEdgeLo : (49 / 100 : ℝ) ≤ uEdge 0 := by
    have hW := lead_coord_mul_width_ge hδ hη hcTop hRefTop hRefCube hBallRef hCube hyEdgeMem
      hAbsEdge hLeadEdgeNonneg hRayEdge hWidEdge (widthBound := 2 + 104 * (δ + η)) (by
        have hA := hHalfDiagOne yEdge hyEdgeMem
        have hB := hHalfAdjFirst yEdge hyEdgeMem
        simp only [Fin.sum_univ_four, symRefContact, Fin.isValue, ↓reduceIte]
        dsimp [η, δ] at hA hB ⊢; norm_num at hA hB ⊢; linarith)
    dsimp [η, δ] at hW; norm_num at hW; linarith
  have hAdjFirstLo : (49 / 100 : ℝ) ≤ uAdjFirst 0 := by
    have hW := lead_coord_mul_width_ge hδ hη hcTop hRefTop hRefCube hBallRef hCube hyAdjFirstMem
      hAbsAdjFirst hLeadAdjFirstNonneg hRayAdjFirst hWidAdjFirst (widthBound := 2 + 104 * (δ + η)) (by
        have hA := hHalfDiagOne yAdjFirst hyAdjFirstMem
        have hB := hHalfEdge yAdjFirst hyAdjFirstMem
        simp only [Fin.sum_univ_four, symRefContact, Fin.isValue, ↓reduceIte]
        dsimp [η, δ] at hA hB ⊢; norm_num at hA hB ⊢; linarith)
    dsimp [η, δ] at hW; norm_num at hW; linarith
  have hAdjSecondLo : (49 / 100 : ℝ) ≤ uAdjSecond 0 := by
    have hW := lead_coord_mul_width_ge hδ hη hcTop hRefTop hRefCube hBallRef hCube hyAdjSecondMem
      hAbsAdjSecond hLeadAdjSecondNonneg hRayAdjSecond hWidAdjSecond (widthBound := 2 + 104 * (δ + η)) (by
        have hA := hHalfDiagZero yAdjSecond hyAdjSecondMem
        have hB := hHalfTipOne yAdjSecond hyAdjSecondMem
        simp only [Fin.sum_univ_four, symRefContact, Fin.isValue, ↓reduceIte]
        dsimp [η, δ] at hA hB ⊢; norm_num at hA hB ⊢; linarith)
    dsimp [η, δ] at hW; norm_num at hW; linarith
  have hTipOneLo : (49 / 100 : ℝ) ≤ uTipOne 1 := by
    have hW := lead_coord_mul_width_ge hδ hη hcTop hRefTop hRefCube hBallRef hCube hyTipOneMem
      hAbsTipOne hLeadTipOneNonneg hRayTipOne hWidTipOne (widthBound := 2 + 104 * (δ + η)) (by
        have hA := hHalfDiagZero yTipOne hyTipOneMem
        have hB := hHalfAdjSecond yTipOne hyTipOneMem
        simp only [Fin.sum_univ_four, symRefContact, Fin.isValue, ↓reduceIte]
        dsimp [η, δ] at hA hB ⊢; norm_num at hA hB ⊢; linarith)
    dsimp [η, δ] at hW; norm_num at hW; linarith
  let idTipOne : Fin 4 → ℝ := fun k => (![(-2 : ℝ), 1, 1, 1] : Fin 4 → ℝ) k * uTipOne 1
  let idAdjFirst : Fin 4 → ℝ := fun k => (![(1 : ℝ), -2, 1, 1] : Fin 4 → ℝ) k * uAdjFirst 0
  let idAdjSecond : Fin 4 → ℝ := fun k => (![(1 : ℝ), 1, -2, 1] : Fin 4 → ℝ) k * uAdjSecond 0
  let idEdge : Fin 4 → ℝ := fun k => (![(1 : ℝ), 1, 1, -2] : Fin 4 → ℝ) k * uEdge 0
  have hLip := abs_det_four_sub_le (idA := idTipOne) (idB := idAdjFirst)
    (idC := idAdjSecond) (idD := idEdge) hη
    (fun k => le_trans (hAbsTipOne k) (by norm_num))
    (fun k => le_trans (hAbsAdjFirst k) (by norm_num))
    (fun k => le_trans (hAbsAdjSecond k) (by norm_num))
    (fun k => le_trans (hAbsEdge k) (by norm_num))
    (fun k => by
      change |((![(-2 : ℝ), 1, 1, 1] : Fin 4 → ℝ) k) * uTipOne 1| ≤ 3
      rw [abs_mul]; fin_cases k <;> { dsimp; norm_num; linarith [hAbsTipOne 1] })
    (fun k => by
      change |((![(1 : ℝ), -2, 1, 1] : Fin 4 → ℝ) k) * uAdjFirst 0| ≤ 3
      rw [abs_mul]; fin_cases k <;> { dsimp; norm_num; linarith [hAbsAdjFirst 0] })
    (fun k => by
      change |((![(1 : ℝ), 1, -2, 1] : Fin 4 → ℝ) k) * uAdjSecond 0| ≤ 3
      rw [abs_mul]; fin_cases k <;> { dsimp; norm_num; linarith [hAbsAdjSecond 0] })
    (fun k => by
      change |((![(1 : ℝ), 1, 1, -2] : Fin 4 → ℝ) k) * uEdge 0| ≤ 3
      rw [abs_mul]; fin_cases k <;> { dsimp; norm_num; linarith [hAbsEdge 0] })
    hRayTipOne hRayAdjFirst hRayAdjSecond hRayEdge
  have hIdEval : (Matrix.of ![idTipOne, idAdjFirst, idAdjSecond, idEdge]).det =
      -27 * (uTipOne 1 * uAdjFirst 0 * uAdjSecond 0 * uEdge 0) := by
    rw [ball_det_four_rows_eq]; dsimp [ballDetThreeCols, idTipOne, idAdjFirst, idAdjSecond, idEdge]
    ring
  have hPairFirst : (2401 / 10000 : ℝ) ≤ uTipOne 1 * uAdjFirst 0 := by
    nlinarith only [hTipOneLo, hAdjFirstLo]
  have hPairSecond : (2401 / 10000 : ℝ) ≤ uAdjSecond 0 * uEdge 0 := by
    nlinarith only [hAdjSecondLo, hEdgeLo]
  have hProdGe : (57 / 1000 : ℝ) ≤ uTipOne 1 * uAdjFirst 0 * uAdjSecond 0 * uEdge 0 := by
    have hSub : (57 / 1000 : ℝ) ≤ (uTipOne 1 * uAdjFirst 0) * (uAdjSecond 0 * uEdge 0) := by
      nlinarith only [hPairFirst, hPairSecond]
    linarith only [hSub]
  have hDetMax : |(Matrix.of ![uTipOne, uAdjFirst, uAdjSecond, uEdge]).det| ≤ 1 := by
    refine hMaxDet ![uTipOne, uAdjFirst, uAdjSecond, uEdge] fun idx => ?_
    fin_cases idx <;> assumption
  have hLipHi := (abs_le.mp hLip).2
  have hDetLo := (abs_le.mp hDetMax).1
  rw [hIdEval] at hLipHi
  dsimp [η, δ] at hLipHi
  linarith only [hProdGe, hLipHi, hDetLo]

/-- Unconditional `H_4 ≤ 91` on the `12`-dimensional open `ℓ_∞`-ball around `t = 1 / 3`. -/
theorem coveredBySmallerHomothets_ninety_one_of_general_third_ball
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hcBall : ∀ j k : Fin 4, k ≠ j → |c j k - (1 / 3 : ℝ)| < (1 / 4194304 : ℝ)) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_general_third_ball hcBall
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- Explicit strictly positive `12`-dimensional open `ℓ_∞`-radius around **every** diagonal
parameter `t ∈ (0, 1)` (with zero excluded critical points), within which `H_4 ≤ 91` holds
unconditionally without symmetry assumptions. -/
def fullDiagonalOpenTubeRadius (t : ℝ) : ℝ :=
  if t = 1 / 4 ∨ t = 1 / 3 then 1 / 4194304
  else diagonalOpenTubeRadius t

/-- **Strict Positivity Across All of `(0, 1)` (`Zero` Excluded Points)**:
For every `t ∈ (0, 1)`, `0 < fullDiagonalOpenTubeRadius t`. -/
theorem fullDiagonalOpenTubeRadius_pos {t : ℝ}
    (htPos : 0 < t) (htLtOne : t < 1) :
    0 < fullDiagonalOpenTubeRadius t := by
  dsimp [fullDiagonalOpenTubeRadius]
  by_cases hCrit : t = (1 / 4 : ℝ) ∨ t = (1 / 3 : ℝ)
  · simp only [hCrit, ↓reduceIte]; norm_num
  · simp only [hCrit, ↓reduceIte]
    push Not at hCrit
    exact diagonalOpenTubeRadius_pos htPos htLtOne hCrit.1 hCrit.2

/-- **Master Unbroken `12`-Dimensional Diagonal Open Tube Theorem (`All t ∈ (0, 1)`)**:
Every Case-2 normalized maximum-determinant body `K ⊆ [0, 1]^4` whose `12` off-diagonal contact
coordinates lie within `fullDiagonalOpenTubeRadius t` of **any** `t ∈ (0, 1)` (including the
critical diagonal points `t = 1 / 4` and `t = 1 / 3`) is unconditionally covered by `91` smaller
positive homothets. -/
theorem coveredBySmallerHomothets_ninety_one_of_general_full_diagonal_open_tube
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {t : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (htPos : 0 < t) (htLtOne : t < 1)
    (hcTube : ∀ j k : Fin 4, k ≠ j → |c j k - t| < fullDiagonalOpenTubeRadius t) :
    CoveredBySmallerHomothets K 91 := by
  dsimp [fullDiagonalOpenTubeRadius] at hcTube
  by_cases hCrit : t = (1 / 4 : ℝ) ∨ t = (1 / 3 : ℝ)
  · simp only [hCrit, ↓reduceIte] at hcTube
    rcases hCrit with rfl | rfl
    · exact coveredBySmallerHomothets_ninety_one_of_general_quarter_ball
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone hcTube
    · exact coveredBySmallerHomothets_ninety_one_of_general_third_ball
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone hcTube
  · simp only [hCrit, ↓reduceIte] at hcTube
    push Not at hCrit
    exact coveredBySmallerHomothets_ninety_one_of_general_diagonal_open_tube
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
      htPos htLtOne hCrit.1 hCrit.2 hcTube

/-! ## Section 3: Global `12`-Dimensional High-Pair Polyhedral Cones and `diagFace` Open Cones -/

/-- **General `12`-Dimensional Open High-Pair Polyhedral Cones (`Six` Cones Indexed by `i ≠ j`)**:
For any distinct facet indices `i ≠ j : Fin 4` and any `12`-dimensional contact matrix `c`
satisfying `1 < c i j + c j i - ∑ r ∈ (Finset.univ.erase i).erase j, |c i r - c j r|`
(for example, whenever `c i j > 3 / 4`, `c j i > 3 / 4`, and `|c i r - c j r| < 1 / 4` for
`r ∉ {i, j}`, with no constraints on the other two contact rows), `HasSubcaseTwoBPolarCertificate c`
is impossible. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_general_high_pair_cone
    {c : Fin 4 → (Fin 4 → ℝ)} {i j : Fin 4} (hij : i ≠ j)
    (hCone : 1 < c i j + c j i - ∑ r ∈ (Finset.univ.erase i).erase j, |c i r - c j r|) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  rintro ⟨hcTop, hcRel, hSep, _⟩
  have hPairSep := hSep i j hij
  have hSumSplit : (∑ r : Fin 4, |c i r - c j r|) =
      |c i i - c j i| + (|c i j - c j j| +
        ∑ r ∈ (Finset.univ.erase i).erase j, |c i r - c j r|) := by
    have hInner := Finset.add_sum_erase (Finset.univ.erase i) (fun r => |c i r - c j r|)
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    have hOuter := Finset.add_sum_erase Finset.univ (fun r => |c i r - c j r|)
      (Finset.mem_univ i)
    linarith only [hInner, hOuter]
  have hFirst : |c i i - c j i| = 1 - c j i := by
    rw [hcTop i, abs_of_pos (by linarith only [(hcRel j i hij).2])]
  have hSecond : |c i j - c j j| = 1 - c i j := by
    rw [hcTop j, abs_sub_comm, abs_of_pos (by linarith only [(hcRel i j hij.symm).2])]
  rw [hSumSplit, hFirst, hSecond] at hPairSep
  linarith only [hPairSep, hCone]

/-- Unconditional `H_4 ≤ 91` across all six `12`-dimensional open high-pair polyhedral cones. -/
theorem coveredBySmallerHomothets_ninety_one_of_general_high_pair_cone
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {i j : Fin 4} (hij : i ≠ j)
    (hcMem : ∀ r : Fin 4, c r ∈ K)
    (hcTop : ∀ r : Fin 4, c r r = 1)
    (hcRel : ∀ p q : Fin 4, q ≠ p → 0 < c p q ∧ c p q < 1)
    (hcUniq : ∀ r : Fin 4, ∀ y ∈ K, y r = 1 → y = c r)
    (hεPos : ∀ r : Fin 4, 0 < ε r)
    (hεCone : ∀ r : Fin 4, ∀ y ∈ K, ε r * ‖y - c r‖ ≤ |y r - 1|)
    (hCone : 1 < c i j + c j i - ∑ r ∈ (Finset.univ.erase i).erase j, |c i r - c j r|) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_general_high_pair_cone hij hCone
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- **General `12`-Dimensional Asymmetric Open `diagFace` Hypercubes (`S_4`-Hub-Indexed)**:
For any hub facet `h : Fin 4` and any asymmetric `12`-dimensional contact matrix `c` (`c k k = 1`)
satisfying `|c i j - 3 / 8| < 1 / 1024` (`i ≠ j`, `i ≠ h`) and `|c h j - 1 / 2| < 1 / 1024`
(`j ≠ h`), `diagFaceSourceZeroBoxIndex` enters the open chord-hull orthotope, refuting
`HasSymmetricGroupPolarCertificate c` on four disjoint `12`-dimensional open hypercubes centered on
the critical `eps = 1 / 8` hyperplane (`alpha = 0`) without `S_3` symmetry. -/
theorem not_hasSymmetricGroupPolarCertificate_of_general_diagFace_cone
    {c : Fin 4 → (Fin 4 → ℝ)} (h : Fin 4)
    (hcTop : ∀ k : Fin 4, c k k = 1)
    (hcInner : ∀ i j : Fin 4, i ≠ j → i ≠ h → |c i j - 3 / 8| < (1 / 1024 : ℝ))
    (hcHub : ∀ j : Fin 4, j ≠ h → |c h j - 1 / 2| < (1 / 1024 : ℝ)) :
    ¬ HasSymmetricGroupPolarCertificate c := by
  intro hCert
  let τ : Equiv.Perm (Fin 4) := Equiv.swap h 3
  have hCertPerm : HasSymmetricGroupPolarCertificate (permutedContactMatrix τ c) :=
    hasSymmetricGroupPolarCertificate_permuted τ hCert
  let cP : Fin 4 → (Fin 4 → ℝ) := permutedContactMatrix τ c
  have hcPTop : ∀ k : Fin 4, cP k k = 1 := fun k => by
    dsimp [cP, permutedContactMatrix]; exact hcTop (τ k)
  have hTauThree : τ 3 = h := Equiv.swap_apply_right h 3
  have hcPInner : ∀ i j : Fin 4, i ≠ j → i ≠ 3 → |cP i j - 3 / 8| < (1 / 1024 : ℝ) := by
    intro i j hij hiThree
    dsimp [cP, permutedContactMatrix]
    refine hcInner (τ i) (τ j) (fun hEq => hij (τ.injective hEq)) ?_
    intro hEqH; apply hiThree; apply τ.injective; rw [hEqH, hTauThree]
  have hcPHub : ∀ j : Fin 4, j ≠ 3 → |cP 3 j - 1 / 2| < (1 / 1024 : ℝ) := by
    intro j hjThree
    dsimp [cP, permutedContactMatrix]; rw [hTauThree]
    refine hcHub (τ j) fun hEqH => hjThree ?_
    apply τ.injective; rw [hEqH, hTauThree]
  let γ : Fin 4 → ℝ := ![(1 / 80 : ℝ), 3 / 40, 29 / 40, 3 / 16]
  refine not_hasSymmetricGroupPolarCertificate_of_orthotope_entry (c := cP)
    (σ := Equiv.refl (Fin 4)) (i := 0) (m := diagFaceSourceZeroBoxIndex) (γ := γ) (η := 17 / 16)
    (fun k => by fin_cases k <;> norm_num [γ])
    (by simp [Fin.sum_univ_four, γ]; norm_num)
    (by norm_num) ?_ hCertPerm
  intro r
  simp only [Equiv.refl_apply, permutedQuarterDir_refl]
  dsimp [weightedContactSum, contactQuarterDir, diagFaceSourceZeroBoxIndex, symmetricQuarterBox, γ]
  rw [fin88ToIndex_indexToFin88]
  have hZO := abs_lt.mp (hcPInner 0 1 (by decide) (by decide))
  have hZTw := abs_lt.mp (hcPInner 0 2 (by decide) (by decide))
  have hZTh := abs_lt.mp (hcPInner 0 3 (by decide) (by decide))
  have hOZ := abs_lt.mp (hcPInner 1 0 (by decide) (by decide))
  have hOTw := abs_lt.mp (hcPInner 1 2 (by decide) (by decide))
  have hOTh := abs_lt.mp (hcPInner 1 3 (by decide) (by decide))
  have hTwZ := abs_lt.mp (hcPInner 2 0 (by decide) (by decide))
  have hTwO := abs_lt.mp (hcPInner 2 1 (by decide) (by decide))
  have hTwTh := abs_lt.mp (hcPInner 2 3 (by decide) (by decide))
  have hThZ := abs_lt.mp (hcPHub 0 (by decide))
  have hThO := abs_lt.mp (hcPHub 1 (by decide))
  have hThTw := abs_lt.mp (hcPHub 2 (by decide))
  have hZZ := hcPTop 0
  have hOO := hcPTop 1
  have hTwTw := hcPTop 2
  have hThTh := hcPTop 3
  have hrIdx : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp
  rcases hrIdx with rfl | rfl | rfl | rfl
  · simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
      cyclicOffset, endPtSeg, stdBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hZZ]
    norm_num; constructor <;> linarith
  · simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
      cyclicOffset, endPtSeg, stdBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hOO]
    norm_num; constructor <;> linarith
  · simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
      cyclicOffset, endPtSeg, stdBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hTwTw]
    norm_num; constructor <;> linarith
  · simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
      cyclicOffset, endPtSeg, stdBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hThTh]
    norm_num; constructor <;> linarith

/-- Unconditional `H_4 ≤ 91` on four `S_4`-hub-indexed `12`-dimensional open `diagFace` hypercubes
around `(3 / 8, 1 / 2)`. -/
theorem coveredBySmallerHomothets_ninety_one_of_general_diagFace_cone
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
    (hcInner : ∀ i j : Fin 4, i ≠ j → i ≠ h → |c i j - 3 / 8| < (1 / 1024 : ℝ))
    (hcHub : ∀ j : Fin 4, j ≠ h → |c h j - 1 / 2| < (1 / 1024 : ℝ)) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    (not_hasSymmetricGroupPolarCertificate_of_general_diagFace_cone h hcTop hcInner hcHub)

end

end TruthMines.HadwigerCoveringFourDim
