import TruthMines.HadwigerCoveringFourDim.ThreeVsOneConeObstruction

/-!
# Critical-Hyperplane Closures (`eps ∈ {1/8, 1/6, 1/4}`), Unified `[1/8, 1/2)` `3`-vs-`1` Bound, and General `12`D Contact Partition

Building on `ThreeVsOneConeObstruction.lean`, this module establishes:

1. **Sharp Quadratic `adjFace` Illumination & Complete Gluing of `1 / 8 < eps < 1 / 6`**:
   Upgrades the adjacent-face illumination threshold to the sharp quadratic curve
   `1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps)` across `0 < eps < 1 / 6`, `0 ≤ alpha ≤ 1`,
   and combines it with `diagFace` via `(8 * eps - 1) * (10 * eps - 3) < 0` to close **all**
   `0 ≤ alpha ≤ 1` throughout `1 / 8 < eps < 1 / 6`.
2. **Complete Unconditional Closure of Critical Hyperplane `eps = 1 / 4` (`0 ≤ alpha ≤ 1`)**:
   Combines the boundary extension of `Equiv.swap 2 3` on `adjFaceSourceZeroBoxIndex` for
   `0 ≤ alpha < 1` with explicit rational open-orthotope illumination on `cornerSourceZeroBoxIndex`
   at `alpha = 1` (`γ = ![3 / 20, 3 / 20, 3 / 20, 11 / 20]`, `η = 1`).
3. **Complete Unconditional Closure of Critical Hyperplane `eps = 1 / 6` (`0 ≤ alpha ≤ 1`)**:
   Refutes `HasSymmetricGroupPolarCertificate c` across all `0 ≤ alpha < 1` via a five-box
   Farkas-rigid ray + `stdBasis 0` determinant obstruction (`|det| ≥ 9 / 8 > 1`), and closes
   `alpha = 1` via explicit open-orthotope illumination on `cornerSourceZeroBoxIndex`
   (`γ = ![2 / 45, 2 / 45, 2 / 45, 39 / 45]`, `η = 8 / 9`).
4. **Double-Critical Apex `(eps = 1 / 8, alpha = 2 / 3)` & Complete `[1 / 8, 1 / 2)` Closure**:
   Refutes `HasSubcaseTwoBPolarCertificate c` at `(eps = 1 / 8, alpha = 2 / 3)` for arbitrary
   non-symmetric polar bodies by coupling the Farkas-rigid `[1, 1, 1, 0]` `diagFace` blocker
   (`u 0 ≥ 4 / 7`) with the three forward hub pair witnesses `w^{(3, 0)}, w^{(3, 1)}, w^{(3, 2)}`
   through a multilinear combination of three `3 × 3` minors and the `4 × 4` hub-`diagFace`
   determinant (`≥ 1024 / 875 > 1`), yielding complete unconditional `H_4 ≤ 91` across all
   `1 / 8 ≤ eps < 1 / 2`, `0 ≤ alpha ≤ 1`.
5. **General `12`-Dimensional Parallel-Slab, Row-Sum Partition, and Open-Orthotope Cone Theorems**:
   Establishes universal parallel-slab trapping `w · c_j ≤ w · y ≤ w · c_i` for every pair witness,
   existence of an outer-tilted contact row `∑_{j ≠ i} c_{i, j} < 3 / 2` for every near-midpoint
   putative polar certificate, and unconditional `H_4 ≤ 91` on an explicit `12`-dimensional open
   `ℓ_∞`-hypercube around the asymmetric `3`-vs-`1` corner regime without assuming `S_3` symmetry.
-/

set_option autoImplicit false

namespace TruthMines.HadwigerCoveringFourDim

open Set
open scoped BigOperators

/-! ## Local Cofactor and Boundary-Perturbation Helpers -/

private def critDetThreeCols (colP colQ colR : Fin 4) (rowA rowB rowC : Fin 4 → ℝ) : ℝ :=
  rowA colP * rowB colQ * rowC colR +
  rowA colQ * rowB colR * rowC colP +
  rowA colR * rowB colP * rowC colQ -
  rowA colP * rowB colR * rowC colQ -
  rowA colQ * rowB colP * rowC colR -
  rowA colR * rowB colQ * rowC colP

private theorem crit_det_four_rows_eq (rowA rowB rowC rowD : Fin 4 → ℝ) :
    (Matrix.of ![rowA, rowB, rowC, rowD]).det =
      -rowD 0 * critDetThreeCols 1 2 3 rowA rowB rowC +
       rowD 1 * critDetThreeCols 0 2 3 rowA rowB rowC -
       rowD 2 * critDetThreeCols 0 1 3 rowA rowB rowC +
       rowD 3 * critDetThreeCols 0 1 2 rowA rowB rowC := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.submatrix_apply, Fin.succAbove_zero,
    Matrix.det_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  dsimp [Fin.succAbove, critDetThreeCols]
  norm_num
  ring

private def CritEventuallyDelta (P : ℝ → Prop) : Prop :=
  ∃ δZero : ℝ, 0 < δZero ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δZero → P δ

private lemma critEventuallyDelta_and {P Q : ℝ → Prop}
    (hP : CritEventuallyDelta P) (hQ : CritEventuallyDelta Q) :
    CritEventuallyDelta (fun δ => P δ ∧ Q δ) := by
  obtain ⟨δP, hδP, hAtP⟩ := hP
  obtain ⟨δQ, hδQ, hAtQ⟩ := hQ
  refine ⟨min δP δQ, lt_min hδP hδQ, fun δ hPos hLe =>
    ⟨hAtP δ hPos (hLe.trans (min_le_left _ _)), hAtQ δ hPos (hLe.trans (min_le_right _ _))⟩⟩

private lemma critEventuallyDelta_linear_pos {A : ℝ} (B : ℝ) (hA : 0 < A) :
    CritEventuallyDelta (fun δ => 0 < A + B * δ) := by
  have hDenPos : 0 < |B| + 1 := by positivity
  refine ⟨A / (2 * (|B| + 1)), div_pos hA (mul_pos two_pos hDenPos), fun δ hPos hLe => ?_⟩
  have hStep : (|B| + 1) * δ ≤ A / 2 := by
    have hMul := mul_le_mul_of_nonneg_left hLe (le_of_lt (mul_pos two_pos hDenPos))
    have hCancel : 2 * (|B| + 1) * (A / (2 * (|B| + 1))) = A :=
      mul_div_cancel₀ A (ne_of_gt (mul_pos two_pos hDenPos))
    linarith only [hMul, hCancel]
  have hAbsLe : |B| * δ ≤ A / 2 := by nlinarith only [hPos, hStep]
  have hNegLe : -(B * δ) ≤ |B| * δ := by
    calc -(B * δ) ≤ |-(B * δ)| := le_abs_self _
      _ = |B| * δ := by rw [abs_neg, abs_mul, abs_of_pos hPos]
  linarith only [hA, hAbsLe, hNegLe]

private lemma critEventuallyDelta_slope_pos {A B : ℝ} (hA : A = 0) (hB : 0 < B) :
    CritEventuallyDelta (fun δ => 0 < A + B * δ) :=
  ⟨1, zero_lt_one, fun _ hPos _ => by dsimp; rw [hA, zero_add]; exact mul_pos hB hPos⟩

private def critGammaPerturb (gOne gTwo gThree δ : ℝ) : Fin 4 → ℝ :=
  fun k =>
    if k = 0 then 3 * δ
    else if k = 1 then gOne - 5 * δ
    else if k = 2 then gTwo + δ
    else gThree + δ

private lemma crit_weightedContactSum_gammaPerturb
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha gOne gTwo gThree δ : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hSum : gOne + gTwo + gThree = 1) :
    weightedContactSum c (critGammaPerturb gOne gTwo gThree δ) 0 =
      (1 / 2 - eps + gThree * (1 + alpha) * eps) + (3 * (1 / 2 + eps) + (1 + alpha) * eps) * δ ∧
    weightedContactSum c (critGammaPerturb gOne gTwo gThree δ) 1 =
      (1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps) +
        (-5 * (1 / 2 + eps) + (1 + alpha) * eps) * δ ∧
    weightedContactSum c (critGammaPerturb gOne gTwo gThree δ) 2 =
      (1 / 2 - eps + gTwo * (1 / 2 + eps) + gThree * (1 + alpha) * eps) +
        ((1 / 2 + eps) + (1 + alpha) * eps) * δ ∧
    weightedContactSum c (critGammaPerturb gOne gTwo gThree δ) 3 =
      (1 / 2 - eps + gThree * (1 / 2 + eps)) + (1 / 2 + eps) * δ := by
  have hRew : gTwo = 1 - gOne - gThree := by linarith only [hSum]
  dsimp [weightedContactSum, critGammaPerturb]
  simp only [Fin.sum_univ_four, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]
  rw [hc.1 0, hc.1 1, hc.1 2, hc.1 3,
    hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
    hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
    hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
    hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
    hc.2.1 2 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
    hc.2.2 2 (by decide), hRew]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma crit_exists_orthotope_of_hi_three_boundary
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 4 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1)
    {dir : Fin 4 → ℝ} {gOne gTwo gThree η : ℝ}
    (hgOne : 0 < gOne) (hgTwo : 0 < gTwo) (hgThree : 0 < gThree)
    (hSum : gOne + gTwo + gThree = 1)
    (hEqZero : 1 + η * dir 0 = 1 / 2 - eps + gThree * (1 + alpha) * eps)
    (hLoOne : 1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps - gOne <
      (1 / 2 - eps) + η * dir 1)
    (hHiOne : (1 / 2 - eps) + η * dir 1 <
      1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps)
    (hEqTwo : (1 / 2 - eps) + η * dir 2 =
      1 / 2 - eps + gTwo * (1 / 2 + eps) + gThree * (1 + alpha) * eps)
    (hEqThree : (1 / 2 - eps) + η * dir 3 = 1 / 2 - eps + gThree * (1 / 2 + eps)) :
    ∃ γ : Fin 4 → ℝ, (∀ k : Fin 4, 0 ≤ γ k) ∧ (∑ k : Fin 4, γ k) = 1 ∧
      ∀ r : Fin 4,
        weightedContactSum c γ r - γ r < c 0 r + η * dir r ∧
        c 0 r + η * dir r < weightedContactSum c γ r := by
  have hEv : CritEventuallyDelta (fun δ =>
      0 < gOne + (-5) * δ ∧
      (0 < (0 : ℝ) + (3 * (1 / 2 - eps) - (1 + alpha) * eps) * δ ∧
       0 < (0 : ℝ) + (3 * (1 / 2 + eps) + (1 + alpha) * eps) * δ) ∧
      (0 < ((1 / 2 - eps + η * dir 1) -
            (1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps - gOne)) +
            (-5 * (1 / 2 - eps) - (1 + alpha) * eps) * δ ∧
       0 < ((1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps) -
            (1 / 2 - eps + η * dir 1)) +
            (-5 * (1 / 2 + eps) + (1 + alpha) * eps) * δ) ∧
      (0 < gTwo + ((1 / 2 - eps) - (1 + alpha) * eps) * δ ∧
       0 < (0 : ℝ) + ((1 / 2 + eps) + (1 + alpha) * eps) * δ) ∧
      (0 < gThree + (1 / 2 - eps) * δ ∧
       0 < (0 : ℝ) + (1 / 2 + eps) * δ)) := by
    refine critEventuallyDelta_and (critEventuallyDelta_linear_pos _ hgOne) ?_
    refine critEventuallyDelta_and
      (critEventuallyDelta_and
        (critEventuallyDelta_slope_pos rfl (by nlinarith only [hepsPos, hepsHi, halphaLo, halphaHi]))
        (critEventuallyDelta_slope_pos rfl (by nlinarith only [hepsPos, halphaLo]))) ?_
    refine critEventuallyDelta_and
      (critEventuallyDelta_and
        (critEventuallyDelta_linear_pos _ (sub_pos.mpr hLoOne))
        (critEventuallyDelta_linear_pos _ (sub_pos.mpr hHiOne))) ?_
    refine critEventuallyDelta_and
      (critEventuallyDelta_and
        (critEventuallyDelta_linear_pos _ hgTwo)
        (critEventuallyDelta_slope_pos rfl (by nlinarith only [hepsPos, halphaLo])))
      (critEventuallyDelta_and
        (critEventuallyDelta_linear_pos _ hgThree)
        (critEventuallyDelta_slope_pos rfl (by linarith only [hepsPos])))
  obtain ⟨δZero, hδZero, hAt⟩ := hEv
  obtain ⟨hgOneP, ⟨hLoZ, hHiZ⟩, ⟨hLoO, hHiO⟩, ⟨hLoTw, hHiTw⟩, ⟨hLoTh, hHiTh⟩⟩ :=
    hAt δZero hδZero (le_refl _)
  refine ⟨critGammaPerturb gOne gTwo gThree δZero, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> dsimp [critGammaPerturb] <;> linarith
  · dsimp [critGammaPerturb]; simp only [Fin.sum_univ_four, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.reduceEq]
    linarith only [hSum]
  · obtain ⟨wZ, wO, wTw, wTh⟩ := crit_weightedContactSum_gammaPerturb hc (δ := δZero) hSum
    intro r; fin_cases r
    · dsimp [critGammaPerturb] at wZ ⊢; rw [wZ, hc.1 0]
      exact ⟨by linarith only [hEqZero, hLoZ], by linarith only [hEqZero, hHiZ]⟩
    · dsimp [critGammaPerturb] at wO ⊢; rw [wO, hc.2.1 0 1 (by decide) (by decide)]
      exact ⟨by linarith only [hLoO], by linarith only [hHiO]⟩
    · dsimp [critGammaPerturb] at wTw ⊢; rw [wTw, hc.2.1 0 2 (by decide) (by decide)]
      exact ⟨by linarith only [hEqTwo, hLoTw], by linarith only [hEqTwo, hHiTw]⟩
    · dsimp [critGammaPerturb] at wTh ⊢; rw [wTh, hc.2.1 0 3 (by decide) (by decide)]
      exact ⟨by linarith only [hEqThree, hLoTh], by linarith only [hEqThree, hHiTh]⟩

/-! ## Section 1: Sharp Quadratic `adjFace` Illumination & Complete Gluing of `1 / 8 < eps < 1 / 6` -/

/-- **Polar Refutation on the Sharp Quadratic `adjFace` Domain**:
Whenever `0 < eps < 1 / 6`, `0 ≤ alpha ≤ 1`, and `1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps)`,
`adjFaceSourceZeroBoxIndex` enters the open chord-hull orthotope from `c 0`, refuting
`HasSymmetricGroupPolarCertificate c`. -/
theorem not_hasSymmetricGroupPolarCertificate_of_threeVsOne_sharp_adjFace_branch
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps < (1 / 6 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1)
    (hCurve : 1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps)) :
    ¬ HasSymmetricGroupPolarCertificate c := by
  let D : ℝ := 1 + 6 * eps + 2 * alpha * eps - 4 * alpha * eps ^ 2
  have hDPos : 0 < D := by dsimp [D]; nlinarith only [hepsPos, hepsHi, halphaLo, halphaHi]
  have hDNe : D ≠ 0 := ne_of_gt hDPos
  let gOne : ℝ := (16 * eps + 4 * eps ^ 2 + 8 * alpha * eps - 16 * alpha * eps ^ 2 - 1) / (2 * D)
  let gTwo : ℝ := (1 - 2 * eps) * (1 - 2 * eps - 4 * alpha * eps) / (2 * D)
  let gThree : ℝ := (1 - 2 * eps) * (1 + 2 * eps) / D
  let η : ℝ := (1 + 2 * eps) ^ 2 / D
  have hgOne : 0 < gOne :=
    div_pos (by nlinarith only [hepsPos, hCurve]) (mul_pos two_pos hDPos)
  have hgTwo : 0 < gTwo :=
    div_pos (mul_pos (by linarith only [hepsHi])
      (by nlinarith only [hepsPos, hepsHi, halphaLo, halphaHi])) (mul_pos two_pos hDPos)
  have hgThree : 0 < gThree := div_pos (by nlinarith only [hepsPos, hepsHi]) hDPos
  have hηPos : 0 < η := div_pos (by positivity) hDPos
  obtain ⟨dZ, dO, dTw, dTh⟩ := threeVsOne_contactQuarterDir_adjFaceSourceZero hc
  have hSum : gOne + gTwo + gThree = 1 := by
    dsimp [gOne, gTwo, gThree]; field_simp [hDNe]; dsimp [D]; ring
  have hEqZero : 1 + η * contactQuarterDir c adjFaceSourceZeroBoxIndex 0 =
      1 / 2 - eps + gThree * (1 + alpha) * eps := by
    rw [dZ]; dsimp [η, gThree]; field_simp [hDNe]; dsimp [D]; ring
  have hEqTwo : (1 / 2 - eps) + η * contactQuarterDir c adjFaceSourceZeroBoxIndex 2 =
      1 / 2 - eps + gTwo * (1 / 2 + eps) + gThree * (1 + alpha) * eps := by
    rw [dTw]; dsimp [η, gTwo, gThree]; field_simp [hDNe]; dsimp [D]; ring
  have hEqThree : (1 / 2 - eps) + η * contactQuarterDir c adjFaceSourceZeroBoxIndex 3 =
      1 / 2 - eps + gThree * (1 / 2 + eps) := by
    rw [dTh]; dsimp [η, gThree]; field_simp [hDNe]
  have hLoOne : 1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps - gOne <
      (1 / 2 - eps) + η * contactQuarterDir c adjFaceSourceZeroBoxIndex 1 := by
    rw [dO]
    have hId : (1 / 2 - eps + η * (-eps / 2)) -
        (1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps - gOne) =
        (1 - 6 * eps) * (6 * eps + 4 * alpha * eps - 8 * alpha * eps ^ 2 - 1) / (4 * D) := by
      dsimp [η, gOne, gThree]; field_simp [hDNe]; dsimp [D]; ring
    have hFac : 0 < (1 - 6 * eps) * (6 * eps + 4 * alpha * eps - 8 * alpha * eps ^ 2 - 1) :=
      mul_pos (by linarith only [hepsHi]) (by nlinarith only [hCurve])
    have hPos : 0 < (1 - 6 * eps) * (6 * eps + 4 * alpha * eps - 8 * alpha * eps ^ 2 - 1) / (4 * D) :=
      div_pos hFac (by positivity)
    linarith only [hId, hPos]
  have hHiOne : (1 / 2 - eps) + η * contactQuarterDir c adjFaceSourceZeroBoxIndex 1 <
      1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps := by
    rw [dO]
    have hId : (1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps) -
        (1 / 2 - eps + η * (-eps / 2)) =
        (1 + 2 * eps) * (22 * eps + 12 * alpha * eps - 24 * alpha * eps ^ 2 - 1) / (4 * D) := by
      dsimp [η, gOne, gThree]; field_simp [hDNe]; dsimp [D]; ring
    have hFac : 0 < (1 + 2 * eps) * (22 * eps + 12 * alpha * eps - 24 * alpha * eps ^ 2 - 1) :=
      mul_pos (by linarith only [hepsPos]) (by nlinarith only [hepsPos, hCurve])
    have hPos : 0 < (1 + 2 * eps) * (22 * eps + 12 * alpha * eps - 24 * alpha * eps ^ 2 - 1) / (4 * D) :=
      div_pos hFac (by positivity)
    linarith only [hId, hPos]
  obtain ⟨γ, hγNonneg, hγSum, hOpen⟩ := crit_exists_orthotope_of_hi_three_boundary
    hc hepsPos (by linarith only [hepsHi]) halphaLo halphaHi hgOne hgTwo hgThree
    hSum hEqZero hLoOne hHiOne hEqTwo hEqThree
  refine not_hasSymmetricGroupPolarCertificate_of_orthotope_entry
    (σ := Equiv.refl (Fin 4)) (i := 0) (m := adjFaceSourceZeroBoxIndex)
    hγNonneg hγSum hηPos ?_
  simpa only [Equiv.refl_apply, permutedQuarterDir_refl] using hOpen

/-- **Unconditional `H_4 ≤ 91` on the Sharp Quadratic `adjFace` Domain**:
Covers every `3`-vs-`1` Case-2 body with `0 < eps < 1 / 6`, `0 ≤ alpha ≤ 1`, and
`1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps)`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_sharp_adjFace_branch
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
    (hepsPos : 0 < eps) (hepsHi : eps < (1 / 6 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1)
    (hCurve : 1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps)) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (not_hasSymmetricGroupPolarCertificate_of_threeVsOne_sharp_adjFace_branch
      hc hepsPos hepsHi halphaLo halphaHi hCurve)

/-- **Complete Unconditional `H_4 ≤ 91` Throughout `1 / 8 < eps < 1 / 6`, `0 ≤ alpha ≤ 1`**:
Because `(1 - 6 * eps) * (3 - 12 * eps) - 4 * eps * (1 - 2 * eps) = (8 * eps - 1) * (10 * eps - 3) < 0`
on `(1 / 8, 1 / 6)`, the sharp `diagFace` and `adjFace` open curves overlap strictly across the
entire band `1 / 8 < eps < 1 / 6` for **all** `0 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_eighth_to_sixth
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
    (hepsLo : (1 / 8 : ℝ) < eps) (hepsHi : eps < (1 / 6 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 := by
  by_cases hDF : alpha * (3 - 12 * eps) < 1
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_diagFace_branch
      hcomp hconv hint hcube ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      (by linarith only [hepsLo]) hepsHi halphaLo halphaHi hDF
  · have hDFGe : 1 ≤ alpha * (3 - 12 * eps) := not_lt.mp hDF
    have hDenPos : 0 < 3 - 12 * eps := by linarith only [hepsHi]
    have hEPPos : 0 ≤ 4 * eps * (1 - 2 * eps) :=
      mul_nonneg (by linarith only [hepsLo]) (by linarith only [hepsHi])
    have hMulGe : 4 * eps * (1 - 2 * eps) ≤
        (4 * eps * (1 - 2 * eps)) * (alpha * (3 - 12 * eps)) := by
      nlinarith only [hDFGe, hEPPos]
    have hFactorNeg : (8 * eps - 1) * (10 * eps - 3) < 0 :=
      mul_neg_of_pos_of_neg (by linarith only [hepsLo]) (by linarith only [hepsHi])
    have hCurveMul : 3 - 12 * eps <
        (3 - 12 * eps) * (6 * eps + 4 * alpha * eps * (1 - 2 * eps)) := by
      nlinarith only [hMulGe, hFactorNeg]
    have hSharp : 1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps) := by
      by_contra hNotGt
      have hLe : 6 * eps + 4 * alpha * eps * (1 - 2 * eps) ≤ 1 := not_lt.mp hNotGt
      nlinarith only [hDenPos, hCurveMul, hLe]
    exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_sharp_adjFace_branch
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      (by linarith only [hepsLo]) hepsHi halphaLo halphaHi hSharp

/-! ## Section 2: Complete Closure of Critical Hyperplane `eps = 1 / 4` (`0 ≤ alpha ≤ 1`) -/

/-- Quarter-grid corner box `.corner true false false false`: `[3 / 4, 1] × [0, 1 / 4]^3`. -/
def cornerSourceZeroBoxIndex : Fin 88 :=
  indexToFin88 (.corner true false false false)

theorem threeVsOne_contactQuarterDir_cornerSourceZero
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha) :
    contactQuarterDir c cornerSourceZeroBoxIndex 0 = -3 / 8 - (2 - alpha) * eps / 4 ∧
    contactQuarterDir c cornerSourceZeroBoxIndex 1 = 3 / 8 - (2 - alpha) * eps / 4 ∧
    contactQuarterDir c cornerSourceZeroBoxIndex 2 = 3 / 8 - (2 - alpha) * eps / 4 ∧
    contactQuarterDir c cornerSourceZeroBoxIndex 3 = 3 / 8 - 3 * eps / 4 := by
  dsimp [contactQuarterDir, cornerSourceZeroBoxIndex, symmetricQuarterBox]
  rw [fin88ToIndex_indexToFin88]
  simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center,
    quarterBox, cornerSeg, stdBasis]
  norm_num
  rw [hc.1 0, hc.1 1, hc.1 2, hc.1 3,
    hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
    hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
    hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
    hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
    hc.2.1 2 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
    hc.2.2 2 (by decide)]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Boundary closure of `eps = 1 / 4` across `0 ≤ alpha < 1` via `Equiv.swap 2 3` on
`adjFaceSourceZeroBoxIndex`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_quarter_sub_one
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {alpha : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hc : IsThreeVsOneContactMatrix c (1 / 4 : ℝ) alpha)
    (halphaLo : 0 ≤ alpha) (halphaLt : alpha < 1) :
    CoveredBySmallerHomothets K 91 := by
  refine coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone ?_
  let eps : ℝ := 1 / 4
  let D : ℝ := 2 - alpha / 4
  have hDPos : 0 < D := by dsimp [D]; linarith only [halphaLt]
  have hDNe : D ≠ 0 := ne_of_gt hDPos
  let gOne : ℝ := (5 / 4 - alpha) / (2 * D)
  let gTwo : ℝ := (1 + alpha / 4) / D
  let gThree : ℝ := (3 / 8 : ℝ) / D
  let η : ℝ := (9 / 4 : ℝ) / D
  have hgOne : 0 < gOne := div_pos (by linarith only [halphaLt]) (mul_pos two_pos hDPos)
  have hgTwo : 0 < gTwo := div_pos (by linarith only [halphaLo]) hDPos
  have hgThree : 0 < gThree := div_pos (by norm_num) hDPos
  have hηPos : 0 < η := div_pos (by norm_num) hDPos
  let σ : Equiv.Perm (Fin 4) := Equiv.swap (2 : Fin 4) 3
  obtain ⟨dZ, dO, dTw, dTh⟩ := threeVsOne_permutedQuarterDir_adjFaceSwapTwoThree hc
  have hSum : gOne + gTwo + gThree = 1 := by
    dsimp [gOne, gTwo, gThree]; field_simp [hDNe]; dsimp [D]; ring
  have hEqZero : 1 + η * permutedQuarterDir σ c adjFaceSourceZeroBoxIndex 0 =
      1 / 2 - eps + gThree * (1 + alpha) * eps := by
    rw [dZ]; dsimp [eps, η, gThree]; field_simp [hDNe]; dsimp [D]; ring
  have hEqTwo : (1 / 2 - eps) + η * permutedQuarterDir σ c adjFaceSourceZeroBoxIndex 2 =
      1 / 2 - eps + gTwo * (1 / 2 + eps) + gThree * (1 + alpha) * eps := by
    rw [dTw]; dsimp [eps, η, gTwo, gThree]; field_simp [hDNe]; dsimp [D]; ring
  have hEqThree : (1 / 2 - eps) + η * permutedQuarterDir σ c adjFaceSourceZeroBoxIndex 3 =
      1 / 2 - eps + gThree * (1 / 2 + eps) := by
    rw [dTh]; dsimp [eps, η, gThree]; field_simp [hDNe]; ring
  have hLoOne : 1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps - gOne <
      (1 / 2 - eps) + η * permutedQuarterDir σ c adjFaceSourceZeroBoxIndex 1 := by
    rw [dO]
    have hId : (1 / 2 - eps + η * (alpha * (1 / 4 : ℝ) / 2)) -
        (1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps - gOne) =
        (1 + alpha) / (16 * D) := by
      dsimp [eps, η, gOne, gThree]; field_simp [hDNe]; dsimp [D]; ring
    have hPos : 0 < (1 + alpha) / (16 * D) :=
      div_pos (by linarith only [halphaLo]) (by positivity)
    linarith only [hId, hPos]
  have hHiOne : (1 / 2 - eps) + η * permutedQuarterDir σ c adjFaceSourceZeroBoxIndex 1 <
      1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps := by
    rw [dO]
    have hId : (1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps) -
        (1 / 2 - eps + η * (alpha * (1 / 4 : ℝ) / 2)) =
        9 * (1 - alpha) / (16 * D) := by
      dsimp [eps, η, gOne, gThree]; field_simp [hDNe]; dsimp [D]; ring
    have hPos : 0 < 9 * (1 - alpha) / (16 * D) :=
      div_pos (by linarith only [halphaLt]) (by positivity)
    linarith only [hId, hPos]
  obtain ⟨γ, hγNonneg, hγSum, hOpen⟩ := crit_exists_orthotope_of_hi_three_boundary
    hc (by norm_num) (le_refl _) halphaLo (le_of_lt halphaLt) hgOne hgTwo hgThree
    hSum hEqZero hLoOne hHiOne hEqTwo hEqThree
  have hSigmaZero : σ 0 = 0 := by decide
  refine not_hasSymmetricGroupPolarCertificate_of_orthotope_entry
    (σ := σ) (i := 0) (m := adjFaceSourceZeroBoxIndex) hγNonneg hγSum hηPos ?_
  rwa [hSigmaZero]

/-- Explicit `cornerSourceZeroBoxIndex` closure at `(eps = 1 / 4, alpha = 1)`
(`γ = ![3 / 20, 3 / 20, 3 / 20, 11 / 20]`, `η = 1`, uniform margin `3 / 40 > 0`). -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_quarter_alpha_one
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hc : IsThreeVsOneContactMatrix c (1 / 4 : ℝ) 1) :
    CoveredBySmallerHomothets K 91 := by
  refine coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone ?_
  let γ : Fin 4 → ℝ := ![(3 / 20 : ℝ), 3 / 20, 3 / 20, 11 / 20]
  obtain ⟨dZ, dO, dTw, dTh⟩ := threeVsOne_contactQuarterDir_cornerSourceZero hc
  refine not_hasSymmetricGroupPolarCertificate_of_orthotope_entry
    (σ := Equiv.refl (Fin 4)) (i := 0) (m := cornerSourceZeroBoxIndex) (γ := γ) (η := 1)
    (fun k => by fin_cases k <;> norm_num [γ])
    (by simp [Fin.sum_univ_four, γ]; norm_num)
    zero_lt_one ?_
  intro r
  simp only [Equiv.refl_apply, permutedQuarterDir_refl]
  fin_cases r <;>
    { dsimp [weightedContactSum, γ]
      simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, dZ, dO, dTw, dTh, hc.1 0, hc.1 1, hc.1 2, hc.1 3,
        hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
        hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
        hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
        hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
        hc.2.1 2 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
        hc.2.2 2 (by decide)]
      norm_num }

/-- **Complete Unconditional `H_4 ≤ 91` on Critical Hyperplane `eps = 1 / 4` (`0 ≤ alpha ≤ 1`)**. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_quarter_critical
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {alpha : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hc : IsThreeVsOneContactMatrix c (1 / 4 : ℝ) alpha)
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 := by
  rcases lt_or_eq_of_le halphaHi with hLt | rfl
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_quarter_sub_one
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc halphaLo hLt
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_quarter_alpha_one
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc

/-! ## Section 3: Complete Closure of Critical Hyperplane `eps = 1 / 6` (`0 ≤ alpha ≤ 1`) -/

/-- Quarter-grid edge box `.edge 0 true false false`: `[1 / 4, 3 / 4] × [1, 1] × [0, 1 / 4]^2`. -/
def edgeSourceOneBoxIndex : Fin 88 :=
  indexToFin88 (.edge 0 true false false)

/-- Quarter-grid adjacent-face box `.adjFace 2 false true false`:
`[1, 1] × [0, 0] × [1 / 4, 3 / 4] × [0, 1 / 2]`. -/
def adjFaceSourceZeroSecondBoxIndex : Fin 88 :=
  indexToFin88 (.adjFace 2 false true false)

private lemma sixth_selected_quarter_directions
    {c : Fin 4 → (Fin 4 → ℝ)} {alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c (1 / 6 : ℝ) alpha) :
    (contactQuarterDir c edgeSourceOneBoxIndex 0 = (alpha - 1) / 24 ∧
     contactQuarterDir c edgeSourceOneBoxIndex 1 = (alpha - 15) / 24 ∧
     contactQuarterDir c edgeSourceOneBoxIndex 2 = (alpha + 7) / 24 ∧
     contactQuarterDir c edgeSourceOneBoxIndex 3 = 1 / 4) ∧
    (contactQuarterDir c adjFaceSourceZeroBoxIndex 0 = -2 / 3 ∧
     contactQuarterDir c adjFaceSourceZeroBoxIndex 1 = -1 / 12 ∧
     contactQuarterDir c adjFaceSourceZeroBoxIndex 2 = 1 / 6 ∧
     contactQuarterDir c adjFaceSourceZeroBoxIndex 3 = 1 / 3) ∧
    (contactQuarterDir c adjFaceSourceZeroSecondBoxIndex 0 = (alpha - 7) / 12 ∧
     contactQuarterDir c adjFaceSourceZeroSecondBoxIndex 1 = (alpha + 5) / 12 ∧
     contactQuarterDir c adjFaceSourceZeroSecondBoxIndex 2 = alpha / 12 ∧
     contactQuarterDir c adjFaceSourceZeroSecondBoxIndex 3 = 1 / 6) ∧
    (contactQuarterDir c diagFaceSourceZeroBoxIndex 0 = (alpha - 7) / 12 ∧
     contactQuarterDir c diagFaceSourceZeroBoxIndex 1 = alpha / 12 ∧
     contactQuarterDir c diagFaceSourceZeroBoxIndex 2 = (alpha + 5) / 12 ∧
     contactQuarterDir c diagFaceSourceZeroBoxIndex 3 = -1 / 12) ∧
    (permutedQuarterDir (Equiv.swap (1 : Fin 4) 2) c diagFaceSourceZeroBoxIndex 0 =
      (alpha - 7) / 12 ∧
     permutedQuarterDir (Equiv.swap (1 : Fin 4) 2) c diagFaceSourceZeroBoxIndex 1 =
      (alpha + 5) / 12 ∧
     permutedQuarterDir (Equiv.swap (1 : Fin 4) 2) c diagFaceSourceZeroBoxIndex 2 =
      alpha / 12 ∧
     permutedQuarterDir (Equiv.swap (1 : Fin 4) 2) c diagFaceSourceZeroBoxIndex 3 =
      -1 / 12) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [contactQuarterDir, edgeSourceOneBoxIndex, symmetricQuarterBox]
    rw [fin88ToIndex_indexToFin88]
    simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center,
      quarterBox, cyclicOffset, cornerSeg, endPtSeg, stdBasis, hc.1 0, hc.1 1, hc.1 2, hc.1 3,
      hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
      hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
      hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
      hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
      hc.2.1 2 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
      hc.2.2 2 (by decide)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> { norm_num; try ring }
  · obtain ⟨dZ, dO, dTw, dTh⟩ := threeVsOne_contactQuarterDir_adjFaceSourceZero hc
    rw [dZ, dO, dTw, dTh]; norm_num
  · dsimp [contactQuarterDir, adjFaceSourceZeroSecondBoxIndex, symmetricQuarterBox]
    rw [fin88ToIndex_indexToFin88]
    simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center,
      quarterBox, cyclicOffset, halfSeg, endPtSeg, stdBasis, hc.1 0, hc.1 1, hc.1 2, hc.1 3,
      hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
      hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
      hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
      hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
      hc.2.1 2 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
      hc.2.2 2 (by decide)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> { norm_num; try ring }
  · obtain ⟨dZ, dO, dTw, dTh⟩ := threeVsOne_contactQuarterDir_diagFaceSourceZero hc
    rw [dZ, dO, dTw, dTh]; exact ⟨by ring, by ring, by ring, by ring⟩
  · dsimp [permutedQuarterDir]
    simp only [coordPermLinearEquiv_symm_apply, Equiv.symm_swap]
    have hZ : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
    have hO : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
    have hTw : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
    have hTh : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
    rw [hZ, hO, hTw, hTh]
    dsimp [contactQuarterDir, permutedContactMatrix, diagFaceSourceZeroBoxIndex, symmetricQuarterBox]
    rw [fin88ToIndex_indexToFin88]
    simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center,
      quarterBox, cyclicOffset, endPtSeg, stdBasis]
    norm_num
    rw [hZ, hTh, hc.1 2, hc.1 3, hc.2.1 2 0 (by decide) (by decide),
      hc.2.1 2 1 (by decide) (by decide), hc.2.1 2 3 (by decide) (by decide),
      hc.2.2 0 (by decide), hc.2.2 1 (by decide), hc.2.2 2 (by decide)]
    exact ⟨by ring, by ring, by ring, by ring⟩

private lemma sixth_tip_zero_chord_inequalities
    {PointPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c (1 / 6 : ℝ) alpha)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u : Fin 4 → ℝ}
    (huSupport : ∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c 0 k) :
    0 ≤ u 0 ∧
    (2 / 3 : ℝ) * (u 1 - u 0) ≤ 0 ∧
    -((2 / 3 : ℝ) * u 0 + (1 / 3 : ℝ) * u 1) ≤ 0 ∧
    (2 / 3 : ℝ) * (u 2 - u 0) ≤ 0 ∧
    -((2 / 3 : ℝ) * u 0 + (1 / 3 : ℝ) * u 2) ≤ 0 ∧
    ((alpha - 3) / 6) * u 0 + ((alpha + 1) / 6) * (u 1 + u 2) + (2 / 3 : ℝ) * u 3 ≤ 0 ∧
    ((alpha - 3) / 6) * u 0 + ((alpha + 1) / 6) * (u 1 + u 2) - (1 / 3 : ℝ) * u 3 ≤ 0 := by
  have hBZero := huSupport (c 0 - stdBasis 0) (hChords 0).2
  have hCOne := huSupport (c 1) (hChords 1).1
  have hBOne := huSupport (c 1 - stdBasis 1) (hChords 1).2
  have hCTwo := huSupport (c 2) (hChords 2).1
  have hBTwo := huSupport (c 2 - stdBasis 2) (hChords 2).2
  have hCThree := huSupport (c 3) (hChords 3).1
  have hBThree := huSupport (c 3 - stdBasis 3) (hChords 3).2
  simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue, ↓reduceIte,
    hc.1 0, hc.1 1, hc.1 2, hc.1 3,
    hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
    hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
    hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
    hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
    hc.2.1 2 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
    hc.2.2 2 (by decide)] at hBZero hCOne hBOne hCTwo hBTwo hCThree hBThree
  norm_num at hBZero hCOne hBOne hCTwo hBTwo hCThree hBThree
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma sixth_tip_one_chord_inequalities
    {PointPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c (1 / 6 : ℝ) alpha)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u : Fin 4 → ℝ}
    (huSupport : ∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c 1 k) :
    0 ≤ u 1 ∧
    -((2 / 3 : ℝ) * u 1 + (1 / 3 : ℝ) * u 0) ≤ 0 ∧
    (2 / 3 : ℝ) * (u 2 - u 1) ≤ 0 ∧
    ((alpha + 1) / 6) * (u 0 + u 2) + ((alpha - 3) / 6) * u 1 + (2 / 3 : ℝ) * u 3 ≤ 0 := by
  have hBOne := huSupport (c 1 - stdBasis 1) (hChords 1).2
  have hBZero := huSupport (c 0 - stdBasis 0) (hChords 0).2
  have hCTwo := huSupport (c 2) (hChords 2).1
  have hCThree := huSupport (c 3) (hChords 3).1
  simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue, ↓reduceIte,
    hc.1 0, hc.1 1, hc.1 2, hc.1 3,
    hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
    hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
    hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
    hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
    hc.2.1 2 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
    hc.2.2 2 (by decide)] at hBOne hBZero hCTwo hCThree
  norm_num at hBOne hBZero hCTwo hCThree
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma sixth_rigid_det_eval {uTipOne uAdjFirst uDiagFirst : Fin 4 → ℝ}
    (hRayTipOne : uTipOne 0 = -2 * uTipOne 1 ∧ uTipOne 2 = uTipOne 1 ∧ uTipOne 3 = uTipOne 1)
    (hRayAdjFirst :
      uAdjFirst 1 = -2 * uAdjFirst 0 ∧ uAdjFirst 2 = uAdjFirst 0 ∧ uAdjFirst 3 = uAdjFirst 0)
    (hRayDiagFirst :
      uDiagFirst 1 = -2 * uDiagFirst 0 ∧ uDiagFirst 2 = uDiagFirst 0 ∧
        uDiagFirst 3 = -2 * uDiagFirst 0) :
    (Matrix.of ![uTipOne, uAdjFirst, uDiagFirst, stdBasis 0]).det =
      9 * (uTipOne 1 * uAdjFirst 0 * uDiagFirst 0) := by
  rw [crit_det_four_rows_eq]; dsimp [critDetThreeCols, stdBasis]
  rw [hRayTipOne.1, hRayTipOne.2.1, hRayTipOne.2.2,
    hRayAdjFirst.1, hRayAdjFirst.2.1, hRayAdjFirst.2.2,
    hRayDiagFirst.1, hRayDiagFirst.2.1, hRayDiagFirst.2.2]
  ring

private lemma sixth_ray_tip_one
    {PointPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c (1 / 6 : ℝ) alpha)
    (halphaLo : 0 ≤ alpha) (halphaLt : alpha < 1)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u : Fin 4 → ℝ}
    (hSup : ∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c 1 k)
    (hDir : 0 ≤ ∑ k : Fin 4, u k * contactQuarterDir c edgeSourceOneBoxIndex k) :
    u 0 = -2 * u 1 ∧ u 2 = u 1 ∧ u 3 = u 1 := by
  obtain ⟨⟨dEZ, dEO, dETw, dETh⟩, _, _, _, _⟩ := sixth_selected_quarter_directions hc
  obtain ⟨_, hBZero, hCTwo, hCThree⟩ := sixth_tip_one_chord_inequalities hc hChords hSup
  rw [Fin.sum_univ_four, dEZ, dEO, dETw, dETh] at hDir
  have hId : u 0 * ((alpha - 1) / 24) + u 1 * ((alpha - 15) / 24) +
      u 2 * ((alpha + 7) / 24) + u 3 * (1 / 4 : ℝ) =
      ((5 + alpha) / 16) * (-((2 / 3 : ℝ) * u 1 + (1 / 3 : ℝ) * u 0)) +
      ((11 - alpha) / 32) * ((2 / 3 : ℝ) * (u 2 - u 1)) +
      (3 / 8 : ℝ) * (((alpha + 1) / 6) * (u 0 + u 2) +
        ((alpha - 3) / 6) * u 1 + (2 / 3 : ℝ) * u 3) := by ring
  rw [hId] at hDir
  have hTermOne : ((5 + alpha) / 16) * (-((2 / 3 : ℝ) * u 1 + (1 / 3 : ℝ) * u 0)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith only [halphaLo]) hBZero
  have hTermTwo : ((11 - alpha) / 32) * ((2 / 3 : ℝ) * (u 2 - u 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith only [halphaLt]) hCTwo
  have hTermThree : (3 / 8 : ℝ) * (((alpha + 1) / 6) * (u 0 + u 2) +
      ((alpha - 3) / 6) * u 1 + (2 / 3 : ℝ) * u 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by norm_num) hCThree
  have hEqOne : ((5 + alpha) / 16) * (-((2 / 3 : ℝ) * u 1 + (1 / 3 : ℝ) * u 0)) = 0 := by
    linarith only [hDir, hTermOne, hTermTwo, hTermThree]
  have hEqTwo : ((11 - alpha) / 32) * ((2 / 3 : ℝ) * (u 2 - u 1)) = 0 := by
    linarith only [hDir, hTermOne, hTermTwo, hTermThree]
  have hEqThree : ((alpha + 1) / 6) * (u 0 + u 2) +
      ((alpha - 3) / 6) * u 1 + (2 / 3 : ℝ) * u 3 = 0 := by
    linarith only [hDir, hTermOne, hTermTwo, hTermThree]
  have hZ : u 0 = -2 * u 1 := by
    have hMul := (mul_eq_zero.mp hEqOne).resolve_left (by linarith only [halphaLo])
    linarith only [hMul]
  have hTw : u 2 = u 1 := by
    have hMul := (mul_eq_zero.mp hEqTwo).resolve_left (by linarith only [halphaLt])
    linarith only [hMul]
  exact ⟨hZ, hTw, by rw [hZ, hTw] at hEqThree; linarith only [hEqThree]⟩

private lemma sixth_ray_adj_first
    {PointPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c (1 / 6 : ℝ) alpha)
    (halphaLo : 0 ≤ alpha) (halphaLt : alpha < 1)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u : Fin 4 → ℝ}
    (hSup : ∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c 0 k)
    (hDir : 0 ≤ ∑ k : Fin 4, u k * contactQuarterDir c adjFaceSourceZeroBoxIndex k) :
    u 1 = -2 * u 0 ∧ u 2 = u 0 ∧ u 3 = u 0 := by
  obtain ⟨_, ⟨dAZ, dAO, dATw, dATh⟩, _, _, _⟩ := sixth_selected_quarter_directions hc
  obtain ⟨_, _, hBOne, hCTwo, _, hCThree, _⟩ := sixth_tip_zero_chord_inequalities hc hChords hSup
  rw [Fin.sum_univ_four, dAZ, dAO, dATw, dATh] at hDir
  have hId : u 0 * (-2 / 3 : ℝ) + u 1 * (-1 / 12 : ℝ) +
      u 2 * (1 / 6 : ℝ) + u 3 * (1 / 3 : ℝ) =
      (1 / 2 + alpha / 4) * (-((2 / 3 : ℝ) * u 0 + (1 / 3 : ℝ) * u 1)) +
      ((1 - alpha) / 8) * ((2 / 3 : ℝ) * (u 2 - u 0)) +
      (1 / 2 : ℝ) * (((alpha - 3) / 6) * u 0 +
        ((alpha + 1) / 6) * (u 1 + u 2) + (2 / 3 : ℝ) * u 3) := by ring
  rw [hId] at hDir
  have hTermOne : (1 / 2 + alpha / 4) * (-((2 / 3 : ℝ) * u 0 + (1 / 3 : ℝ) * u 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith only [halphaLo]) hBOne
  have hTermTwo : ((1 - alpha) / 8) * ((2 / 3 : ℝ) * (u 2 - u 0)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith only [halphaLt]) hCTwo
  have hTermThree : (1 / 2 : ℝ) * (((alpha - 3) / 6) * u 0 +
      ((alpha + 1) / 6) * (u 1 + u 2) + (2 / 3 : ℝ) * u 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by norm_num) hCThree
  have hEqOne : (1 / 2 + alpha / 4) * (-((2 / 3 : ℝ) * u 0 + (1 / 3 : ℝ) * u 1)) = 0 := by
    linarith only [hDir, hTermOne, hTermTwo, hTermThree]
  have hEqTwo : ((1 - alpha) / 8) * ((2 / 3 : ℝ) * (u 2 - u 0)) = 0 := by
    linarith only [hDir, hTermOne, hTermTwo, hTermThree]
  have hEqThree : ((alpha - 3) / 6) * u 0 +
      ((alpha + 1) / 6) * (u 1 + u 2) + (2 / 3 : ℝ) * u 3 = 0 := by
    linarith only [hDir, hTermOne, hTermTwo, hTermThree]
  have hO : u 1 = -2 * u 0 := by
    have hMul := (mul_eq_zero.mp hEqOne).resolve_left (by linarith only [halphaLo])
    linarith only [hMul]
  have hTw : u 2 = u 0 := by
    have hMul := (mul_eq_zero.mp hEqTwo).resolve_left (by linarith only [halphaLt])
    linarith only [hMul]
  exact ⟨hO, hTw, by rw [hO, hTw] at hEqThree; linarith only [hEqThree]⟩

private lemma sixth_ray_adj_second
    {PointPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c (1 / 6 : ℝ) alpha)
    (halphaLo : 0 ≤ alpha) (halphaLt : alpha < 1)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u : Fin 4 → ℝ}
    (hSup : ∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c 0 k)
    (hDir : 0 ≤ ∑ k : Fin 4, u k * contactQuarterDir c adjFaceSourceZeroSecondBoxIndex k) :
    u 1 = u 0 ∧ u 2 = -2 * u 0 ∧ u 3 = u 0 := by
  obtain ⟨_, _, ⟨dSZ, dSO, dSTw, dSTh⟩, _, _⟩ := sixth_selected_quarter_directions hc
  obtain ⟨_, hCOne, _, _, hBTwo, hCThree, _⟩ := sixth_tip_zero_chord_inequalities hc hChords hSup
  rw [Fin.sum_univ_four, dSZ, dSO, dSTw, dSTh] at hDir
  have hId : u 0 * ((alpha - 7) / 12) + u 1 * ((alpha + 5) / 12) +
      u 2 * (alpha / 12) + u 3 * (1 / 6 : ℝ) =
      ((9 + alpha) / 16) * ((2 / 3 : ℝ) * (u 1 - u 0)) +
      ((1 - alpha) / 8) * (-((2 / 3 : ℝ) * u 0 + (1 / 3 : ℝ) * u 2)) +
      (1 / 4 : ℝ) * (((alpha - 3) / 6) * u 0 +
        ((alpha + 1) / 6) * (u 1 + u 2) + (2 / 3 : ℝ) * u 3) := by ring
  rw [hId] at hDir
  have hTermOne : ((9 + alpha) / 16) * ((2 / 3 : ℝ) * (u 1 - u 0)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith only [halphaLo]) hCOne
  have hTermTwo : ((1 - alpha) / 8) * (-((2 / 3 : ℝ) * u 0 + (1 / 3 : ℝ) * u 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith only [halphaLt]) hBTwo
  have hTermThree : (1 / 4 : ℝ) * (((alpha - 3) / 6) * u 0 +
      ((alpha + 1) / 6) * (u 1 + u 2) + (2 / 3 : ℝ) * u 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by norm_num) hCThree
  have hEqOne : ((9 + alpha) / 16) * ((2 / 3 : ℝ) * (u 1 - u 0)) = 0 := by
    linarith only [hDir, hTermOne, hTermTwo, hTermThree]
  have hEqTwo : ((1 - alpha) / 8) * (-((2 / 3 : ℝ) * u 0 + (1 / 3 : ℝ) * u 2)) = 0 := by
    linarith only [hDir, hTermOne, hTermTwo, hTermThree]
  have hEqThree : ((alpha - 3) / 6) * u 0 +
      ((alpha + 1) / 6) * (u 1 + u 2) + (2 / 3 : ℝ) * u 3 = 0 := by
    linarith only [hDir, hTermOne, hTermTwo, hTermThree]
  have hO : u 1 = u 0 := by
    have hMul := (mul_eq_zero.mp hEqOne).resolve_left (by linarith only [halphaLo])
    linarith only [hMul]
  have hTw : u 2 = -2 * u 0 := by
    have hMul := (mul_eq_zero.mp hEqTwo).resolve_left (by linarith only [halphaLt])
    linarith only [hMul]
  exact ⟨hO, hTw, by rw [hO, hTw] at hEqThree; linarith only [hEqThree]⟩

private lemma sixth_ray_diag_first
    {PointPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c (1 / 6 : ℝ) alpha)
    (halphaLo : 0 ≤ alpha) (halphaLt : alpha < 1)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u : Fin 4 → ℝ}
    (hSup : ∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c 0 k)
    (hDir : 0 ≤ ∑ k : Fin 4, u k * contactQuarterDir c diagFaceSourceZeroBoxIndex k) :
    u 1 = -2 * u 0 ∧ u 2 = u 0 ∧ u 3 = -2 * u 0 := by
  obtain ⟨_, _, _, ⟨dDZ, dDO, dDTw, dDTh⟩, _⟩ := sixth_selected_quarter_directions hc
  obtain ⟨_, _, hBOne, hCTwo, _, _, hBThree⟩ := sixth_tip_zero_chord_inequalities hc hChords hSup
  rw [Fin.sum_univ_four, dDZ, dDO, dDTw, dDTh] at hDir
  have hId : u 0 * ((alpha - 7) / 12) + u 1 * (alpha / 12) +
      u 2 * ((alpha + 5) / 12) + u 3 * (-1 / 12 : ℝ) =
      ((1 - alpha) / 8) * (-((2 / 3 : ℝ) * u 0 + (1 / 3 : ℝ) * u 1)) +
      ((9 + alpha) / 16) * ((2 / 3 : ℝ) * (u 2 - u 0)) +
      (1 / 4 : ℝ) * (((alpha - 3) / 6) * u 0 +
        ((alpha + 1) / 6) * (u 1 + u 2) - (1 / 3 : ℝ) * u 3) := by ring
  rw [hId] at hDir
  have hTermOne : ((1 - alpha) / 8) * (-((2 / 3 : ℝ) * u 0 + (1 / 3 : ℝ) * u 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith only [halphaLt]) hBOne
  have hTermTwo : ((9 + alpha) / 16) * ((2 / 3 : ℝ) * (u 2 - u 0)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith only [halphaLo]) hCTwo
  have hTermThree : (1 / 4 : ℝ) * (((alpha - 3) / 6) * u 0 +
      ((alpha + 1) / 6) * (u 1 + u 2) - (1 / 3 : ℝ) * u 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by norm_num) hBThree
  have hEqOne : ((1 - alpha) / 8) * (-((2 / 3 : ℝ) * u 0 + (1 / 3 : ℝ) * u 1)) = 0 := by
    linarith only [hDir, hTermOne, hTermTwo, hTermThree]
  have hEqTwo : ((9 + alpha) / 16) * ((2 / 3 : ℝ) * (u 2 - u 0)) = 0 := by
    linarith only [hDir, hTermOne, hTermTwo, hTermThree]
  have hEqThree : ((alpha - 3) / 6) * u 0 +
      ((alpha + 1) / 6) * (u 1 + u 2) - (1 / 3 : ℝ) * u 3 = 0 := by
    linarith only [hDir, hTermOne, hTermTwo, hTermThree]
  have hO : u 1 = -2 * u 0 := by
    have hMul := (mul_eq_zero.mp hEqOne).resolve_left (by linarith only [halphaLt])
    linarith only [hMul]
  have hTw : u 2 = u 0 := by
    have hMul := (mul_eq_zero.mp hEqTwo).resolve_left (by linarith only [halphaLo])
    linarith only [hMul]
  exact ⟨hO, hTw, by rw [hO, hTw] at hEqThree; linarith only [hEqThree]⟩

private lemma sixth_ray_diag_perm
    {PointPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c (1 / 6 : ℝ) alpha)
    (halphaLo : 0 ≤ alpha) (halphaLt : alpha < 1)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u : Fin 4 → ℝ}
    (hSup : ∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c 0 k)
    (hDir : 0 ≤ ∑ k : Fin 4,
      u k * permutedQuarterDir (Equiv.swap (1 : Fin 4) 2) c diagFaceSourceZeroBoxIndex k) :
    u 1 = u 0 ∧ u 2 = -2 * u 0 ∧ u 3 = -2 * u 0 := by
  obtain ⟨_, _, _, _, ⟨dPZ, dPO, dPTw, dPTh⟩⟩ := sixth_selected_quarter_directions hc
  obtain ⟨_, hCOne, _, _, hBTwo, _, hBThree⟩ := sixth_tip_zero_chord_inequalities hc hChords hSup
  rw [Fin.sum_univ_four, dPZ, dPO, dPTw, dPTh] at hDir
  have hId : u 0 * ((alpha - 7) / 12) + u 1 * ((alpha + 5) / 12) +
      u 2 * (alpha / 12) + u 3 * (-1 / 12 : ℝ) =
      ((9 + alpha) / 16) * ((2 / 3 : ℝ) * (u 1 - u 0)) +
      ((1 - alpha) / 8) * (-((2 / 3 : ℝ) * u 0 + (1 / 3 : ℝ) * u 2)) +
      (1 / 4 : ℝ) * (((alpha - 3) / 6) * u 0 +
        ((alpha + 1) / 6) * (u 1 + u 2) - (1 / 3 : ℝ) * u 3) := by ring
  rw [hId] at hDir
  have hTermOne : ((9 + alpha) / 16) * ((2 / 3 : ℝ) * (u 1 - u 0)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith only [halphaLo]) hCOne
  have hTermTwo : ((1 - alpha) / 8) * (-((2 / 3 : ℝ) * u 0 + (1 / 3 : ℝ) * u 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith only [halphaLt]) hBTwo
  have hTermThree : (1 / 4 : ℝ) * (((alpha - 3) / 6) * u 0 +
      ((alpha + 1) / 6) * (u 1 + u 2) - (1 / 3 : ℝ) * u 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by norm_num) hBThree
  have hEqOne : ((9 + alpha) / 16) * ((2 / 3 : ℝ) * (u 1 - u 0)) = 0 := by
    linarith only [hDir, hTermOne, hTermTwo, hTermThree]
  have hEqTwo : ((1 - alpha) / 8) * (-((2 / 3 : ℝ) * u 0 + (1 / 3 : ℝ) * u 2)) = 0 := by
    linarith only [hDir, hTermOne, hTermTwo, hTermThree]
  have hEqThree : ((alpha - 3) / 6) * u 0 +
      ((alpha + 1) / 6) * (u 1 + u 2) - (1 / 3 : ℝ) * u 3 = 0 := by
    linarith only [hDir, hTermOne, hTermTwo, hTermThree]
  have hO : u 1 = u 0 := by
    have hMul := (mul_eq_zero.mp hEqOne).resolve_left (by linarith only [halphaLo])
    linarith only [hMul]
  have hTw : u 2 = -2 * u 0 := by
    have hMul := (mul_eq_zero.mp hEqTwo).resolve_left (by linarith only [halphaLt])
    linarith only [hMul]
  exact ⟨hO, hTw, by rw [hO, hTw] at hEqThree; linarith only [hEqThree]⟩

/-- **Five-Box Farkas-Rigid Ray + `stdBasis 0` Determinant Obstruction at `eps = 1 / 6`, `0 ≤ alpha < 1`**:
Forces three blocking vectors onto `[-2, 1, 1, 1]`, `[1, -2, 1, 1]`, `[1, -2, 1, -2]` with lead
scales `≥ 1 / 2`, so their `4 × 4` determinant with `stdBasis 0` has magnitude `≥ 9 / 8 > 1`. -/
theorem not_hasSymmetricGroupPolarCertificate_of_threeVsOne_sixth_sub_one
    {c : Fin 4 → (Fin 4 → ℝ)} {alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c (1 / 6 : ℝ) alpha)
    (halphaLo : 0 ≤ alpha) (halphaLt : alpha < 1) :
    ¬ HasSymmetricGroupPolarCertificate c := by
  rintro ⟨_, _, _, PointPool, PolarPool, _, hChords, _, hMaxDet, hBasis, _, hBlocks⟩
  obtain ⟨uTipOne, huTipOneMem, yTipOne, hyTipOneMem, hSupTipOne, hDirTipOne, hWidTipOne⟩ :=
    hBlocks (Equiv.refl (Fin 4)) 1 edgeSourceOneBoxIndex
  obtain ⟨uAdjFirst, huAdjFirstMem, yAdjFirst, hyAdjFirstMem, hSupAdjFirst, hDirAdjFirst,
    hWidAdjFirst⟩ := hBlocks (Equiv.refl (Fin 4)) 0 adjFaceSourceZeroBoxIndex
  obtain ⟨uAdjSecond, _, _, _, hSupAdjSecond, hDirAdjSecond, hWidAdjSecond⟩ :=
    hBlocks (Equiv.refl (Fin 4)) 0 adjFaceSourceZeroSecondBoxIndex
  obtain ⟨uDiagFirst, huDiagFirstMem, yDiagFirst, hyDiagFirstMem, hSupDiagFirst, hDirDiagFirst,
    hWidDiagFirst⟩ := hBlocks (Equiv.refl (Fin 4)) 0 diagFaceSourceZeroBoxIndex
  obtain ⟨uDiagPerm, _, _, _, hSupDiagPerm, hDirDiagPerm, hWidDiagPerm⟩ :=
    hBlocks (Equiv.swap (1 : Fin 4) 2) 0 diagFaceSourceZeroBoxIndex
  simp only [Equiv.refl_apply, permutedQuarterDir_refl] at hSupTipOne hDirTipOne hWidTipOne
  simp only [Equiv.refl_apply, permutedQuarterDir_refl] at hSupAdjFirst hDirAdjFirst hWidAdjFirst
  simp only [Equiv.refl_apply, permutedQuarterDir_refl] at hSupAdjSecond hDirAdjSecond hWidAdjSecond
  simp only [Equiv.refl_apply, permutedQuarterDir_refl] at hSupDiagFirst hDirDiagFirst hWidDiagFirst
  have hSwapZero : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  rw [hSwapZero] at hSupDiagPerm hWidDiagPerm
  have hRayTipOne := sixth_ray_tip_one hc halphaLo halphaLt hChords hSupTipOne hDirTipOne
  have hRayAdjFirst := sixth_ray_adj_first hc halphaLo halphaLt hChords hSupAdjFirst hDirAdjFirst
  have hRayAdjSecond := sixth_ray_adj_second hc halphaLo halphaLt hChords hSupAdjSecond hDirAdjSecond
  have hRayDiagFirst := sixth_ray_diag_first hc halphaLo halphaLt hChords hSupDiagFirst hDirDiagFirst
  have hRayDiagPerm := sixth_ray_diag_perm hc halphaLo halphaLt hChords hSupDiagPerm hDirDiagPerm
  -- Deduce the four halfspace inequalities on `PointPool` needed to bound widths by `2`.
  have hHalfTipOne : ∀ y ∈ PointPool, -2 * y 0 + y 1 + y 2 + y 3 ≤ 1 := by
    have hNonneg := (sixth_tip_one_chord_inequalities hc hChords hSupTipOne).1
    have hPos : 0 < uTipOne 1 := by
      refine lt_of_le_of_ne hNonneg fun hZero => ?_
      simp only [Fin.sum_univ_four, Fin.isValue, hRayTipOne.1, hRayTipOne.2.1,
        hRayTipOne.2.2, ← hZero] at hWidTipOne
      norm_num at hWidTipOne
    intro y hy
    have hSup := hSupTipOne y hy
    simp only [Fin.sum_univ_four, Fin.isValue, hc.1 1,
      hc.2.1 1 0 (by decide) (by decide), hc.2.1 1 2 (by decide) (by decide),
      hc.2.1 1 3 (by decide) (by decide),
      hRayTipOne.1, hRayTipOne.2.1, hRayTipOne.2.2] at hSup
    norm_num at hSup; nlinarith only [hPos, hSup]
  have hHalfAdjFirst : ∀ y ∈ PointPool, y 0 - 2 * y 1 + y 2 + y 3 ≤ 1 := by
    have hNonneg := (sixth_tip_zero_chord_inequalities hc hChords hSupAdjFirst).1
    have hPos : 0 < uAdjFirst 0 := by
      refine lt_of_le_of_ne hNonneg fun hZero => ?_
      simp only [Fin.sum_univ_four, Fin.isValue, hRayAdjFirst.1, hRayAdjFirst.2.1,
        hRayAdjFirst.2.2, ← hZero] at hWidAdjFirst
      norm_num at hWidAdjFirst
    intro y hy
    have hSup := hSupAdjFirst y hy
    simp only [Fin.sum_univ_four, Fin.isValue, hc.1 0,
      hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
      hc.2.1 0 3 (by decide) (by decide),
      hRayAdjFirst.1, hRayAdjFirst.2.1, hRayAdjFirst.2.2] at hSup
    norm_num at hSup; nlinarith only [hPos, hSup]
  have hHalfAdjSecond : ∀ y ∈ PointPool, y 0 + y 1 - 2 * y 2 + y 3 ≤ 1 := by
    have hNonneg := (sixth_tip_zero_chord_inequalities hc hChords hSupAdjSecond).1
    have hPos : 0 < uAdjSecond 0 := by
      refine lt_of_le_of_ne hNonneg fun hZero => ?_
      simp only [Fin.sum_univ_four, Fin.isValue, hRayAdjSecond.1, hRayAdjSecond.2.1,
        hRayAdjSecond.2.2, ← hZero] at hWidAdjSecond
      norm_num at hWidAdjSecond
    intro y hy
    have hSup := hSupAdjSecond y hy
    simp only [Fin.sum_univ_four, Fin.isValue, hc.1 0,
      hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
      hc.2.1 0 3 (by decide) (by decide),
      hRayAdjSecond.1, hRayAdjSecond.2.1, hRayAdjSecond.2.2] at hSup
    norm_num at hSup; nlinarith only [hPos, hSup]
  have hHalfDiagPerm : ∀ y ∈ PointPool, y 0 + y 1 - 2 * y 2 - 2 * y 3 ≤ 0 := by
    have hNonneg := (sixth_tip_zero_chord_inequalities hc hChords hSupDiagPerm).1
    have hPos : 0 < uDiagPerm 0 := by
      refine lt_of_le_of_ne hNonneg fun hZero => ?_
      simp only [Fin.sum_univ_four, Fin.isValue, hRayDiagPerm.1, hRayDiagPerm.2.1,
        hRayDiagPerm.2.2, ← hZero] at hWidDiagPerm
      norm_num at hWidDiagPerm
    intro y hy
    have hSup := hSupDiagPerm y hy
    simp only [Fin.sum_univ_four, Fin.isValue, hc.1 0,
      hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
      hc.2.1 0 3 (by decide) (by decide),
      hRayDiagPerm.1, hRayDiagPerm.2.1, hRayDiagPerm.2.2] at hSup
    norm_num at hSup; nlinarith only [hPos, hSup]
  -- Pairwise halfspace sums prove `1 / 2 ≤ lead` on `uTipOne`, `uAdjFirst`, and `uDiagFirst`.
  have hTipOneLower : (1 / 2 : ℝ) ≤ uTipOne 1 := by
    have hNonneg := (sixth_tip_one_chord_inequalities hc hChords hSupTipOne).1
    have hA := hHalfAdjFirst yTipOne hyTipOneMem
    have hB := hHalfDiagPerm yTipOne hyTipOneMem
    simp only [Fin.sum_univ_four, Fin.isValue, hc.1 1,
      hc.2.1 1 0 (by decide) (by decide), hc.2.1 1 2 (by decide) (by decide),
      hc.2.1 1 3 (by decide) (by decide),
      hRayTipOne.1, hRayTipOne.2.1, hRayTipOne.2.2] at hWidTipOne
    norm_num at hWidTipOne; nlinarith only [hNonneg, hA, hB, hWidTipOne]
  have hAdjFirstLower : (1 / 2 : ℝ) ≤ uAdjFirst 0 := by
    have hNonneg := (sixth_tip_zero_chord_inequalities hc hChords hSupAdjFirst).1
    have hA := hHalfTipOne yAdjFirst hyAdjFirstMem
    have hB := hHalfDiagPerm yAdjFirst hyAdjFirstMem
    simp only [Fin.sum_univ_four, Fin.isValue, hc.1 0,
      hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
      hc.2.1 0 3 (by decide) (by decide),
      hRayAdjFirst.1, hRayAdjFirst.2.1, hRayAdjFirst.2.2] at hWidAdjFirst
    norm_num at hWidAdjFirst; nlinarith only [hNonneg, hA, hB, hWidAdjFirst]
  have hDiagFirstLower : (1 / 2 : ℝ) ≤ uDiagFirst 0 := by
    have hNonneg := (sixth_tip_zero_chord_inequalities hc hChords hSupDiagFirst).1
    have hA := hHalfTipOne yDiagFirst hyDiagFirstMem
    have hB := hHalfAdjSecond yDiagFirst hyDiagFirstMem
    simp only [Fin.sum_univ_four, Fin.isValue, hc.1 0,
      hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
      hc.2.1 0 3 (by decide) (by decide),
      hRayDiagFirst.1, hRayDiagFirst.2.1, hRayDiagFirst.2.2] at hWidDiagFirst
    norm_num at hWidDiagFirst; nlinarith only [hNonneg, hA, hB, hWidDiagFirst]
  have hBasisZero : stdBasis 0 ∈ PolarPool := hBasis 0
  have hDetMax : |(Matrix.of ![uTipOne, uAdjFirst, uDiagFirst, stdBasis 0]).det| ≤ 1 :=
    hMaxDet ![uTipOne, uAdjFirst, uDiagFirst, stdBasis 0] fun idx =>
      match idx with
      | ⟨0, _⟩ => huTipOneMem
      | ⟨1, _⟩ => huAdjFirstMem
      | ⟨2, _⟩ => huDiagFirstMem
      | ⟨3, _⟩ => hBasisZero
  rw [sixth_rigid_det_eval hRayTipOne hRayAdjFirst hRayDiagFirst] at hDetMax
  have hPair : (1 / 4 : ℝ) ≤ uTipOne 1 * uAdjFirst 0 := by
    nlinarith only [hTipOneLower, hAdjFirstLower]
  have hProd : (1 / 8 : ℝ) ≤ (uTipOne 1 * uAdjFirst 0) * uDiagFirst 0 := by
    nlinarith only [hPair, hDiagFirstLower]
  have hDetHi := (abs_le.mp hDetMax).2
  linarith only [hProd, hDetHi]

/-- Explicit `cornerSourceZeroBoxIndex` closure at `(eps = 1 / 6, alpha = 1)`
(`γ = ![2 / 45, 2 / 45, 2 / 45, 39 / 45]`, `η = 8 / 9`, uniform margin `1 / 45 > 0`). -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_sixth_alpha_one
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hc : IsThreeVsOneContactMatrix c (1 / 6 : ℝ) 1) :
    CoveredBySmallerHomothets K 91 := by
  refine coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone ?_
  let γ : Fin 4 → ℝ := ![(2 / 45 : ℝ), 2 / 45, 2 / 45, 39 / 45]
  obtain ⟨dZ, dO, dTw, dTh⟩ := threeVsOne_contactQuarterDir_cornerSourceZero hc
  refine not_hasSymmetricGroupPolarCertificate_of_orthotope_entry
    (σ := Equiv.refl (Fin 4)) (i := 0) (m := cornerSourceZeroBoxIndex) (γ := γ) (η := 8 / 9)
    (fun k => by fin_cases k <;> norm_num [γ])
    (by simp [Fin.sum_univ_four, γ]; norm_num)
    (by norm_num) ?_
  intro r
  simp only [Equiv.refl_apply, permutedQuarterDir_refl]
  fin_cases r <;>
    { dsimp [weightedContactSum, γ]
      simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, dZ, dO, dTw, dTh, hc.1 0, hc.1 1, hc.1 2, hc.1 3,
        hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
        hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
        hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
        hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
        hc.2.1 2 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
        hc.2.2 2 (by decide)]
      norm_num }

/-- **Complete Unconditional `H_4 ≤ 91` on Critical Hyperplane `eps = 1 / 6` (`0 ≤ alpha ≤ 1`)**. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_sixth_critical
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {alpha : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hc : IsThreeVsOneContactMatrix c (1 / 6 : ℝ) alpha)
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 := by
  rcases lt_or_eq_of_le halphaHi with hLt | rfl
  · exact coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
      (not_hasSymmetricGroupPolarCertificate_of_threeVsOne_sixth_sub_one hc halphaLo hLt)
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_sixth_alpha_one
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc

/-! ## Section 4: Double-Critical Apex `(eps = 1 / 8, alpha = 2 / 3)` & Unified `[1 / 8, 1 / 2)` Closure -/

private lemma eighth_apex_diagFace_rigid_ray
    {PointPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)}
    (hc : IsThreeVsOneContactMatrix c (1 / 8 : ℝ) (2 / 3 : ℝ))
    (hCube : ∀ x ∈ PointPool, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u yMin : Fin 4 → ℝ} (hyMinMem : yMin ∈ PointPool)
    (hSup : ∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c 0 k)
    (hDir : 0 ≤ ∑ k : Fin 4, u k * contactQuarterDir c diagFaceSourceZeroBoxIndex k)
    (hWid : (∑ k : Fin 4, u k * (c 0 k - yMin k)) = 1) :
    (4 / 7 : ℝ) ≤ u 0 ∧ u 1 = u 0 ∧ u 2 = u 0 ∧ u 3 = 0 := by
  obtain ⟨dZ, dO, dTw, dTh⟩ := threeVsOne_contactQuarterDir_diagFaceSourceZero hc
  have hBZero := hSup (c 0 - stdBasis 0) (hChords 0).2
  have hCOne := hSup (c 1) (hChords 1).1
  have hCTwo := hSup (c 2) (hChords 2).1
  have hBThree := hSup (c 3 - stdBasis 3) (hChords 3).2
  simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue, ↓reduceIte,
    hc.1 0, hc.1 1, hc.1 2, hc.1 3,
    hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
    hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
    hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
    hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
    hc.2.1 2 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
    hc.2.2 2 (by decide)] at hBZero hCOne hCTwo hBThree
  norm_num at hBZero hCOne hCTwo hBThree
  rw [Fin.sum_univ_four, dZ, dO, dTw, dTh] at hDir
  norm_num at hDir
  have hO : u 1 = u 0 := by linarith only [hCOne, hCTwo, hBThree, hDir]
  have hTw : u 2 = u 0 := by linarith only [hCOne, hCTwo, hBThree, hDir]
  have hTh : u 3 = 0 := by linarith only [hCOne, hCTwo, hBThree, hDir]
  have huZeroNonneg : 0 ≤ u 0 := by linarith only [hBZero]
  have hyZ := (hCube yMin hyMinMem 0).1
  have hyO := (hCube yMin hyMinMem 1).1
  have hyTw := (hCube yMin hyMinMem 2).1
  simp only [Fin.sum_univ_four, Fin.isValue, hc.1 0,
    hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
    hc.2.1 0 3 (by decide) (by decide), hO, hTw, hTh] at hWid
  norm_num at hWid
  exact ⟨by nlinarith only [huZeroNonneg, hyZ, hyO, hyTw, hWid], hO, hTw, hTh⟩

private lemma eighth_apex_hub_zero_bounds
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)}
    (hc : IsThreeVsOneContactMatrix c (1 / 8 : ℝ) (2 / 3 : ℝ))
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    {w : Fin 4 → ℝ} (hwMem : w ∈ PolarPool)
    (hwEq : (∑ k : Fin 4, w k * (c 3 k - c 0 k)) = 1) :
    (8 / 15 : ℝ) ≤ w 3 ∧ w 3 ≤ 1 ∧
    w 1 - w 0 ≤ (8 / 5 : ℝ) ∧ w 2 - w 0 ≤ (8 / 5 : ℝ) ∧
    (w 1 - w 0) + (w 2 - w 0) = (24 / 5 : ℝ) - 3 * w 3 := by
  have hP := (abs_le.mp (hPolar w hwMem (c 3) (hChords 3).1 (c 3 - stdBasis 3) (hChords 3).2)).2
  have hX := (abs_le.mp (hPolar w hwMem (c 1) (hChords 1).1 (c 0) (hChords 0).1)).2
  have hY := (abs_le.mp (hPolar w hwMem (c 2) (hChords 2).1 (c 0) (hChords 0).1)).2
  simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue, ↓reduceIte,
    hc.1 0, hc.1 1, hc.1 2, hc.1 3,
    hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
    hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
    hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
    hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
    hc.2.1 2 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
    hc.2.2 2 (by decide)] at hP hX hY hwEq
  norm_num at hP hX hY hwEq
  exact ⟨by linarith only [hX, hY, hwEq], by linarith only [hP],
    by linarith only [hX], by linarith only [hY], by linarith only [hwEq]⟩

private lemma eighth_apex_hub_one_bounds
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)}
    (hc : IsThreeVsOneContactMatrix c (1 / 8 : ℝ) (2 / 3 : ℝ))
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    {w : Fin 4 → ℝ} (hwMem : w ∈ PolarPool)
    (hwEq : (∑ k : Fin 4, w k * (c 3 k - c 1 k)) = 1) :
    (8 / 15 : ℝ) ≤ w 3 ∧ w 3 ≤ 1 ∧
    w 2 - w 1 ≤ (8 / 5 : ℝ) ∧ w 0 - w 1 ≤ (8 / 5 : ℝ) ∧
    (w 2 - w 1) + (w 0 - w 1) = (24 / 5 : ℝ) - 3 * w 3 := by
  have hP := (abs_le.mp (hPolar w hwMem (c 3) (hChords 3).1 (c 3 - stdBasis 3) (hChords 3).2)).2
  have hX := (abs_le.mp (hPolar w hwMem (c 2) (hChords 2).1 (c 1) (hChords 1).1)).2
  have hY := (abs_le.mp (hPolar w hwMem (c 0) (hChords 0).1 (c 1) (hChords 1).1)).2
  simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue, ↓reduceIte,
    hc.1 0, hc.1 1, hc.1 2, hc.1 3,
    hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
    hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
    hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
    hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
    hc.2.1 2 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
    hc.2.2 2 (by decide)] at hP hX hY hwEq
  norm_num at hP hX hY hwEq
  exact ⟨by linarith only [hX, hY, hwEq], by linarith only [hP],
    by linarith only [hX], by linarith only [hY], by linarith only [hwEq]⟩

private lemma eighth_apex_hub_two_bounds
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)}
    (hc : IsThreeVsOneContactMatrix c (1 / 8 : ℝ) (2 / 3 : ℝ))
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    {w : Fin 4 → ℝ} (hwMem : w ∈ PolarPool)
    (hwEq : (∑ k : Fin 4, w k * (c 3 k - c 2 k)) = 1) :
    (8 / 15 : ℝ) ≤ w 3 ∧ w 3 ≤ 1 ∧
    w 0 - w 2 ≤ (8 / 5 : ℝ) ∧ w 1 - w 2 ≤ (8 / 5 : ℝ) ∧
    (w 0 - w 2) + (w 1 - w 2) = (24 / 5 : ℝ) - 3 * w 3 := by
  have hP := (abs_le.mp (hPolar w hwMem (c 3) (hChords 3).1 (c 3 - stdBasis 3) (hChords 3).2)).2
  have hX := (abs_le.mp (hPolar w hwMem (c 0) (hChords 0).1 (c 2) (hChords 2).1)).2
  have hY := (abs_le.mp (hPolar w hwMem (c 1) (hChords 1).1 (c 2) (hChords 2).1)).2
  simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue, ↓reduceIte,
    hc.1 0, hc.1 1, hc.1 2, hc.1 3,
    hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
    hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
    hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
    hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
    hc.2.1 2 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
    hc.2.2 2 (by decide)] at hP hX hY hwEq
  norm_num at hP hX hY hwEq
  exact ⟨by linarith only [hX, hY, hwEq], by linarith only [hP],
    by linarith only [hX], by linarith only [hY], by linarith only [hwEq]⟩

private lemma eighth_apex_det_identities {wZero wOne wTwo uDF : Fin 4 → ℝ}
    (hRay : uDF 1 = uDF 0 ∧ uDF 2 = uDF 0 ∧ uDF 3 = 0) :
    -(Matrix.of ![wZero, wOne, uDF, stdBasis 2]).det =
      uDF 0 * (wOne 3 * (wZero 1 - wZero 0) + wZero 3 * (wOne 0 - wOne 1)) ∧
    -(Matrix.of ![wOne, wTwo, uDF, stdBasis 0]).det =
      uDF 0 * (wTwo 3 * (wOne 2 - wOne 1) + wOne 3 * (wTwo 1 - wTwo 2)) ∧
    -(Matrix.of ![wTwo, wZero, uDF, stdBasis 1]).det =
      uDF 0 * (wZero 3 * (wTwo 0 - wTwo 2) + wTwo 3 * (wZero 2 - wZero 0)) ∧
    -(Matrix.of ![wZero, wOne, wTwo, uDF]).det =
      uDF 0 * (wZero 3 * ((wOne 2 - wOne 1) * (wTwo 0 - wTwo 2) -
          (wOne 2 - wOne 1) * (wTwo 1 - wTwo 2) + (wOne 0 - wOne 1) * (wTwo 1 - wTwo 2)) +
        wOne 3 * ((wTwo 0 - wTwo 2) * (wZero 1 - wZero 0) -
          (wTwo 0 - wTwo 2) * (wZero 2 - wZero 0) + (wTwo 1 - wTwo 2) * (wZero 2 - wZero 0)) +
        wTwo 3 * ((wZero 1 - wZero 0) * (wOne 2 - wOne 1) -
          (wZero 1 - wZero 0) * (wOne 0 - wOne 1) + (wZero 2 - wZero 0) * (wOne 0 - wOne 1))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    { rw [crit_det_four_rows_eq]; dsimp [critDetThreeCols, stdBasis]
      rw [hRay.1, hRay.2.1, hRay.2.2]
      ring }

private lemma quad_factor_ge_thirty_two_twenty_fifths {a b c d : ℝ}
    (haLo : (6 / 5 : ℝ) ≤ a) (haHi : a ≤ (8 / 5 : ℝ))
    (hbLo : (6 / 5 : ℝ) ≤ b) (hcLo : (6 / 5 : ℝ) ≤ c)
    (hdLo : (6 / 5 : ℝ) ≤ d) (hdHi : d ≤ (8 / 5 : ℝ)) :
    (32 / 25 : ℝ) ≤ a * b - a * d + c * d := by
  have hId : (a * b - a * d + c * d) - (32 / 25 : ℝ) =
      (2 / 5 : ℝ) * ((8 / 5 : ℝ) - a) + (6 / 5 : ℝ) * (b - (6 / 5 : ℝ)) +
      (a - (6 / 5 : ℝ)) * ((b - (6 / 5 : ℝ)) + ((8 / 5 : ℝ) - d)) +
      (c - (6 / 5 : ℝ)) * d := by ring
  have hTermThree : 0 ≤ (a - (6 / 5 : ℝ)) * ((b - (6 / 5 : ℝ)) + ((8 / 5 : ℝ) - d)) :=
    mul_nonneg (by linarith only [haLo]) (by linarith only [hbLo, hdHi])
  have hTermFour : 0 ≤ (c - (6 / 5 : ℝ)) * d :=
    mul_nonneg (by linarith only [hcLo]) (by linarith only [hdLo])
  linarith only [hId, haHi, hbLo, hTermThree, hTermFour]

private lemma multilinear_apex_pos {pA pB pC : ℝ}
    (hALo : (2 / 3 : ℝ) ≤ pA) (hAHi : pA ≤ 1)
    (hBLo : (8 / 15 : ℝ) ≤ pB) (hBHi : pB ≤ 1)
    (hCLo : (8 / 15 : ℝ) ≤ pC) (hCHi : pC ≤ 1) :
    pA + pB + pC <
      (4 / 7 : ℝ) * (pB * pC * ((24 / 5 : ℝ) - 3 * pA) +
        pC * pA * ((24 / 5 : ℝ) - 3 * pB) + pA * pB * ((24 / 5 : ℝ) - 3 * pC)) := by
  let lA : ℝ := (pA - 2 / 3) / (1 / 3)
  let rA : ℝ := (1 - pA) / (1 / 3)
  let lB : ℝ := (pB - 8 / 15) / (7 / 15)
  let rB : ℝ := (1 - pB) / (7 / 15)
  let lC : ℝ := (pC - 8 / 15) / (7 / 15)
  let rC : ℝ := (1 - pC) / (7 / 15)
  have hId : (4 / 7 : ℝ) * (pB * pC * ((24 / 5 : ℝ) - 3 * pA) +
        pC * pA * ((24 / 5 : ℝ) - 3 * pB) + pA * pB * ((24 / 5 : ℝ) - 3 * pC)) -
        (pA + pB + pC) =
      (58 / 2625 : ℝ) * (rA * rB * rC) +
      (5 / 21 : ℝ) * (rA * rB * lC) +
      (5 / 21 : ℝ) * (rA * lB * rC) +
      (32 / 105 : ℝ) * (rA * lB * lC) +
      (463 / 2625 : ℝ) * (lA * rB * rC) +
      (206 / 525 : ℝ) * (lA * rB * lC) +
      (206 / 525 : ℝ) * (lA * lB * rC) +
      (3 / 35 : ℝ) * (lA * lB * lC) := by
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

/-- **Double-Critical Apex Polar Contradiction (`eps = 1 / 8`, `alpha = 2 / 3`)**:
Refutes `HasSubcaseTwoBPolarCertificate c` (without needing `S_4` permutations) at the exact
intersection `(eps = 1 / 8, alpha = 2 / 3)` of the `diagFace` and `adjFace` critical curves. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_eighth_apex
    {c : Fin 4 → (Fin 4 → ℝ)}
    (hc : IsThreeVsOneContactMatrix c (1 / 8 : ℝ) (2 / 3 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  rintro ⟨_, _, _, PointPool, PolarPool, hCube, hChords, hPolar, hMaxDet, hBasis,
    hPairs, hBlocks⟩
  obtain ⟨uDF, huDFMem, yMin, hyMinMem, hSupDF, hDirDF, hWidDF⟩ :=
    hBlocks 0 diagFaceSourceZeroBoxIndex
  obtain ⟨huDFLo, hRayDF⟩ :=
    eighth_apex_diagFace_rigid_ray hc hCube hChords hyMinMem hSupDF hDirDF hWidDF
  obtain ⟨wZero, hwZeroMem, hwZeroEq⟩ := hPairs 3 0 (by decide)
  obtain ⟨wOne, hwOneMem, hwOneEq⟩ := hPairs 3 1 (by decide)
  obtain ⟨wTwo, hwTwoMem, hwTwoEq⟩ := hPairs 3 2 (by decide)
  obtain ⟨hpZLo, hpZHi, hXZHi, hYZHi, hSumZ⟩ :=
    eighth_apex_hub_zero_bounds hc hChords hPolar hwZeroMem hwZeroEq
  obtain ⟨hpOLo, hpOHi, hXOHi, hYOHi, hSumO⟩ :=
    eighth_apex_hub_one_bounds hc hChords hPolar hwOneMem hwOneEq
  obtain ⟨hpTwLo, hpTwHi, hXTwHi, hYTwHi, hSumTw⟩ :=
    eighth_apex_hub_two_bounds hc hChords hPolar hwTwoMem hwTwoEq
  obtain ⟨hIdZO, hIdOTw, hIdTwZ, hIdFour⟩ :=
    eighth_apex_det_identities (wZero := wZero) (wOne := wOne) (wTwo := wTwo) hRayDF
  have hBasisZero : stdBasis 0 ∈ PolarPool := hBasis 0
  have hBasisOne : stdBasis 1 ∈ PolarPool := hBasis 1
  have hBasisTwo : stdBasis 2 ∈ PolarPool := hBasis 2
  have hDetZO : -(Matrix.of ![wZero, wOne, uDF, stdBasis 2]).det ≤ 1 := by
    have hAbs := hMaxDet ![wZero, wOne, uDF, stdBasis 2] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwZeroMem
      | ⟨1, _⟩ => hwOneMem
      | ⟨2, _⟩ => huDFMem
      | ⟨3, _⟩ => hBasisTwo
    linarith only [(abs_le.mp hAbs).1]
  have hDetOTw : -(Matrix.of ![wOne, wTwo, uDF, stdBasis 0]).det ≤ 1 := by
    have hAbs := hMaxDet ![wOne, wTwo, uDF, stdBasis 0] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwOneMem
      | ⟨1, _⟩ => hwTwoMem
      | ⟨2, _⟩ => huDFMem
      | ⟨3, _⟩ => hBasisZero
    linarith only [(abs_le.mp hAbs).1]
  have hDetTwZ : -(Matrix.of ![wTwo, wZero, uDF, stdBasis 1]).det ≤ 1 := by
    have hAbs := hMaxDet ![wTwo, wZero, uDF, stdBasis 1] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwTwoMem
      | ⟨1, _⟩ => hwZeroMem
      | ⟨2, _⟩ => huDFMem
      | ⟨3, _⟩ => hBasisOne
    linarith only [(abs_le.mp hAbs).1]
  have hDetFour : -(Matrix.of ![wZero, wOne, wTwo, uDF]).det ≤ 1 := by
    have hAbs := hMaxDet ![wZero, wOne, wTwo, uDF] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwZeroMem
      | ⟨1, _⟩ => hwOneMem
      | ⟨2, _⟩ => hwTwoMem
      | ⟨3, _⟩ => huDFMem
    linarith only [(abs_le.mp hAbs).1]
  rw [hIdZO] at hDetZO
  rw [hIdOTw] at hDetOTw
  rw [hIdTwZ] at hDetTwZ
  rw [hIdFour] at hDetFour
  -- Nonnegativity of `X_i, Y_i ≥ 1 / 5 > 0`.
  have hXZLo : (1 / 5 : ℝ) ≤ wZero 1 - wZero 0 := by linarith only [hSumZ, hpZHi, hYZHi]
  have hYZLo : (1 / 5 : ℝ) ≤ wZero 2 - wZero 0 := by linarith only [hSumZ, hpZHi, hXZHi]
  have hXOLo : (1 / 5 : ℝ) ≤ wOne 2 - wOne 1 := by linarith only [hSumO, hpOHi, hYOHi]
  have hYOLo : (1 / 5 : ℝ) ≤ wOne 0 - wOne 1 := by linarith only [hSumO, hpOHi, hXOHi]
  have hXTwLo : (1 / 5 : ℝ) ≤ wTwo 0 - wTwo 2 := by linarith only [hSumTw, hpTwHi, hYTwHi]
  have hYTwLo : (1 / 5 : ℝ) ≤ wTwo 1 - wTwo 2 := by linarith only [hSumTw, hpTwHi, hXTwHi]
  by_cases hAllSmall : wZero 3 ≤ (2 / 3 : ℝ) ∧ wOne 3 ≤ (2 / 3 : ℝ) ∧ wTwo 3 ≤ (2 / 3 : ℝ)
  · obtain ⟨hZS, hOS, hTwS⟩ := hAllSmall
    have hQZero := quad_factor_ge_thirty_two_twenty_fifths
      (a := wOne 2 - wOne 1) (b := wTwo 0 - wTwo 2)
      (c := wOne 0 - wOne 1) (d := wTwo 1 - wTwo 2)
      (by linarith only [hSumO, hOS, hYOHi]) hXOHi
      (by linarith only [hSumTw, hTwS, hYTwHi])
      (by linarith only [hSumO, hOS, hXOHi])
      (by linarith only [hSumTw, hTwS, hXTwHi]) hYTwHi
    have hQOne := quad_factor_ge_thirty_two_twenty_fifths
      (a := wTwo 0 - wTwo 2) (b := wZero 1 - wZero 0)
      (c := wTwo 1 - wTwo 2) (d := wZero 2 - wZero 0)
      (by linarith only [hSumTw, hTwS, hYTwHi]) hXTwHi
      (by linarith only [hSumZ, hZS, hYZHi])
      (by linarith only [hSumTw, hTwS, hXTwHi])
      (by linarith only [hSumZ, hZS, hXZHi]) hYZHi
    have hQTwo := quad_factor_ge_thirty_two_twenty_fifths
      (a := wZero 1 - wZero 0) (b := wOne 2 - wOne 1)
      (c := wZero 2 - wZero 0) (d := wOne 0 - wOne 1)
      (by linarith only [hSumZ, hZS, hYZHi]) hXZHi
      (by linarith only [hSumO, hOS, hYOHi])
      (by linarith only [hSumZ, hZS, hXZHi])
      (by linarith only [hSumO, hOS, hXOHi]) hYOHi
    have hMZero := mul_le_mul_of_nonneg_left hQZero (by linarith only [hpZLo])
    have hMOne := mul_le_mul_of_nonneg_left hQOne (by linarith only [hpOLo])
    have hMTwo := mul_le_mul_of_nonneg_left hQTwo (by linarith only [hpTwLo])
    have hInnerGe : (256 / 125 : ℝ) ≤
        wZero 3 * ((wOne 2 - wOne 1) * (wTwo 0 - wTwo 2) -
          (wOne 2 - wOne 1) * (wTwo 1 - wTwo 2) + (wOne 0 - wOne 1) * (wTwo 1 - wTwo 2)) +
        wOne 3 * ((wTwo 0 - wTwo 2) * (wZero 1 - wZero 0) -
          (wTwo 0 - wTwo 2) * (wZero 2 - wZero 0) + (wTwo 1 - wTwo 2) * (wZero 2 - wZero 0)) +
        wTwo 3 * ((wZero 1 - wZero 0) * (wOne 2 - wOne 1) -
          (wZero 1 - wZero 0) * (wOne 0 - wOne 1) + (wZero 2 - wZero 0) * (wOne 0 - wOne 1)) := by
      linarith only [hpZLo, hpOLo, hpTwLo, hMZero, hMOne, hMTwo]
    have hFourGe : (1024 / 875 : ℝ) ≤
        uDF 0 * (wZero 3 * ((wOne 2 - wOne 1) * (wTwo 0 - wTwo 2) -
          (wOne 2 - wOne 1) * (wTwo 1 - wTwo 2) + (wOne 0 - wOne 1) * (wTwo 1 - wTwo 2)) +
        wOne 3 * ((wTwo 0 - wTwo 2) * (wZero 1 - wZero 0) -
          (wTwo 0 - wTwo 2) * (wZero 2 - wZero 0) + (wTwo 1 - wTwo 2) * (wZero 2 - wZero 0)) +
        wTwo 3 * ((wZero 1 - wZero 0) * (wOne 2 - wOne 1) -
          (wZero 1 - wZero 0) * (wOne 0 - wOne 1) + (wZero 2 - wZero 0) * (wOne 0 - wOne 1))) := by
      nlinarith only [huDFLo, hInnerGe]
    linarith only [hFourGe, hDetFour]
  · have hDZO : (4 / 7 : ℝ) * (wOne 3 * (wZero 1 - wZero 0) + wZero 3 * (wOne 0 - wOne 1)) ≤ 1 := by
      have hNonneg : 0 ≤ wOne 3 * (wZero 1 - wZero 0) + wZero 3 * (wOne 0 - wOne 1) :=
        add_nonneg (mul_nonneg (by linarith only [hpOLo]) (by linarith only [hXZLo]))
          (mul_nonneg (by linarith only [hpZLo]) (by linarith only [hYOLo]))
      nlinarith only [huDFLo, hNonneg, hDetZO]
    have hDOTw : (4 / 7 : ℝ) * (wTwo 3 * (wOne 2 - wOne 1) + wOne 3 * (wTwo 1 - wTwo 2)) ≤ 1 := by
      have hNonneg : 0 ≤ wTwo 3 * (wOne 2 - wOne 1) + wOne 3 * (wTwo 1 - wTwo 2) :=
        add_nonneg (mul_nonneg (by linarith only [hpTwLo]) (by linarith only [hXOLo]))
          (mul_nonneg (by linarith only [hpOLo]) (by linarith only [hYTwLo]))
      nlinarith only [huDFLo, hNonneg, hDetOTw]
    have hDTwZ : (4 / 7 : ℝ) * (wZero 3 * (wTwo 0 - wTwo 2) + wTwo 3 * (wZero 2 - wZero 0)) ≤ 1 := by
      have hNonneg : 0 ≤ wZero 3 * (wTwo 0 - wTwo 2) + wTwo 3 * (wZero 2 - wZero 0) :=
        add_nonneg (mul_nonneg (by linarith only [hpZLo]) (by linarith only [hXTwLo]))
          (mul_nonneg (by linarith only [hpTwLo]) (by linarith only [hYZLo]))
      nlinarith only [huDFLo, hNonneg, hDetTwZ]
    have hWeightedLe :
        (4 / 7 : ℝ) * (wOne 3 * wTwo 3 * ((24 / 5 : ℝ) - 3 * wZero 3) +
          wTwo 3 * wZero 3 * ((24 / 5 : ℝ) - 3 * wOne 3) +
          wZero 3 * wOne 3 * ((24 / 5 : ℝ) - 3 * wTwo 3)) ≤
          wZero 3 + wOne 3 + wTwo 3 := by
      have hWFirst := mul_le_mul_of_nonneg_left hDZO (by linarith only [hpTwLo])
      have hWSecond := mul_le_mul_of_nonneg_left hDOTw (by linarith only [hpZLo])
      have hWThird := mul_le_mul_of_nonneg_left hDTwZ (by linarith only [hpOLo])
      have hIdSum : wTwo 3 * ((4 / 7 : ℝ) * (wOne 3 * (wZero 1 - wZero 0) +
            wZero 3 * (wOne 0 - wOne 1))) +
          wZero 3 * ((4 / 7 : ℝ) * (wTwo 3 * (wOne 2 - wOne 1) +
            wOne 3 * (wTwo 1 - wTwo 2))) +
          wOne 3 * ((4 / 7 : ℝ) * (wZero 3 * (wTwo 0 - wTwo 2) +
            wTwo 3 * (wZero 2 - wZero 0))) =
          (4 / 7 : ℝ) * (wOne 3 * wTwo 3 * ((wZero 1 - wZero 0) + (wZero 2 - wZero 0)) +
            wTwo 3 * wZero 3 * ((wOne 2 - wOne 1) + (wOne 0 - wOne 1)) +
            wZero 3 * wOne 3 * ((wTwo 0 - wTwo 2) + (wTwo 1 - wTwo 2))) := by ring
      rw [hSumZ, hSumO, hSumTw] at hIdSum
      linarith only [hWFirst, hWSecond, hWThird, hIdSum]
    have hWeightedGt :
        wZero 3 + wOne 3 + wTwo 3 <
          (4 / 7 : ℝ) * (wOne 3 * wTwo 3 * ((24 / 5 : ℝ) - 3 * wZero 3) +
            wTwo 3 * wZero 3 * ((24 / 5 : ℝ) - 3 * wOne 3) +
            wZero 3 * wOne 3 * ((24 / 5 : ℝ) - 3 * wTwo 3)) := by
      by_cases hZGe : (2 / 3 : ℝ) ≤ wZero 3
      · exact multilinear_apex_pos hZGe hpZHi hpOLo hpOHi hpTwLo hpTwHi
      · by_cases hOGe : (2 / 3 : ℝ) ≤ wOne 3
        · have hCyc := multilinear_apex_pos hOGe hpOHi hpTwLo hpTwHi hpZLo hpZHi
          linarith only [hCyc]
        · have hTwGe : (2 / 3 : ℝ) ≤ wTwo 3 := by
            by_contra hTwNot
            exact hAllSmall ⟨le_of_lt (not_le.mp hZGe), le_of_lt (not_le.mp hOGe),
              le_of_lt (not_le.mp hTwNot)⟩
          have hCyc := multilinear_apex_pos hTwGe hpTwHi hpZLo hpZHi hpOLo hpOHi
          linarith only [hCyc]
    linarith only [hWeightedLe, hWeightedGt]

/-- Unconditional `H_4 ≤ 91` at the double-critical apex `(eps = 1 / 8, alpha = 2 / 3)`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_eighth_apex
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hc : IsThreeVsOneContactMatrix c (1 / 8 : ℝ) (2 / 3 : ℝ)) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_eighth_apex hc
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- **Complete Unconditional `H_4 ≤ 91` on Critical Hyperplane `eps = 1 / 8` (`0 ≤ alpha ≤ 1`)**. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_eighth_critical
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {alpha : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hc : IsThreeVsOneContactMatrix c (1 / 8 : ℝ) alpha)
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 := by
  rcases lt_trichotomy alpha (2 / 3 : ℝ) with hLt | rfl | hGt
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_diagFace_branch
      hcomp hconv hint hcube ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      (by norm_num) (by norm_num) halphaLo halphaHi (by linarith only [hLt])
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_eighth_apex
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_sharp_adjFace_branch
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      (by norm_num) (by norm_num) halphaLo halphaHi (by linarith only [hGt])

/-- **Complete Unconditional `H_4 ≤ 91` Throughout `[1 / 8, 1 / 2) × [0, 1]` on the `3`-vs-`1` Cone**:
Every `3`-vs-`1` Case-2 body with `1 / 8 ≤ eps < 1 / 2` and `0 ≤ alpha ≤ 1` — including all
three critical hyperplanes `eps = 1 / 8`, `eps = 1 / 6`, and `eps = 1 / 4` — is covered by
`91` smaller positive homothets. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_ge_eighth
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
    (hepsLo : (1 / 8 : ℝ) ≤ eps) (hepsHi : eps < (1 / 2 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 := by
  rcases lt_or_eq_of_le hepsLo with hGtEighth | rfl
  · rcases lt_trichotomy eps (1 / 6 : ℝ) with hLtSixth | rfl | hGtSixth
    · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_eighth_to_sixth
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
        hGtEighth hLtSixth halphaLo halphaHi
    · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_sixth_critical
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
        halphaLo halphaHi
    · rcases lt_trichotomy eps (1 / 4 : ℝ) with hLtQuarter | rfl | hGtQuarter
      · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_adjFace_branch
          hcomp hconv hint hcube ha hLower hcMem hcRel hcUniq hεPos hεCone hc
          hGtSixth hLtQuarter halphaLo halphaHi
      · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_quarter_critical
          hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
          halphaLo halphaHi
      · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_outer_eps
          hcomp hconv hint hcube ha hLower hcMem hcRel hcUniq hεPos hεCone hc
          hGtQuarter hepsHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_eighth_critical
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      halphaLo halphaHi

/-- **Master `3`-vs-`1` Closure Outside the Compact Sub-Eighth Polar Triangle**:
Unconditional `H_4 ≤ 91` for every `(eps, alpha) ∈ (0, 1 / 2) × [0, 1]` satisfying ANY of:
`eps < 1 / 256`, `1 / 8 ≤ eps`, `alpha * (3 - 12 * eps) < 1`,
`1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps)`, or `(eps ≤ 1 / 80 ∧ 7 / 8 ≤ alpha)`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window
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
    (hepsPos : 0 < eps) (hepsHi : eps < (1 / 2 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1)
    (hRegime :
      eps < (1 / 256 : ℝ) ∨
      (1 / 8 : ℝ) ≤ eps ∨
      alpha * (3 - 12 * eps) < 1 ∨
      1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps) ∨
      (eps ≤ (1 / 80 : ℝ) ∧ (7 / 8 : ℝ) ≤ alpha)) :
    CoveredBySmallerHomothets K 91 := by
  by_cases hGeEighth : (1 / 8 : ℝ) ≤ eps
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_ge_eighth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hGeEighth hepsHi halphaLo halphaHi
  · have hLtEighth : eps < (1 / 8 : ℝ) := not_le.mp hGeEighth
    rcases hRegime with hTiny | hGe | hDF | hAF | ⟨hSmall, hHigh⟩
    · refine coveredBySmallerHomothets_ninety_one_near_midpoint_wide
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone ?_
      intro p q hqp
      by_cases hpThree : p = 3
      · subst hpThree
        rw [hc.2.2 q hqp, show 1 / 2 + alpha * eps - 1 / 2 = alpha * eps by ring,
          abs_of_nonneg (mul_nonneg halphaLo (le_of_lt hepsPos))]
        nlinarith only [hepsPos, hTiny, halphaHi]
      · rw [hc.2.1 p q (Ne.symm hqp) hpThree, show 1 / 2 - eps - 1 / 2 = -eps by ring,
          abs_neg, abs_of_pos hepsPos]
        exact hTiny
    · exact False.elim (hGeEighth hGe)
    · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_diagFace_branch
        hcomp hconv hint hcube ha hLower hcMem hcRel hcUniq hεPos hεCone hc
        hepsPos (by linarith only [hLtEighth]) halphaLo halphaHi hDF
    · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_sharp_adjFace_branch
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
        hepsPos (by linarith only [hLtEighth]) halphaLo halphaHi hAF
    · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_high_alpha_small_eps
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
        (le_of_lt hepsPos) hSmall hHigh halphaHi

/-! ## Section 5: General `12`-Dimensional Parallel-Slab, Row-Sum Partition, and Open Corner Cone -/

/-- **Universal `12`D Parallel-Slab Trapping for Pair Separation Witnesses**:
Every pair witness `w ∈ PolarPool` satisfying `∑ k, w k * (c p k - c q k) = 1` simultaneously
supports `PointPool` from below at `c q` and from above at `c p`. -/
theorem polar_pair_parallel_slab_bounds
    {c : Fin 4 → (Fin 4 → ℝ)} {PointPool PolarPool : Set (Fin 4 → ℝ)}
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    {p q : Fin 4} {w y : Fin 4 → ℝ} (hw : w ∈ PolarPool)
    (hwPair : (∑ k : Fin 4, w k * (c p k - c q k)) = 1)
    (hyMem : y ∈ PointPool) :
    (∑ k : Fin 4, w k * c q k) ≤ (∑ k : Fin 4, w k * y k) ∧
    (∑ k : Fin 4, w k * y k) ≤ (∑ k : Fin 4, w k * c p k) := by
  have hLower := polar_witness_cross_truncation hChords hPolar hw hwPair hyMem
  have hUpperDiff := (abs_le.mp (hPolar w hw y hyMem (c q) (hChords q).1)).2
  have hIdLo : (∑ k : Fin 4, w k * y k) - (∑ k : Fin 4, w k * c q k) =
      ∑ k : Fin 4, w k * (y k - c q k) := by simp only [Fin.sum_univ_four]; ring
  have hIdHi : (∑ k : Fin 4, w k * c p k) - (∑ k : Fin 4, w k * y k) =
      (∑ k : Fin 4, w k * (c p k - c q k)) - ∑ k : Fin 4, w k * (y k - c q k) := by
    simp only [Fin.sum_univ_four]; ring
  exact ⟨by linarith only [hLower, hIdLo], by linarith only [hUpperDiff, hwPair, hIdHi]⟩

/-- **General `12`D Near-Midpoint Row-Sum Dichotomy**:
For every putative `Subcase-2b` polar certificate inside `|c p q - 1 / 2| ≤ eps` (`34 * eps ≤ 1`),
at least one off-diagonal entry satisfies `1 / 256 ≤ |c p q - 1 / 2|` AND at least one contact row
`i : Fin 4` has off-diagonal sum `∑ j ∈ Finset.univ.erase i, c i j ≤ 3 / 2` (strictly `< 3 / 2`
whenever any row has off-diagonal sum `> 3 / 2`, such as in `3`-vs-`1` configurations). -/
theorem polar_exists_outer_tilted_row_near_midpoint
    {c : Fin 4 → (Fin 4 → ℝ)} {eps : ℝ}
    (hEpsNonneg : 0 ≤ eps) (hEpsBound : 34 * eps ≤ 1)
    (hCert : HasSubcaseTwoBPolarCertificate c)
    (hcMid : ∀ p q : Fin 4, q ≠ p → |c p q - 1 / 2| ≤ eps) :
    (∃ p q : Fin 4, q ≠ p ∧ (1 / 256 : ℝ) ≤ |c p q - 1 / 2|) ∧
    (∃ i : Fin 4, (∑ j ∈ Finset.univ.erase i, c i j) ≤ (3 / 2 : ℝ)) ∧
    ((∃ h : Fin 4, (3 / 2 : ℝ) < ∑ j ∈ Finset.univ.erase h, c h j) →
      ∃ i : Fin 4, (∑ j ∈ Finset.univ.erase i, c i j) < (3 / 2 : ℝ)) := by
  have hNotTiny : ¬ (∀ p q : Fin 4, q ≠ p → |c p q - 1 / 2| < (1 / 256 : ℝ)) :=
    fun hTiny => not_hasSubcaseTwoBPolarCertificate_near_midpoint_wide hTiny hCert
  push Not at hNotTiny
  have hTotLe := polar_total_offDiag_sum_le_six_near_midpoint hEpsNonneg hEpsBound hCert hcMid
  rw [Fin.sum_univ_four] at hTotLe
  refine ⟨hNotTiny, ?_, ?_⟩
  · by_contra hAllGt
    push Not at hAllGt
    have hZ := hAllGt 0; have hO := hAllGt 1; have hTw := hAllGt 2; have hTh := hAllGt 3
    linarith only [hTotLe, hZ, hO, hTw, hTh]
  · rintro ⟨h, hhGt⟩
    by_contra hAllGe
    push Not at hAllGe
    have hZ := hAllGe 0; have hO := hAllGe 1; have hTw := hAllGe 2; have hTh := hAllGe 3
    have hIdx : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by fin_cases h <;> simp
    rcases hIdx with rfl | rfl | rfl | rfl <;> linarith only [hTotLe, hhGt, hZ, hO, hTw, hTh]

/-- **General `12`-Dimensional Asymmetric Open Corner Hypercube (`S_4`-Hub-Indexed)**:
For **any** hub facet `h : Fin 4` and **any** asymmetric `12`-dimensional contact matrix `c`
satisfying `c k k = 1`, `|c i j - 1 / 4| < 1 / 20` (`i ≠ j`, `i ≠ h`), and
`|c h j - 3 / 4| < 1 / 20` (`j ≠ h`), `HasSymmetricGroupPolarCertificate c` is impossible
(closing four disjoint `12`-dimensional open `ℓ_∞`-hypercubes of side `1 / 10` in `(0, 1)^{12}`). -/
theorem not_hasSymmetricGroupPolarCertificate_of_general_corner_cone
    {c : Fin 4 → (Fin 4 → ℝ)} (h : Fin 4)
    (hcTop : ∀ k : Fin 4, c k k = 1)
    (hcInner : ∀ i j : Fin 4, i ≠ j → i ≠ h → |c i j - 1 / 4| < (1 / 20 : ℝ))
    (hcHub : ∀ j : Fin 4, j ≠ h → |c h j - 3 / 4| < (1 / 20 : ℝ)) :
    ¬ HasSymmetricGroupPolarCertificate c := by
  intro hCert
  let τ : Equiv.Perm (Fin 4) := Equiv.swap h 3
  have hCertPerm : HasSymmetricGroupPolarCertificate (permutedContactMatrix τ c) :=
    hasSymmetricGroupPolarCertificate_permuted τ hCert
  let cP : Fin 4 → (Fin 4 → ℝ) := permutedContactMatrix τ c
  have hcPTop : ∀ k : Fin 4, cP k k = 1 := fun k => by
    dsimp [cP, permutedContactMatrix]; exact hcTop (τ k)
  have hTauThree : τ 3 = h := Equiv.swap_apply_right h 3
  have hcPInner : ∀ i j : Fin 4, i ≠ j → i ≠ 3 → |cP i j - 1 / 4| < (1 / 20 : ℝ) := by
    intro i j hij hiThree
    dsimp [cP, permutedContactMatrix]
    refine hcInner (τ i) (τ j) (fun hEq => hij (τ.injective hEq)) ?_
    intro hEqH
    apply hiThree
    apply τ.injective
    rw [hEqH, hTauThree]
  have hcPHub : ∀ j : Fin 4, j ≠ 3 → |cP 3 j - 3 / 4| < (1 / 20 : ℝ) := by
    intro j hjThree
    dsimp [cP, permutedContactMatrix]
    rw [hTauThree]
    refine hcHub (τ j) fun hEqH => hjThree ?_
    apply τ.injective
    rw [hEqH, hTauThree]
  let γ : Fin 4 → ℝ := ![(3 / 20 : ℝ), 3 / 20, 3 / 20, 11 / 20]
  refine not_hasSymmetricGroupPolarCertificate_of_orthotope_entry (c := cP)
    (σ := Equiv.refl (Fin 4)) (i := 0) (m := cornerSourceZeroBoxIndex) (γ := γ) (η := 1)
    (fun k => by fin_cases k <;> norm_num [γ])
    (by simp [Fin.sum_univ_four, γ]; norm_num)
    zero_lt_one ?_ hCertPerm
  intro r
  simp only [Equiv.refl_apply, permutedQuarterDir_refl]
  dsimp [weightedContactSum, contactQuarterDir, cornerSourceZeroBoxIndex, symmetricQuarterBox, γ]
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
      cornerSeg, stdBasis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hZZ]; norm_num; constructor <;> linarith
  · simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
      cornerSeg, stdBasis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hOO]; norm_num; constructor <;> linarith
  · simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
      cornerSeg, stdBasis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hTwTw]; norm_num; constructor <;> linarith
  · simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
      cornerSeg, stdBasis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hThTh]; norm_num; constructor <;> linarith

/-- **Unconditional `H_4 ≤ 91` on Four `12`-Dimensional Asymmetric Open Corner Hypercubes**:
Every Case-2 normalized maximum-determinant body `K ⊆ [0, 1]^4` whose `12` off-diagonal contacts
lie in `|c i j - 1 / 4| < 1 / 20` (`i ≠ h`) and `|c h j - 3 / 4| < 1 / 20` for some hub facet
`h : Fin 4` is covered by `91` smaller positive homothets. -/
theorem coveredBySmallerHomothets_ninety_one_of_general_corner_cone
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
    (hcInner : ∀ i j : Fin 4, i ≠ j → i ≠ h → |c i j - 1 / 4| < (1 / 20 : ℝ))
    (hcHub : ∀ j : Fin 4, j ≠ h → |c h j - 3 / 4| < (1 / 20 : ℝ)) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    (not_hasSymmetricGroupPolarCertificate_of_general_corner_cone h hcTop hcInner hcHub)

end TruthMines.HadwigerCoveringFourDim
