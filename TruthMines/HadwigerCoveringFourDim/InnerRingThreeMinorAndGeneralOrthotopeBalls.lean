import TruthMines.HadwigerCoveringFourDim.CriticalDiagFaceArcAndCoupledStaircase

/-!
# Inner-Ring `3 × 3` Determinant Elimination, Interior `diagFace` Strip, and Universal `12`D Open Balls

This module establishes three general structural and analytic tools advancing both the `3`-vs-`1`
cone closure and the general `12`-dimensional unconditional `H_4 ≤ 91` program:

1. **Inner-Ring Third-Coordinate `2 × 2`-Minor Pinch & `u_3`-Eliminating `3 × 3` Determinants**:
   For every inner-ring witness `wIn ∈ PolarPool` achieving `wIn · (c_i - c_j) = 1`
   (`i ≠ j ∈ {0, 1, 2}`) on the `3`-vs-`1` cone (`0 < eps < 1 / 2`,
   `r = (1 - 2 * eps) / (1 + 2 * eps)`), pairing `wIn` against the companion inner-ring witnesses on
   `(c_m, c_i)` and `(c_j, c_m)` (`m ∈ {0, 1, 2} \ {i, j}`) proves
   `|wIn m| ≤ (1 - r ^ 2) / r`. Evaluating `det ![wInA, wInB, stdBasis 3, u]` across all three
   pivots `j ∈ {0, 1, 2}` annihilates `u 3` identically and yields three `u_3`-free linear upper
   bounds on `(u 0, u 1, u 2)` together with their symmetric average.
2. **Two-Dimensional Interior Critical `diagFace` Lower-Boundary Strip Closure**:
   Thickens the `1`-dimensional critical boundary curve `alpha = 1 / (3 - 12 * eps)`
   (`255 / 2048 ≤ eps ≤ 1 / 8`) into the full `2`-dimensional interior strip
   `1 ≤ alpha * (3 - 12 * eps) ≤ 1 + 1 / 1048576` across `255 / 2048 ≤ eps ≤ 1 / 8`.
3. **Universal `12`-Dimensional Open `ℓ_∞`-Ball Perturbation Theorem (`orthotopeEntryBallRadius`)**:
   Proves that `permutedQuarterDir` and `weightedContactSum` are `1`-Lipschitz with respect to the
   `12`-dimensional off-diagonal `ℓ_∞` metric on contact matrices, so every strict open-orthotope
   entry witness `(cRef, σ, i, m, γ, η)` automatically refutes `HasSymmetricGroupPolarCertificate`
   and establishes `CoveredBySmallerHomothets K 91` across all `24` `S_4`-conjugate `12`-dimensional
   open `ℓ_∞`-balls of explicit positive radius
   `orthotopeEntryBallRadius cRef σ i m γ η = orthotopeEntryMinSlack cRef σ i m γ η / (2 + η) > 0`.
-/

set_option autoImplicit false

namespace TruthMines.HadwigerCoveringFourDim

open scoped BigOperators Matrix

noncomputable section

/-! ## Section 1: Inner-Ring Third-Coordinate Pinch and `u_3`-Eliminating `3 × 3` Determinants -/

private lemma inner_ring_twoByTwo_minor_abs_le_one
    {PolarPool : Set (Fin 4 → ℝ)}
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    {u v : Fin 4 → ℝ} (hu : u ∈ PolarPool) (hv : v ∈ PolarPool)
    {p q : Fin 4} (hpq : p ≠ q) :
    |u p * v q - u q * v p| ≤ 1 := by
  have hDet : ∀ (kA kB : Fin 4),
      |(Matrix.of ![u, v, stdBasis kA, stdBasis kB]).det| ≤ 1 := fun kA kB =>
    hMaxDet ![u, v, stdBasis kA, stdBasis kB] fun idx =>
      match idx with
      | ⟨0, _⟩ => hu
      | ⟨1, _⟩ => hv
      | ⟨2, _⟩ => hBasis kA
      | ⟨3, _⟩ => hBasis kB
  fin_cases p <;> fin_cases q <;> dsimp
  · exact False.elim (hpq rfl)
  · have h := hDet 2 3; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h; exact h
  · have h := hDet 1 3; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h
    rw [show u 0 * v 2 - u 2 * v 0 = -(u 2 * v 0 - u 0 * v 2) by ring, abs_neg]; exact h
  · have h := hDet 1 2; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h; exact h
  · have h := hDet 2 3; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h
    rw [show u 1 * v 0 - u 0 * v 1 = -(u 0 * v 1 - u 1 * v 0) by ring, abs_neg]; exact h
  · exact False.elim (hpq rfl)
  · have h := hDet 0 3; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h; exact h
  · have h := hDet 0 2; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h
    rw [show u 1 * v 3 - u 3 * v 1 = -(u 3 * v 1 - u 1 * v 3) by ring, abs_neg]; exact h
  · have h := hDet 1 3; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h; exact h
  · have h := hDet 0 3; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h
    rw [show u 2 * v 1 - u 1 * v 2 = -(u 1 * v 2 - u 2 * v 1) by ring, abs_neg]; exact h
  · exact False.elim (hpq rfl)
  · have h := hDet 0 1; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h; exact h
  · have h := hDet 1 2; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h
    rw [show u 3 * v 0 - u 0 * v 3 = -(u 0 * v 3 - u 3 * v 0) by ring, abs_neg]; exact h
  · have h := hDet 0 2; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h; exact h
  · have h := hDet 0 1; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h
    rw [show u 3 * v 2 - u 2 * v 3 = -(u 2 * v 3 - u 3 * v 2) by ring, abs_neg]; exact h
  · exact False.elim (hpq rfl)

/-- Self-coordinate pinching for any inner-ring polar witness `wIn · (c_i - c_j) = 1`
(`i ≠ j ∈ {0, 1, 2}`): `(1 - 2 * eps) / (1 + 2 * eps) ≤ wIn i ≤ 1` and
`-1 ≤ wIn j ≤ -((1 - 2 * eps) / (1 + 2 * eps))`. -/
theorem threeVsOne_inner_ring_self_pinch
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    {i j : Fin 4} (hi : i ≠ 3) (hj : j ≠ 3) (hij : i ≠ j)
    {wIn : Fin 4 → ℝ} (hwInMem : wIn ∈ PolarPool)
    (hwInEq : (∑ r : Fin 4, wIn r * (c i r - c j r)) = 1) :
    (1 - 2 * eps) / (1 + 2 * eps) ≤ wIn i ∧ wIn i ≤ 1 ∧
    -1 ≤ wIn j ∧ wIn j ≤ -((1 - 2 * eps) / (1 + 2 * eps)) := by
  have hwAbs : ∀ r : Fin 4, |wIn r| ≤ 1 := polar_coord_abs_le_one hChords hPolar hwInMem
  have hWiHi : wIn i ≤ 1 := (abs_le.mp (hwAbs i)).2
  have hWjLo : -1 ≤ wIn j := (abs_le.mp (hwAbs j)).1
  have hDiffId : (∑ r : Fin 4, wIn r * (c i r - c j r)) = (1 / 2 + eps) * (wIn i - wIn j) := by
    fin_cases i <;> fin_cases j <;> dsimp at hi hj hij ⊢
    all_goals try exact False.elim (hi rfl)
    all_goals try exact False.elim (hj rfl)
    all_goals try exact False.elim (hij rfl)
    all_goals
      simp only [Fin.sum_univ_four, Fin.isValue,
        hc.1 0, hc.1 1, hc.1 2,
        hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
        hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
        hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
        hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
        hc.2.1 2 3 (by decide) (by decide)]
      ring
  rw [hDiffId] at hwInEq
  have hDenPos : 0 < 1 + 2 * eps := by linarith only [hepsPos]
  have hScaled : (1 + 2 * eps) * (wIn i - wIn j) = 2 := by linarith only [hwInEq]
  have hWiLo : (1 - 2 * eps) / (1 + 2 * eps) ≤ wIn i := by
    rw [div_le_iff₀ hDenPos]
    nlinarith only [hScaled, hWjLo, hDenPos]
  have hWjHi : wIn j ≤ -((1 - 2 * eps) / (1 + 2 * eps)) := by
    have hNeg : (1 - 2 * eps) / (1 + 2 * eps) ≤ -wIn j := by
      rw [div_le_iff₀ hDenPos]
      nlinarith only [hScaled, hWiHi, hDenPos]
    linarith only [hNeg]
  exact ⟨hWiLo, hWiHi, hWjLo, hWjHi⟩

/-- **Inner-Ring Third-Coordinate `2 × 2`-Minor Pinch**:
For pairwise distinct `i, j, m ∈ {0, 1, 2}` on the `3`-vs-`1` cone (`0 < eps < 1 / 2`) with
`r = (1 - 2 * eps) / (1 + 2 * eps)`, every inner-ring witness `wIn ∈ PolarPool` achieving
`wIn · (c_i - c_j) = 1` satisfies `|wIn m| ≤ (1 - r ^ 2) / r`. -/
theorem threeVsOne_inner_ring_third_coord_abs_le
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHalf : eps < (1 / 2 : ℝ))
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    (hPairs : ∀ p q : Fin 4, p ≠ q →
      ∃ w ∈ PolarPool, (∑ k : Fin 4, w k * (c p k - c q k)) = 1)
    {i j m : Fin 4} (hi : i ≠ 3) (hj : j ≠ 3) (hm : m ≠ 3)
    (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m)
    {wIn : Fin 4 → ℝ} (hwInMem : wIn ∈ PolarPool)
    (hwInEq : (∑ r : Fin 4, wIn r * (c i r - c j r)) = 1) :
    let rVal : ℝ := (1 - 2 * eps) / (1 + 2 * eps)
    |wIn m| ≤ (1 - rVal ^ 2) / rVal := by
  intro rVal
  have hrPos : 0 < rVal :=
    div_pos (by linarith only [hepsHalf]) (by linarith only [hepsPos])
  obtain ⟨hWiLo, _, _, hWjHi⟩ := threeVsOne_inner_ring_self_pinch hc hepsPos hChords hPolar
    hi hj hij hwInMem hwInEq
  change rVal ≤ wIn i at hWiLo
  change wIn j ≤ -rVal at hWjHi
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · by_cases hNeg : wIn m ≤ 0
    · obtain ⟨wOut, hwOutMem, hwOutEq⟩ := hPairs j m hjm
      obtain ⟨hOutJLo, _, _, hOutMHi⟩ := threeVsOne_inner_ring_self_pinch hc hepsPos hChords hPolar
        hj hm hjm hwOutMem hwOutEq
      change rVal ≤ wOut j at hOutJLo
      change wOut m ≤ -rVal at hOutMHi
      have hMinor := (abs_le.mp (inner_ring_twoByTwo_minor_abs_le_one hMaxDet hBasis
        hwInMem hwOutMem hjm)).2
      have hMain : rVal ^ 2 ≤ (-wIn j) * (-wOut m) := by
        rw [sq]
        exact mul_le_mul (by linarith only [hWjHi]) (by linarith only [hOutMHi])
          (le_of_lt hrPos) (by linarith only [hWjHi, hrPos])
      have hCross : rVal * (-wIn m) ≤ (-wIn m) * wOut j := by
        rw [mul_comm rVal (-wIn m)]
        exact mul_le_mul_of_nonneg_left hOutJLo (by linarith only [hNeg])
      have hUpper : (-wIn m) ≤ (1 - rVal ^ 2) / rVal := by
        rw [le_div_iff₀ hrPos]
        have hId : wIn j * wOut m - wIn m * wOut j =
            (-wIn j) * (-wOut m) + (-wIn m) * wOut j := by ring
        linarith [mul_comm ((-wIn m)) rVal, hMinor, hMain, hCross, hId]
      linarith only [hUpper]
    · have hrLeOne : rVal ≤ 1 := by
        dsimp [rVal]; rw [div_le_one (by linarith only [hepsPos])]; linarith only [hepsPos]
      have hBoundNonneg : 0 ≤ (1 - rVal ^ 2) / rVal :=
        div_nonneg (by nlinarith only [hrPos, hrLeOne]) (le_of_lt hrPos)
      linarith only [not_le.mp hNeg, hBoundNonneg]
  · by_cases hPos : 0 ≤ wIn m
    · obtain ⟨wFlip, hwFlipMem, hwFlipEq⟩ := hPairs m i him.symm
      obtain ⟨hFlipMLo, _, _, hFlipIHi⟩ := threeVsOne_inner_ring_self_pinch hc hepsPos hChords hPolar
        hm hi him.symm hwFlipMem hwFlipEq
      change rVal ≤ wFlip m at hFlipMLo
      change wFlip i ≤ -rVal at hFlipIHi
      have hMinor := (abs_le.mp (inner_ring_twoByTwo_minor_abs_le_one hMaxDet hBasis
        hwInMem hwFlipMem him)).2
      have hMain : rVal ^ 2 ≤ wIn i * wFlip m := by
        rw [sq]
        exact mul_le_mul hWiLo hFlipMLo (le_of_lt hrPos) (le_trans (le_of_lt hrPos) hWiLo)
      have hCross : rVal * wIn m ≤ wIn m * (-wFlip i) := by
        rw [mul_comm rVal (wIn m)]
        exact mul_le_mul_of_nonneg_left (by linarith only [hFlipIHi]) hPos
      rw [le_div_iff₀ hrPos]
      have hId : wIn i * wFlip m - wIn m * wFlip i =
          wIn i * wFlip m + wIn m * (-wFlip i) := by ring
      linarith [mul_comm (wIn m) rVal, hMinor, hMain, hCross, hId]
    · have hrLeOne : rVal ≤ 1 := by
        dsimp [rVal]; rw [div_le_one (by linarith only [hepsPos])]; linarith only [hepsPos]
      have hBoundNonneg : 0 ≤ (1 - rVal ^ 2) / rVal :=
        div_nonneg (by nlinarith only [hrPos, hrLeOne]) (le_of_lt hrPos)
      linarith only [not_le.mp hPos, hBoundNonneg]

/-- **`u_3`-Eliminating Inner-Ring `3 × 3` Determinant Pivot Bounds**:
For any `u ∈ PolarPool` with `0 ≤ u 0, u 1, u 2` on the `3`-vs-`1` cone (`0 < eps < 1 / 2`),
evaluating `det ![wInA, wInB, stdBasis 3, u]` across the three inner-ring pivots `{0, 1, 2}`
eliminates `u 3` identically and proves all three cyclic inequalities together with their symmetric
average. -/
theorem threeVsOne_inner_ring_three_minor_pivot_bounds
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHalf : eps < (1 / 2 : ℝ))
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    (hPairs : ∀ p q : Fin 4, p ≠ q →
      ∃ w ∈ PolarPool, (∑ k : Fin 4, w k * (c p k - c q k)) = 1)
    {u : Fin 4 → ℝ} (huMem : u ∈ PolarPool)
    (huZero : 0 ≤ u 0) (huOne : 0 ≤ u 1) (huTwo : 0 ≤ u 2) :
    let rVal : ℝ := (1 - 2 * eps) / (1 + 2 * eps)
    let dVal : ℝ := (1 - rVal ^ 2) / rVal
    (rVal ^ 2 - dVal) * (u 0 + u 2) + (rVal ^ 2 - dVal ^ 2) * u 1 ≤ 1 ∧
    (rVal ^ 2 - dVal ^ 2) * u 0 + (rVal ^ 2 - dVal) * (u 1 + u 2) ≤ 1 ∧
    (rVal ^ 2 - dVal) * (u 0 + u 1) + (rVal ^ 2 - dVal ^ 2) * u 2 ≤ 1 ∧
    ((3 * rVal ^ 2 - 2 * dVal - dVal ^ 2) / 3) * (u 0 + u 1 + u 2) ≤ 1 := by
  intro rVal dVal
  have hrPos : 0 < rVal :=
    div_pos (by linarith only [hepsHalf]) (by linarith only [hepsPos])
  have hrLeOne : rVal ≤ 1 := by
    dsimp [rVal]; rw [div_le_one (by linarith only [hepsPos])]; linarith only [hepsPos]
  have hdNonneg : 0 ≤ dVal :=
    div_nonneg (by nlinarith only [hrPos, hrLeOne]) (le_of_lt hrPos)
  have hPairHelper : ∀ {a b : Fin 4 → ℝ} {pIdx mIdx qIdx : Fin 4},
      a ∈ PolarPool → b ∈ PolarPool →
      rVal ≤ a pIdx → a pIdx ≤ 1 → -1 ≤ a mIdx → a mIdx ≤ -rVal → |a qIdx| ≤ dVal →
      |b pIdx| ≤ dVal → -1 ≤ b mIdx → b mIdx ≤ -rVal → rVal ≤ b qIdx → b qIdx ≤ 1 →
      (rVal ^ 2 - dVal) ≤ (-a mIdx) * b qIdx - a qIdx * (-b mIdx) ∧
      (rVal ^ 2 - dVal ^ 2) ≤ a pIdx * b qIdx - a qIdx * b pIdx ∧
      (rVal ^ 2 - dVal) ≤ a pIdx * (-b mIdx) - (-a mIdx) * b pIdx := by
    intro a b pIdx mIdx qIdx _ _ haPLo _ haMLo haMHi haQ hbP hbMLo hbMHi hbQLo _
    have hMainFirst : rVal ^ 2 ≤ (-a mIdx) * b qIdx := by
      rw [sq]; exact mul_le_mul (by linarith only [haMHi]) hbQLo (le_of_lt hrPos)
        (by linarith only [haMHi, hrPos])
    have hErrFirst : |a qIdx * (-b mIdx)| ≤ dVal := by
      rw [abs_mul]
      have hbMAbs : |-b mIdx| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [hbMHi, hrPos], by linarith only [hbMLo]⟩
      calc |a qIdx| * |-b mIdx| ≤ dVal * 1 :=
            mul_le_mul haQ hbMAbs (abs_nonneg _) hdNonneg
        _ = dVal := mul_one _
    have hMainSecond : rVal ^ 2 ≤ a pIdx * b qIdx := by
      rw [sq]; exact mul_le_mul haPLo hbQLo (le_of_lt hrPos) (le_trans (le_of_lt hrPos) haPLo)
    have hErrSecond : |a qIdx * b pIdx| ≤ dVal ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul haQ hbP (abs_nonneg _) hdNonneg
    have hMainThird : rVal ^ 2 ≤ a pIdx * (-b mIdx) := by
      rw [sq]; exact mul_le_mul haPLo (by linarith only [hbMHi]) (le_of_lt hrPos)
        (le_trans (le_of_lt hrPos) haPLo)
    have hErrThird : |(-a mIdx) * b pIdx| ≤ dVal := by
      rw [abs_mul]
      have haMAbs : |-a mIdx| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [haMHi, hrPos], by linarith only [haMLo]⟩
      calc |-a mIdx| * |b pIdx| ≤ 1 * dVal :=
            mul_le_mul haMAbs hbP (abs_nonneg _) zero_le_one
        _ = dVal := one_mul _
    exact ⟨by linarith only [hMainFirst, (abs_le.mp hErrFirst).2],
           by linarith only [hMainSecond, (abs_le.mp hErrSecond).2],
           by linarith only [hMainThird, (abs_le.mp hErrThird).2]⟩
  obtain ⟨wZO, hwZOMem, hwZOEq⟩ := hPairs 0 1 (by decide)
  obtain ⟨wTwO, hwTwOMem, hwTwOEq⟩ := hPairs 2 1 (by decide)
  obtain ⟨wOZ, hwOZMem, hwOZEq⟩ := hPairs 1 0 (by decide)
  obtain ⟨wTwZ, hwTwZMem, hwTwZEq⟩ := hPairs 2 0 (by decide)
  obtain ⟨wZTw, hwZTwMem, hwZTwEq⟩ := hPairs 0 2 (by decide)
  obtain ⟨wOTw, hwOTwMem, hwOTwEq⟩ := hPairs 1 2 (by decide)
  have hSZO := threeVsOne_inner_ring_self_pinch hc hepsPos hChords hPolar
    (by decide) (by decide) (by decide) hwZOMem hwZOEq
  have hTZO := threeVsOne_inner_ring_third_coord_abs_le hc hepsPos hepsHalf hChords hPolar
    hMaxDet hBasis hPairs (m := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hwZOMem hwZOEq
  have hSTwO := threeVsOne_inner_ring_self_pinch hc hepsPos hChords hPolar
    (by decide) (by decide) (by decide) hwTwOMem hwTwOEq
  have hTTwO := threeVsOne_inner_ring_third_coord_abs_le hc hepsPos hepsHalf hChords hPolar
    hMaxDet hBasis hPairs (m := 0) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hwTwOMem hwTwOEq
  have hSOZ := threeVsOne_inner_ring_self_pinch hc hepsPos hChords hPolar
    (by decide) (by decide) (by decide) hwOZMem hwOZEq
  have hTOZ := threeVsOne_inner_ring_third_coord_abs_le hc hepsPos hepsHalf hChords hPolar
    hMaxDet hBasis hPairs (m := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hwOZMem hwOZEq
  have hSTwZ := threeVsOne_inner_ring_self_pinch hc hepsPos hChords hPolar
    (by decide) (by decide) (by decide) hwTwZMem hwTwZEq
  have hTTwZ := threeVsOne_inner_ring_third_coord_abs_le hc hepsPos hepsHalf hChords hPolar
    hMaxDet hBasis hPairs (m := 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hwTwZMem hwTwZEq
  have hSZTw := threeVsOne_inner_ring_self_pinch hc hepsPos hChords hPolar
    (by decide) (by decide) (by decide) hwZTwMem hwZTwEq
  have hTZTw := threeVsOne_inner_ring_third_coord_abs_le hc hepsPos hepsHalf hChords hPolar
    hMaxDet hBasis hPairs (m := 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hwZTwMem hwZTwEq
  have hSOTw := threeVsOne_inner_ring_self_pinch hc hepsPos hChords hPolar
    (by decide) (by decide) (by decide) hwOTwMem hwOTwEq
  have hTOTw := threeVsOne_inner_ring_third_coord_abs_le hc hepsPos hepsHalf hChords hPolar
    hMaxDet hBasis hPairs (m := 0) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hwOTwMem hwOTwEq
  have hBasisThree := hBasis 3
  have hSB : stdBasis 3 0 = 0 ∧ stdBasis 3 1 = 0 ∧ stdBasis 3 2 = 0 ∧ stdBasis 3 3 = 1 := by
    simp [stdBasis]
  have hPivotOne : (rVal ^ 2 - dVal) * (u 0 + u 2) + (rVal ^ 2 - dVal ^ 2) * u 1 ≤ 1 := by
    obtain ⟨hCZero, hCOne, hCTwo⟩ := hPairHelper (pIdx := 0) (mIdx := 1) (qIdx := 2)
      hwZOMem hwTwOMem hSZO.1 hSZO.2.1 hSZO.2.2.1 hSZO.2.2.2 hTZO
      hTTwO hSTwO.2.2.1 hSTwO.2.2.2 hSTwO.1 hSTwO.2.1
    have hDet := (abs_le.mp (hMaxDet ![wZO, wTwO, stdBasis 3, u] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwZOMem | ⟨1, _⟩ => hwTwOMem | ⟨2, _⟩ => hBasisThree | ⟨3, _⟩ => huMem)).2
    rw [apex_det_four_rows_eq] at hDet
    dsimp [apexDetThreeCols] at hDet
    rw [hSB.1, hSB.2.1, hSB.2.2.1, hSB.2.2.2] at hDet
    have hMZ := mul_le_mul_of_nonneg_right hCZero huZero
    have hMO := mul_le_mul_of_nonneg_right hCOne huOne
    have hMTw := mul_le_mul_of_nonneg_right hCTwo huTwo
    linarith only [hDet, hMZ, hMO, hMTw]
  have hPivotZero : (rVal ^ 2 - dVal ^ 2) * u 0 + (rVal ^ 2 - dVal) * (u 1 + u 2) ≤ 1 := by
    obtain ⟨hCOne, hCZero, hCTwo⟩ := hPairHelper (pIdx := 1) (mIdx := 0) (qIdx := 2)
      hwOZMem hwTwZMem hSOZ.1 hSOZ.2.1 hSOZ.2.2.1 hSOZ.2.2.2 hTOZ
      hTTwZ hSTwZ.2.2.1 hSTwZ.2.2.2 hSTwZ.1 hSTwZ.2.1
    have hDet := (abs_le.mp (hMaxDet ![wOZ, wTwZ, stdBasis 3, u] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwOZMem | ⟨1, _⟩ => hwTwZMem | ⟨2, _⟩ => hBasisThree | ⟨3, _⟩ => huMem)).1
    have hNegDet : -(Matrix.of ![wOZ, wTwZ, stdBasis 3, u]).det ≤ 1 := by linarith only [hDet]
    rw [apex_det_four_rows_eq] at hNegDet
    dsimp [apexDetThreeCols] at hNegDet
    rw [hSB.1, hSB.2.1, hSB.2.2.1, hSB.2.2.2] at hNegDet
    have hMZ := mul_le_mul_of_nonneg_right hCZero huZero
    have hMO := mul_le_mul_of_nonneg_right hCOne huOne
    have hMTw := mul_le_mul_of_nonneg_right hCTwo huTwo
    linarith only [hNegDet, hMZ, hMO, hMTw]
  have hPivotTwo : (rVal ^ 2 - dVal) * (u 0 + u 1) + (rVal ^ 2 - dVal ^ 2) * u 2 ≤ 1 := by
    obtain ⟨hCZero, hCTwo, hCOne⟩ := hPairHelper (pIdx := 0) (mIdx := 2) (qIdx := 1)
      hwZTwMem hwOTwMem hSZTw.1 hSZTw.2.1 hSZTw.2.2.1 hSZTw.2.2.2 hTZTw
      hTOTw hSOTw.2.2.1 hSOTw.2.2.2 hSOTw.1 hSOTw.2.1
    have hDet := (abs_le.mp (hMaxDet ![wZTw, wOTw, stdBasis 3, u] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwZTwMem | ⟨1, _⟩ => hwOTwMem | ⟨2, _⟩ => hBasisThree | ⟨3, _⟩ => huMem)).1
    have hNegDet : -(Matrix.of ![wZTw, wOTw, stdBasis 3, u]).det ≤ 1 := by linarith only [hDet]
    rw [apex_det_four_rows_eq] at hNegDet
    dsimp [apexDetThreeCols] at hNegDet
    rw [hSB.1, hSB.2.1, hSB.2.2.1, hSB.2.2.2] at hNegDet
    have hMZ := mul_le_mul_of_nonneg_right hCZero huZero
    have hMO := mul_le_mul_of_nonneg_right hCOne huOne
    have hMTw := mul_le_mul_of_nonneg_right hCTwo huTwo
    linarith only [hNegDet, hMZ, hMO, hMTw]
  exact ⟨hPivotOne, hPivotZero, hPivotTwo, by linarith only [hPivotOne, hPivotZero, hPivotTwo]⟩

/-! ## Section 2: Two-Dimensional Interior Critical `diagFace` Lower-Boundary Strip Closure -/

private lemma critical_diagFace_band_near_rigid_ray
    {PointPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsLo : (255 / 2048 : ℝ) ≤ eps) (hepsHi : eps ≤ (1 / 8 : ℝ))
    (hBandLo : 1 ≤ alpha * (3 - 12 * eps))
    (hBandHi : alpha * (3 - 12 * eps) ≤ 1 + (1 / 1048576 : ℝ))
    (hCube : ∀ x ∈ PointPool, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u yMin : Fin 4 → ℝ} (huAbs : ∀ r : Fin 4, |u r| ≤ 1)
    (hyMinMem : yMin ∈ PointPool)
    (hSup : ∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c 0 k)
    (hDir : 0 ≤ ∑ k : Fin 4, u k * contactQuarterDir c diagFaceSourceZeroBoxIndex k)
    (hWid : (∑ k : Fin 4, u k * (c 0 k - yMin k)) = 1) :
    (568 / 1000 : ℝ) ≤ u 0 ∧
    0 ≤ u 0 - u 1 ∧ u 0 - u 1 ≤ (3 / 262144 : ℝ) ∧
    0 ≤ u 0 - u 2 ∧ u 0 - u 2 ≤ (3 / 262144 : ℝ) ∧
    |u 1 - u 0| + |u 2 - u 0| + |u 3| ≤ (8 / 1000 : ℝ) := by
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
  have huZeroNonneg : 0 ≤ u 0 := by linarith only [hBZero]
  have huZeroHi : u 0 ≤ 1 := (abs_le.mp (huAbs 0)).2
  have hUOneDiffNonneg : 0 ≤ u 0 - u 1 := by nlinarith only [hCOne, hepsLo]
  have hUTwoDiffNonneg : 0 ≤ u 0 - u 2 := by nlinarith only [hCTwo, hepsLo]
  have hAlphaLower : (512 / 771 : ℝ) ≤ alpha := by
    have hUpperDen : 3 - 12 * eps ≤ (771 / 512 : ℝ) := by linarith only [hepsLo]
    have hAlphaNonneg : 0 ≤ alpha := by
      have hPos : 0 < 3 - 12 * eps := by linarith only [hepsHi]
      exact nonneg_of_mul_nonneg_left (by linarith only [hBandLo]) hPos
    nlinarith only [hBandLo, hUpperDen, hAlphaNonneg]
  have hAlphaUpper : alpha ≤ (1048577 / 1572864 : ℝ) := by
    have hLowerDen : (3 / 2 : ℝ) ≤ 3 - 12 * eps := by linarith only [hepsHi]
    have hAlphaNonneg : 0 ≤ alpha := by linarith only [hAlphaLower]
    nlinarith only [hBandHi, hLowerDen, hAlphaNonneg]
  have hSubThree :
      0 ≤ (u 0 * 1 + u 1 * (1 / 2 - eps) + u 2 * (1 / 2 - eps) + u 3 * (1 / 2 - eps)) -
        (u 0 * (1 / 2 + alpha * eps) + u 1 * (1 / 2 + alpha * eps) +
          u 2 * (1 / 2 + alpha * eps) + u 3 * (1 - 1)) := by
    linarith only [hBThree]
  have hComb :
      (alpha * eps * (1 - 4 * eps) - 2 * eps ^ 2) * (u 0 - u 1) +
      (1 - 3 * eps + alpha * eps * (1 - 4 * eps)) * (u 0 - u 2) =
      eps * (alpha * (3 - 12 * eps) - 1) * u 0 -
      2 * eps * ((u 0 * 1 + u 1 * (1 / 2 - eps) + u 2 * (1 / 2 - eps) + u 3 * (1 / 2 - eps)) -
        (u 0 * (1 / 2 + alpha * eps) + u 1 * (1 / 2 + alpha * eps) +
          u 2 * (1 / 2 + alpha * eps) + u 3 * (1 - 1))) -
      4 * (1 / 2 - eps) * (u 0 * (-(1 + (1 - alpha) * eps) / 2) +
        u 1 * (alpha * eps / 2) + u 2 * ((1 - (1 - alpha) * eps) / 2) +
        u 3 * (-eps / 2)) := by ring
  have hPolyLe :
      (alpha * eps * (1 - 4 * eps) - 2 * eps ^ 2) * (u 0 - u 1) +
      (1 - 3 * eps + alpha * eps * (1 - 4 * eps)) * (u 0 - u 2) ≤
      eps * (1 / 1048576 : ℝ) := by
    have hTauLe : (alpha * (3 - 12 * eps) - 1) * u 0 ≤ (1 / 1048576 : ℝ) := by
      have hTauHi : alpha * (3 - 12 * eps) - 1 ≤ (1 / 1048576 : ℝ) := by linarith only [hBandHi]
      calc (alpha * (3 - 12 * eps) - 1) * u 0 ≤ (1 / 1048576 : ℝ) * 1 :=
            mul_le_mul hTauHi huZeroHi huZeroNonneg (by norm_num)
        _ = (1 / 1048576 : ℝ) := mul_one _
    have hScaledTau := mul_le_mul_of_nonneg_left hTauLe (show 0 ≤ eps by linarith only [hepsLo])
    nlinarith only [hComb, hScaledTau, hSubThree, hDir, hepsLo, hepsHi]
  have hCoeffOneGe : (1 / 12 : ℝ) * eps ≤ alpha * eps * (1 - 4 * eps) - 2 * eps ^ 2 := by
    have hThird : (1 / 3 : ℝ) ≤ alpha * (1 - 4 * eps) := by linarith only [hBandLo]
    have hThirdEps := mul_le_mul_of_nonneg_right hThird (show 0 ≤ eps by linarith only [hepsLo])
    nlinarith only [hThirdEps, hepsLo, hepsHi]
  have hCoeffTwoGe : (5 / 8 : ℝ) ≤ 1 - 3 * eps + alpha * eps * (1 - 4 * eps) := by
    nlinarith only [hCoeffOneGe, hepsLo, hepsHi]
  have hDiffOneHi : u 0 - u 1 ≤ (3 / 262144 : ℝ) := by
    have hTermTwoNonneg : 0 ≤ (1 - 3 * eps + alpha * eps * (1 - 4 * eps)) * (u 0 - u 2) :=
      mul_nonneg (by linarith only [hCoeffTwoGe]) hUTwoDiffNonneg
    have hTermOneLe : ((1 / 12 : ℝ) * eps) * (u 0 - u 1) ≤ eps * (1 / 1048576 : ℝ) := by
      have hM := mul_le_mul_of_nonneg_right hCoeffOneGe hUOneDiffNonneg
      linarith only [hPolyLe, hTermTwoNonneg, hM]
    have hEpsPos : 0 < eps := by linarith only [hepsLo]
    have hCanc : eps * ((1 / 12 : ℝ) * (u 0 - u 1)) ≤ eps * (1 / 1048576 : ℝ) := by
      linarith only [hTermOneLe]
    have hDiv := le_of_mul_le_mul_left hCanc hEpsPos
    linarith only [hDiv]
  have hDiffTwoHi : u 0 - u 2 ≤ (3 / 262144 : ℝ) := by
    have hTermOneNonneg : 0 ≤ (alpha * eps * (1 - 4 * eps) - 2 * eps ^ 2) * (u 0 - u 1) :=
      mul_nonneg (by linarith only [hCoeffOneGe, hepsLo]) hUOneDiffNonneg
    have hTermTwoLe : (5 / 8 : ℝ) * (u 0 - u 2) ≤ eps * (1 / 1048576 : ℝ) := by
      have hM := mul_le_mul_of_nonneg_right hCoeffTwoGe hUTwoDiffNonneg
      linarith only [hPolyLe, hTermOneNonneg, hM]
    linarith only [hTermTwoLe, hepsHi]
  have hThreeUpper : u 3 ≤ (1 / 524288 : ℝ) := by
    have hDirId :
        2 * (u 0 * (-(1 + (1 - alpha) * eps) / 2) + u 1 * (alpha * eps / 2) +
          u 2 * ((1 - (1 - alpha) * eps) / 2) + u 3 * (-eps / 2)) =
        eps * ((3 * alpha - 2) * u 0 - u 3) - alpha * eps * (u 0 - u 1) -
        (1 - (1 - alpha) * eps) * (u 0 - u 2) := by ring
    have hSubFirst : 0 ≤ alpha * eps * (u 0 - u 1) :=
      mul_nonneg (mul_nonneg (by linarith only [hAlphaLower]) (by linarith only [hepsLo]))
        hUOneDiffNonneg
    have hSubSecond : 0 ≤ (1 - (1 - alpha) * eps) * (u 0 - u 2) :=
      mul_nonneg (by nlinarith only [hAlphaLower, hAlphaUpper, hepsLo, hepsHi]) hUTwoDiffNonneg
    have hEpsPos : 0 < eps := by linarith only [hepsLo]
    have hRaw : u 3 ≤ (3 * alpha - 2) * u 0 := by
      have hProdNonneg : 0 ≤ eps * ((3 * alpha - 2) * u 0 - u 3) := by
        linarith only [hDir, hDirId, hSubFirst, hSubSecond]
      have hDiffNonneg := nonneg_of_mul_nonneg_right hProdNonneg hEpsPos
      linarith only [hDiffNonneg]
    have hSlopeUpper : 3 * alpha - 2 ≤ (1 / 524288 : ℝ) := by linarith only [hAlphaUpper]
    by_cases hSlopeSign : 0 ≤ 3 * alpha - 2
    · calc u 3 ≤ (3 * alpha - 2) * u 0 := hRaw
        _ ≤ (1 / 524288 : ℝ) * 1 := mul_le_mul hSlopeUpper huZeroHi huZeroNonneg (by norm_num)
        _ = (1 / 524288 : ℝ) := mul_one _
    · have hNonpos : (3 * alpha - 2) * u 0 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hSlopeSign)) huZeroNonneg
      linarith only [hRaw, hNonpos]
  have hThreeLower : -(1576205 / 202113024 : ℝ) ≤ u 3 := by
    have hSubId :
        (u 0 * 1 + u 1 * (1 / 2 - eps) + u 2 * (1 / 2 - eps) + u 3 * (1 / 2 - eps)) -
        (u 0 * (1 / 2 + alpha * eps) + u 1 * (1 / 2 + alpha * eps) +
          u 2 * (1 / 2 + alpha * eps) + u 3 * 0) =
        (1 / 2 - eps) * (u 3 - (3 * alpha - 2) * u 0) +
        (1 / 2 : ℝ) * (alpha * (3 - 12 * eps) - 1) * u 0 +
        (1 + alpha) * eps * ((u 0 - u 1) + (u 0 - u 2)) := by ring
    have hTauHalfLe : (1 / 2 : ℝ) * (alpha * (3 - 12 * eps) - 1) * u 0 ≤ (1 / 2097152 : ℝ) := by
      have hTauHi : alpha * (3 - 12 * eps) - 1 ≤ (1 / 1048576 : ℝ) := by linarith only [hBandHi]
      nlinarith only [hBandLo, hTauHi, huZeroNonneg, huZeroHi]
    have hDiffTermLe : (1 + alpha) * eps * ((u 0 - u 1) + (u 0 - u 2)) ≤ (3 / 524288 : ℝ) := by
      have hFacHi : (1 + alpha) * eps ≤ (1 / 4 : ℝ) := by
        nlinarith only [hAlphaLower, hAlphaUpper, hepsLo, hepsHi]
      have hSumNonneg : 0 ≤ (u 0 - u 1) + (u 0 - u 2) := add_nonneg hUOneDiffNonneg hUTwoDiffNonneg
      have hSumHi : (u 0 - u 1) + (u 0 - u 2) ≤ (3 / 131072 : ℝ) := by
        linarith only [hDiffOneHi, hDiffTwoHi]
      calc (1 + alpha) * eps * ((u 0 - u 1) + (u 0 - u 2))
          ≤ (1 / 4 : ℝ) * (3 / 131072 : ℝ) :=
            mul_le_mul hFacHi hSumHi hSumNonneg (by norm_num)
        _ = (3 / 524288 : ℝ) := by norm_num
    have hGapLe : (3 * alpha - 2) * u 0 - u 3 ≤ (13 / 786432 : ℝ) := by
      have hScaledGap : (1 / 2 - eps) * ((3 * alpha - 2) * u 0 - u 3) ≤ (13 / 2097152 : ℝ) := by
        linarith only [hSubThree, hSubId, hTauHalfLe, hDiffTermLe]
      have hDenGe : (3 / 8 : ℝ) ≤ 1 / 2 - eps := by linarith only [hepsHi]
      by_cases hGapNonneg : 0 ≤ (3 * alpha - 2) * u 0 - u 3
      · have hM := mul_le_mul_of_nonneg_right hDenGe hGapNonneg
        linarith only [hM, hScaledGap]
      · linarith only [not_le.mp hGapNonneg]
    have hSlopeLo : -(2 / 257 : ℝ) ≤ (3 * alpha - 2) * u 0 := by
      have hS : -(2 / 257 : ℝ) ≤ 3 * alpha - 2 := by linarith only [hAlphaLower]
      by_cases hSNeg : 3 * alpha - 2 ≤ 0
      · have hM : -(2 / 257 : ℝ) * 1 ≤ (3 * alpha - 2) * u 0 := by
          nlinarith only [hS, hSNeg, huZeroNonneg, huZeroHi]
        linarith only [hM]
      · have hPos : 0 ≤ (3 * alpha - 2) * u 0 :=
          mul_nonneg (le_of_lt (not_le.mp hSNeg)) huZeroNonneg
        linarith only [hPos]
    linarith only [hGapLe, hSlopeLo]
  have hAbsThree : |u 3| ≤ (1576205 / 202113024 : ℝ) :=
    abs_le.mpr ⟨hThreeLower, by linarith only [hThreeUpper]⟩
  have hTotalErr : |u 1 - u 0| + |u 2 - u 0| + |u 3| ≤ (8 / 1000 : ℝ) := by
    have hAbsOne : |u 1 - u 0| = u 0 - u 1 := by
      rw [abs_sub_comm, abs_of_nonneg hUOneDiffNonneg]
    have hAbsTwo : |u 2 - u 0| = u 0 - u 2 := by
      rw [abs_sub_comm, abs_of_nonneg hUTwoDiffNonneg]
    linarith only [hAbsOne, hAbsTwo, hDiffOneHi, hDiffTwoHi, hAbsThree]
  have hyZ := (hCube yMin hyMinMem 0).1
  have hyO := (hCube yMin hyMinMem 1).1
  have hyOHi := (hCube yMin hyMinMem 1).2
  have hyTw := (hCube yMin hyMinMem 2).1
  have hyTwHi := (hCube yMin hyMinMem 2).2
  have hyTh := (hCube yMin hyMinMem 3).1
  have hyThHi := (hCube yMin hyMinMem 3).2
  simp only [Fin.sum_univ_four, Fin.isValue, hc.1 0,
    hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
    hc.2.1 0 3 (by decide) (by decide)] at hWid
  have hWidDecomp :
      u 0 * (1 - yMin 0) + u 1 * (1 / 2 - eps - yMin 1) +
        u 2 * (1 / 2 - eps - yMin 2) + u 3 * (1 / 2 - eps - yMin 3) =
      u 0 * ((1 - yMin 0) + (1 / 2 - eps - yMin 1) + (1 / 2 - eps - yMin 2)) -
      (u 0 - u 1) * (1 / 2 - eps - yMin 1) -
      (u 0 - u 2) * (1 / 2 - eps - yMin 2) +
      u 3 * (1 / 2 - eps - yMin 3) := by ring
  have hMainCoeffLe :
      u 0 * ((1 - yMin 0) + (1 / 2 - eps - yMin 1) + (1 / 2 - eps - yMin 2)) ≤
      (1793 / 1024 : ℝ) * u 0 := by
    have hCoeff : (1 - yMin 0) + (1 / 2 - eps - yMin 1) + (1 / 2 - eps - yMin 2) ≤
        (1793 / 1024 : ℝ) := by
      linarith only [hyZ, hyO, hyTw, hepsLo]
    have hM := mul_le_mul_of_nonneg_right hCoeff huZeroNonneg
    linarith only [hM]
  have hErrOne : -(u 0 - u 1) * (1 / 2 - eps - yMin 1) ≤ (15 / 2097152 : ℝ) := by
    have hYLo : -(5 / 8 : ℝ) ≤ 1 / 2 - eps - yMin 1 := by linarith only [hepsHi, hyOHi]
    nlinarith only [hUOneDiffNonneg, hDiffOneHi, hYLo]
  have hErrTwo : -(u 0 - u 2) * (1 / 2 - eps - yMin 2) ≤ (15 / 2097152 : ℝ) := by
    have hYLo : -(5 / 8 : ℝ) ≤ 1 / 2 - eps - yMin 2 := by linarith only [hepsHi, hyTwHi]
    nlinarith only [hUTwoDiffNonneg, hDiffTwoHi, hYLo]
  have hErrThree : u 3 * (1 / 2 - eps - yMin 3) ≤ (5 / 1000 : ℝ) := by
    have hAbsY : |1 / 2 - eps - yMin 3| ≤ (5 / 8 : ℝ) :=
      abs_le.mpr ⟨by linarith only [hepsHi, hyThHi], by linarith only [hepsLo, hyTh]⟩
    have hAbsThreeWeak : |u 3| ≤ (8 / 1000 : ℝ) := by linarith only [hAbsThree]
    calc u 3 * (1 / 2 - eps - yMin 3)
        ≤ |u 3 * (1 / 2 - eps - yMin 3)| := le_abs_self _
      _ = |u 3| * |1 / 2 - eps - yMin 3| := abs_mul _ _
      _ ≤ (8 / 1000 : ℝ) * (5 / 8 : ℝ) :=
          mul_le_mul hAbsThreeWeak hAbsY (abs_nonneg _) (by norm_num)
      _ = (5 / 1000 : ℝ) := by norm_num
  have huZeroGe : (568 / 1000 : ℝ) ≤ u 0 := by
    linarith only [hWid, hWidDecomp, hMainCoeffLe, hErrOne, hErrTwo, hErrThree]
  exact ⟨huZeroGe, hUOneDiffNonneg, hDiffOneHi, hUTwoDiffNonneg, hDiffTwoHi, hTotalErr⟩

private lemma critical_diagFace_band_hub_bounds
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsLo : (255 / 2048 : ℝ) ≤ eps) (hepsHi : eps ≤ (1 / 8 : ℝ))
    (hBandLo : 1 ≤ alpha * (3 - 12 * eps))
    (hBandHi : alpha * (3 - 12 * eps) ≤ 1 + (1 / 1048576 : ℝ))
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    {i pIdx qIdx : Fin 4}
    (hTriple : (i = 0 ∧ pIdx = 1 ∧ qIdx = 2) ∨
      (i = 1 ∧ pIdx = 2 ∧ qIdx = 0) ∨
      (i = 2 ∧ pIdx = 0 ∧ qIdx = 1))
    {w : Fin 4 → ℝ} (hwMem : w ∈ PolarPool)
    (hwEq : (∑ k : Fin 4, w k * (c 3 k - c i k)) = 1) :
    (533 / 1000 : ℝ) ≤ w 3 ∧ w 3 ≤ 1 ∧
    (1 / 10 : ℝ) ≤ w pIdx - w i ∧ w pIdx - w i ≤ (2048 / 1279 : ℝ) ∧
    (1 / 10 : ℝ) ≤ w qIdx - w i ∧ w qIdx - w i ≤ (2048 / 1279 : ℝ) ∧
    (24 / 5 : ℝ) - (1502 / 500 : ℝ) * w 3 ≤ (w pIdx - w i) + (w qIdx - w i) := by
  have hwAbs : ∀ r : Fin 4, |w r| ≤ 1 := polar_coord_abs_le_one hChords hPolar hwMem
  have hP := (abs_le.mp (hwAbs 3)).2
  have hQLo := (abs_le.mp (hwAbs i)).1
  have hQHi := (abs_le.mp (hwAbs i)).2
  let tauVal : ℝ := alpha * (3 - 12 * eps) - 1
  have hTauNonneg : 0 ≤ tauVal := by dsimp [tauVal]; linarith only [hBandLo]
  have hTauHi : tauVal ≤ (1 / 1048576 : ℝ) := by dsimp [tauVal]; linarith only [hBandHi]
  have hXBound := (abs_le.mp (hPolar w hwMem (c pIdx) (hChords pIdx).1 (c i) (hChords i).1)).2
  have hYBound := (abs_le.mp (hPolar w hwMem (c qIdx) (hChords qIdx).1 (c i) (hChords i).1)).2
  have hXId : (∑ k : Fin 4, w k * (c pIdx k - c i k)) = (1 / 2 + eps) * (w pIdx - w i) := by
    rcases hTriple with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      { simp only [Fin.sum_univ_four, Fin.isValue,
          hc.1 0, hc.1 1, hc.1 2,
          hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
          hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
          hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
          hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
          hc.2.1 2 3 (by decide) (by decide)]
        ring }
  have hYId : (∑ k : Fin 4, w k * (c qIdx k - c i k)) = (1 / 2 + eps) * (w qIdx - w i) := by
    rcases hTriple with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      { simp only [Fin.sum_univ_four, Fin.isValue,
          hc.1 0, hc.1 1, hc.1 2,
          hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
          hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
          hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
          hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
          hc.2.1 2 3 (by decide) (by decide)]
        ring }
  rw [hXId] at hXBound
  rw [hYId] at hYBound
  have hXLe : w pIdx - w i ≤ 1 / (1 / 2 + eps) :=
    (le_div_iff₀ (by linarith only [hepsLo])).mpr (by linarith only [hXBound])
  have hYLe : w qIdx - w i ≤ 1 / (1 / 2 + eps) :=
    (le_div_iff₀ (by linarith only [hepsLo])).mpr (by linarith only [hYBound])
  have hXNumLe : w pIdx - w i ≤ (2048 / 1279 : ℝ) := by
    refine le_trans hXLe ?_
    rw [div_le_iff₀ (by linarith only [hepsLo])]; linarith only [hepsLo]
  have hYNumLe : w qIdx - w i ≤ (2048 / 1279 : ℝ) := by
    refine le_trans hYLe ?_
    rw [div_le_iff₀ (by linarith only [hepsLo])]; linarith only [hepsLo]
  have hPairId :
      (1 + alpha) * eps * ((w pIdx - w i) + (w qIdx - w i)) +
      (1 / 2 + eps) * w 3 - w i * (1 / 2 - (2 + 3 * alpha) * eps) = 1 := by
    have hLhsEq :
        (1 + alpha) * eps * ((w pIdx - w i) + (w qIdx - w i)) +
        (1 / 2 + eps) * w 3 - w i * (1 / 2 - (2 + 3 * alpha) * eps) =
        ∑ k : Fin 4, w k * (c 3 k - c i k) := by
      rcases hTriple with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        { simp only [Fin.sum_univ_four, Fin.isValue,
            hc.1 0, hc.1 1, hc.1 2, hc.1 3,
            hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
            hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
            hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
            hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
            hc.2.1 2 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
            hc.2.2 2 (by decide)]
          ring }
    rw [hLhsEq, hwEq]
  have hQDropNonneg : 0 ≤ (3 / 2 : ℝ) * (1 - 2 * eps) * (1 - 8 * eps) * (1 + w i) :=
    mul_nonneg (by nlinarith only [hepsLo, hepsHi]) (by linarith only [hQLo])
  have hScaledSum :
      (3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) * (1 - w 3) +
      6 * eps * (1 - 2 * eps) * w 3 -
      (7933 / 1341128704 : ℝ) * eps ≤
      4 * eps * (1 - 3 * eps) * ((w pIdx - w i) + (w qIdx - w i)) := by
    have hExact :
        4 * eps * (1 - 3 * eps) * ((w pIdx - w i) + (w qIdx - w i)) =
        (3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) * (1 - w 3) +
        6 * eps * (1 - 2 * eps) * w 3 +
        (3 / 2 : ℝ) * (1 - 2 * eps) * (1 - 8 * eps) * (1 + w i) -
        3 * eps * tauVal * w i -
        eps * tauVal * ((w pIdx - w i) + (w qIdx - w i)) := by
      have hScaled := congr_arg (fun z => (3 - 12 * eps) * z) hPairId
      dsimp [tauVal]
      linarith [show (3 - 12 * eps) *
          ((1 + alpha) * eps * ((w pIdx - w i) + (w qIdx - w i)) +
            (1 / 2 + eps) * w 3 - w i * (1 / 2 - (2 + 3 * alpha) * eps)) -
          (3 - 12 * eps) * 1 =
          4 * eps * (1 - 3 * eps) * ((w pIdx - w i) + (w qIdx - w i)) -
          ((3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) * (1 - w 3) +
            6 * eps * (1 - 2 * eps) * w 3 +
            (3 / 2 : ℝ) * (1 - 2 * eps) * (1 - 8 * eps) * (1 + w i) -
            3 * eps * (alpha * (3 - 12 * eps) - 1) * w i -
            eps * (alpha * (3 - 12 * eps) - 1) * ((w pIdx - w i) + (w qIdx - w i))) by ring,
        hScaled]
    have hErrFirst : 3 * eps * tauVal * w i ≤ (3 / 1048576 : ℝ) * eps := by
      have hEpsNonneg : 0 ≤ eps := by linarith only [hepsLo]
      have hTauW : tauVal * w i ≤ (1 / 1048576 : ℝ) := by
        nlinarith only [hTauNonneg, hTauHi, hQLo, hQHi]
      nlinarith only [hEpsNonneg, hTauW]
    have hErrSecond : eps * tauVal * ((w pIdx - w i) + (w qIdx - w i)) ≤
        (1 / 327424 : ℝ) * eps := by
      have hEpsNonneg : 0 ≤ eps := by linarith only [hepsLo]
      have hSumHi : (w pIdx - w i) + (w qIdx - w i) ≤ (4096 / 1279 : ℝ) := by
        linarith only [hXNumLe, hYNumLe]
      have hTauS : tauVal * ((w pIdx - w i) + (w qIdx - w i)) ≤ (1 / 327424 : ℝ) := by
        nlinarith only [hTauNonneg, hTauHi, hSumHi]
      nlinarith only [hEpsNonneg, hTauS]
    linarith only [hExact, hQDropNonneg, hErrFirst, hErrSecond]
  have hPGe : (533 / 1000 : ℝ) ≤ w 3 := by
    have hSumUpper : (w pIdx - w i) + (w qIdx - w i) ≤ 2 / (1 / 2 + eps) := by
      have hTwoDiv : 1 / (1 / 2 + eps) + 1 / (1 / 2 + eps) = 2 / (1 / 2 + eps) := by ring
      linarith only [hXLe, hYLe, hTwoDiv]
    have hCombUpper :
        4 * eps * (1 - 3 * eps) * ((w pIdx - w i) + (w qIdx - w i)) * (1 / 2 + eps) ≤
        8 * eps * (1 - 3 * eps) := by
      have hFacPos : 0 ≤ 4 * eps * (1 - 3 * eps) := by nlinarith only [hepsLo, hepsHi]
      have hStep := mul_le_mul_of_nonneg_left hSumUpper hFacPos
      have hStepTwo := mul_le_mul_of_nonneg_right hStep (show 0 ≤ 1 / 2 + eps by linarith only [hepsLo])
      have hSimp : 4 * eps * (1 - 3 * eps) * (2 / (1 / 2 + eps)) * (1 / 2 + eps) =
          8 * eps * (1 - 3 * eps) := by
        have hNe : (1 / 2 + eps : ℝ) ≠ 0 := by linarith only [hepsLo]
        field_simp [hNe]; ring
      linarith only [hStepTwo, hSimp]
    have hCombLower := mul_le_mul_of_nonneg_right hScaledSum
      (show 0 ≤ 1 / 2 + eps by linarith only [hepsLo])
    have hLeadPos : 0 < (3 / 4 : ℝ) * (1 + 2 * eps) ^ 2 * (1 - 4 * eps) := by
      have hSqPos : 0 < (1 + 2 * eps) ^ 2 := sq_pos_of_pos (by linarith only [hepsLo])
      nlinarith only [hSqPos, hepsHi]
    have hDiffP :
        0 ≤ ((3 / 4 : ℝ) * (1 + 2 * eps) ^ 2 * (1 - 4 * eps)) * (w 3 - (533 / 1000 : ℝ)) := by
      have hPoly :
          8 * eps * (1 - 3 * eps) -
          (((3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) * (1 - w 3) +
            6 * eps * (1 - 2 * eps) * w 3 -
            (7933 / 1341128704 : ℝ) * eps) * (1 / 2 + eps)) =
          ((3 / 4 : ℝ) * (1 + 2 * eps) ^ 2 * (1 - 4 * eps)) * (w 3 - (533 / 1000 : ℝ)) -
          ((1 / 20 : ℝ) * (1 - 8 * eps) * (7 - 44 * eps + 44 * eps ^ 2) +
            (1 / 4000 : ℝ) * (1 + 2 * eps) ^ 2 * (1 - 4 * eps) -
            (7933 / 1341128704 : ℝ) * eps * (1 / 2 + eps)) := by ring
      have hRemNonneg :
          0 ≤ (1 / 20 : ℝ) * (1 - 8 * eps) * (7 - 44 * eps + 44 * eps ^ 2) +
            (1 / 4000 : ℝ) * (1 + 2 * eps) ^ 2 * (1 - 4 * eps) -
            (7933 / 1341128704 : ℝ) * eps * (1 / 2 + eps) := by
        have hFirst : 0 ≤ (1 / 20 : ℝ) * (1 - 8 * eps) * (7 - 44 * eps + 44 * eps ^ 2) := by
          nlinarith only [hepsLo, hepsHi]
        have hSecond : (7933 / 1341128704 : ℝ) * eps * (1 / 2 + eps) ≤
            (1 / 4000 : ℝ) * (1 + 2 * eps) ^ 2 * (1 - 4 * eps) := by
          have hLo : (1 / 8000 : ℝ) ≤ (1 / 4000 : ℝ) * (1 + 2 * eps) ^ 2 * (1 - 4 * eps) := by
            have hA : (1 : ℝ) ≤ (1 + 2 * eps) ^ 2 := by nlinarith only [hepsLo]
            have hB : (1 / 2 : ℝ) ≤ 1 - 4 * eps := by linarith only [hepsHi]
            nlinarith only [hA, hB]
          have hHi : (7933 / 1341128704 : ℝ) * eps * (1 / 2 + eps) ≤ (1 / 8000 : ℝ) := by
            nlinarith only [hepsLo, hepsHi]
          linarith only [hLo, hHi]
        linarith only [hFirst, hSecond]
      linarith only [hCombLower, hCombUpper, hPoly, hRemNonneg]
    nlinarith only [hDiffP, hLeadPos]
  have hOneMinusTerm :
      4 * eps * (1 - 3 * eps) * ((24 / 5 : ℝ) * (1 - w 3)) ≤
      (3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) * (1 - w 3) := by
    have hFac : 0 ≤ (3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) -
        4 * eps * (1 - 3 * eps) * (24 / 5 : ℝ) := by
      have hFact : (3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) -
          4 * eps * (1 - 3 * eps) * (24 / 5 : ℝ) =
          (3 / 10 : ℝ) * (1 - 8 * eps) * (5 - 14 * eps) := by ring
      nlinarith only [hFact, hepsLo, hepsHi]
    nlinarith only [hFac, hP]
  have hPTerm :
      4 * eps * (1 - 3 * eps) * ((898 / 500 : ℝ) * w 3) ≤
      6 * eps * (1 - 2 * eps) * w 3 - (7933 / 1341128704 : ℝ) * eps := by
    have hMain : (5 / 1000 : ℝ) * eps * w 3 ≤
        (6 * eps * (1 - 2 * eps) - 4 * eps * (1 - 3 * eps) * (898 / 500 : ℝ)) * w 3 := by
      have hC : (5 / 1000 : ℝ) * eps ≤
          6 * eps * (1 - 2 * eps) - 4 * eps * (1 - 3 * eps) * (898 / 500 : ℝ) := by
        have hFact : (6 * eps * (1 - 2 * eps) - 4 * eps * (1 - 3 * eps) * (898 / 500 : ℝ)) -
            (5 / 1000 : ℝ) * eps =
            eps * ((1194 / 125 : ℝ) * eps - (1189 / 1000 : ℝ)) := by ring
        have hProd : 0 ≤ eps * ((1194 / 125 : ℝ) * eps - (1189 / 1000 : ℝ)) :=
          mul_nonneg (by linarith only [hepsLo]) (by linarith only [hepsLo])
        linarith only [hFact, hProd]
      exact mul_le_mul_of_nonneg_right hC (by linarith only [hPGe])
    have hSub : (7933 / 1341128704 : ℝ) * eps ≤ (5 / 1000 : ℝ) * eps * w 3 := by
      have hEpsNonneg : 0 ≤ eps := by linarith only [hepsLo]
      nlinarith only [hEpsNonneg, hPGe]
    linarith [show (6 * eps * (1 - 2 * eps) - 4 * eps * (1 - 3 * eps) * (898 / 500 : ℝ)) * w 3 =
      6 * eps * (1 - 2 * eps) * w 3 - 4 * eps * (1 - 3 * eps) * ((898 / 500 : ℝ) * w 3) by ring,
      hMain, hSub]
  have hSumClean :
      (24 / 5 : ℝ) - (1502 / 500 : ℝ) * w 3 ≤ (w pIdx - w i) + (w qIdx - w i) := by
    have hFacPos : 0 < 4 * eps * (1 - 3 * eps) := by nlinarith only [hepsLo, hepsHi]
    have hCombined :
        4 * eps * (1 - 3 * eps) * ((24 / 5 : ℝ) - (1502 / 500 : ℝ) * w 3) ≤
        4 * eps * (1 - 3 * eps) * ((w pIdx - w i) + (w qIdx - w i)) := by
      have hLin : (24 / 5 : ℝ) * (1 - w 3) + (898 / 500 : ℝ) * w 3 =
          (24 / 5 : ℝ) - (1502 / 500 : ℝ) * w 3 := by ring
      nlinarith only [hScaledSum, hOneMinusTerm, hPTerm, hLin]
    exact le_of_mul_le_mul_left hCombined hFacPos
  exact ⟨hPGe, hP,
    by linarith only [hSumClean, hP, hYNumLe], hXNumLe,
    by linarith only [hSumClean, hP, hXNumLe], hYNumLe,
    hSumClean⟩

private lemma critical_diagFace_band_det_decomp {wZero wOne wTwo uDF : Fin 4 → ℝ} :
    (let idDF : Fin 4 → ℝ := fun k => (![(1 : ℝ), 1, 1, 0] : Fin 4 → ℝ) k * uDF 0;
    (Matrix.of ![wZero, wOne, uDF, stdBasis 2]).det =
      (Matrix.of ![wZero, wOne, idDF, stdBasis 2]).det +
      (uDF 1 - uDF 0) * (Matrix.of ![wZero, wOne, stdBasis 1, stdBasis 2]).det +
      (uDF 2 - uDF 0) * (Matrix.of ![wZero, wOne, stdBasis 2, stdBasis 2]).det +
      uDF 3 * (Matrix.of ![wZero, wOne, stdBasis 3, stdBasis 2]).det ∧
    (Matrix.of ![wOne, wTwo, uDF, stdBasis 0]).det =
      (Matrix.of ![wOne, wTwo, idDF, stdBasis 0]).det +
      (uDF 1 - uDF 0) * (Matrix.of ![wOne, wTwo, stdBasis 1, stdBasis 0]).det +
      (uDF 2 - uDF 0) * (Matrix.of ![wOne, wTwo, stdBasis 2, stdBasis 0]).det +
      uDF 3 * (Matrix.of ![wOne, wTwo, stdBasis 3, stdBasis 0]).det ∧
    (Matrix.of ![wTwo, wZero, uDF, stdBasis 1]).det =
      (Matrix.of ![wTwo, wZero, idDF, stdBasis 1]).det +
      (uDF 1 - uDF 0) * (Matrix.of ![wTwo, wZero, stdBasis 1, stdBasis 1]).det +
      (uDF 2 - uDF 0) * (Matrix.of ![wTwo, wZero, stdBasis 2, stdBasis 1]).det +
      uDF 3 * (Matrix.of ![wTwo, wZero, stdBasis 3, stdBasis 1]).det ∧
    (Matrix.of ![wZero, wOne, wTwo, uDF]).det =
      (Matrix.of ![wZero, wOne, wTwo, idDF]).det +
      (uDF 1 - uDF 0) * (Matrix.of ![wZero, wOne, wTwo, stdBasis 1]).det +
      (uDF 2 - uDF 0) * (Matrix.of ![wZero, wOne, wTwo, stdBasis 2]).det +
      uDF 3 * (Matrix.of ![wZero, wOne, wTwo, stdBasis 3]).det) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    { simp only [apex_det_four_rows_eq, apexDetThreeCols, stdBasis, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
      ring }

private lemma multilinear_critical_band_pos {pA pB pC : ℝ}
    (hALo : (17 / 25 : ℝ) ≤ pA) (hAHi : pA ≤ 1)
    (hBLo : (533 / 1000 : ℝ) ≤ pB) (hBHi : pB ≤ 1)
    (hCLo : (533 / 1000 : ℝ) ≤ pC) (hCHi : pC ≤ 1) :
    (1008 / 1000 : ℝ) * (pA + pB + pC) <
      (568 / 1000 : ℝ) *
        (pB * pC * ((24 / 5 : ℝ) - (1502 / 500 : ℝ) * pA) +
         pC * pA * ((24 / 5 : ℝ) - (1502 / 500 : ℝ) * pB) +
         pA * pB * ((24 / 5 : ℝ) - (1502 / 500 : ℝ) * pC)) := by
  let lA : ℝ := (pA - 17 / 25) / (8 / 25)
  let rA : ℝ := (1 - pA) / (8 / 25)
  let lB : ℝ := (pB - 533 / 1000) / (467 / 1000)
  let rB : ℝ := (1 - pB) / (467 / 1000)
  let lC : ℝ := (pC - 533 / 1000) / (467 / 1000)
  let rC : ℝ := (1 - pC) / (467 / 1000)
  have hId : (568 / 1000 : ℝ) *
        (pB * pC * ((24 / 5 : ℝ) - (1502 / 500 : ℝ) * pA) +
         pC * pA * ((24 / 5 : ℝ) - (1502 / 500 : ℝ) * pB) +
         pA * pB * ((24 / 5 : ℝ) - (1502 / 500 : ℝ) * pC)) -
        (1008 / 1000 : ℝ) * (pA + pB + pC) =
      (1585581981 / 781250000000 : ℝ) * (rA * rB * rC) +
      (163524957 / 781250000 : ℝ) * (rA * rB * lC) +
      (163524957 / 781250000 : ℝ) * (rA * lB * rC) +
      (196929 / 781250 : ℝ) * (rA * lB * lC) +
      (4504854093 / 31250000000 : ℝ) * (lA * rB * rC) +
      (10973421 / 31250000 : ℝ) * (lA * rB * lC) +
      (10973421 / 31250000 : ℝ) * (lA * lB * rC) +
      (1137 / 31250 : ℝ) * (lA * lB * lC) := by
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

/-- **Two-Dimensional Interior Critical `diagFace` Strip Refutation**:
Refutes `HasSubcaseTwoBPolarCertificate c` across the entire `2`-dimensional strip
`255 / 2048 ≤ eps ≤ 1 / 8`, `1 ≤ alpha * (3 - 12 * eps) ≤ 1 + 1 / 1048576`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_critical_diagFace_band
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsLo : (255 / 2048 : ℝ) ≤ eps) (hepsHi : eps ≤ (1 / 8 : ℝ))
    (hBandLo : 1 ≤ alpha * (3 - 12 * eps))
    (hBandHi : alpha * (3 - 12 * eps) ≤ 1 + (1 / 1048576 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  rintro ⟨_, _, _, PointPool, PolarPool, hCube, hChords, hPolar, hMaxDet, hBasis,
    hPairs, hBlocks⟩
  obtain ⟨uDF, huDFMem, yMin, hyMinMem, hSupDF, hDirDF, hWidDF⟩ :=
    hBlocks 0 diagFaceSourceZeroBoxIndex
  have huDFAbs : ∀ r : Fin 4, |uDF r| ≤ 1 := polar_coord_abs_le_one hChords hPolar huDFMem
  obtain ⟨huDFLo, _, _, _, _, hTotalErr⟩ := critical_diagFace_band_near_rigid_ray hc
    hepsLo hepsHi hBandLo hBandHi hCube hChords huDFAbs hyMinMem hSupDF hDirDF hWidDF
  obtain ⟨wZero, hwZeroMem, hwZeroEq⟩ := hPairs 3 0 (by decide)
  obtain ⟨wOne, hwOneMem, hwOneEq⟩ := hPairs 3 1 (by decide)
  obtain ⟨wTwo, hwTwoMem, hwTwoEq⟩ := hPairs 3 2 (by decide)
  obtain ⟨hpZLo, hpZHi, hXZLo, hXZHi, hYZLo, hYZHi, hSumZ⟩ :=
    critical_diagFace_band_hub_bounds hc hepsLo hepsHi hBandLo hBandHi hChords hPolar
      (i := 0) (pIdx := 1) (qIdx := 2) (Or.inl ⟨rfl, rfl, rfl⟩) hwZeroMem hwZeroEq
  obtain ⟨hpOLo, hpOHi, hXOLo, hXOHi, hYOLo, hYOHi, hSumO⟩ :=
    critical_diagFace_band_hub_bounds hc hepsLo hepsHi hBandLo hBandHi hChords hPolar
      (i := 1) (pIdx := 2) (qIdx := 0) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hwOneMem hwOneEq
  obtain ⟨hpTwLo, hpTwHi, hXTwLo, hXTwHi, hYTwLo, hYTwHi, hSumTw⟩ :=
    critical_diagFace_band_hub_bounds hc hepsLo hepsHi hBandLo hBandHi hChords hPolar
      (i := 2) (pIdx := 0) (qIdx := 1) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hwTwoMem hwTwoEq
  obtain ⟨hDecZO, hDecOTw, hDecTwZ, hDecFour⟩ :=
    critical_diagFace_band_det_decomp (wZero := wZero) (wOne := wOne) (wTwo := wTwo) (uDF := uDF)
  obtain ⟨hIdZO, hIdOTw, hIdTwZ, hIdFour⟩ :=
    apex_ideal_det_identities (wZero := wZero) (wOne := wOne) (wTwo := wTwo) (uLead := uDF 0)
  have hDetOne : ∀ {rA rB rC rD : Fin 4 → ℝ},
      rA ∈ PolarPool → rB ∈ PolarPool → rC ∈ PolarPool → rD ∈ PolarPool →
      |(Matrix.of ![rA, rB, rC, rD]).det| ≤ 1 := fun hA hB hC hD =>
    hMaxDet _ fun idx =>
      match idx with
      | ⟨0, _⟩ => hA | ⟨1, _⟩ => hB | ⟨2, _⟩ => hC | ⟨3, _⟩ => hD
  have hTripleErr : ∀ {dFirst dSecond dThird : ℝ},
      |dFirst| ≤ 1 → |dSecond| ≤ 1 → |dThird| ≤ 1 →
      (uDF 1 - uDF 0) * dFirst + (uDF 2 - uDF 0) * dSecond + uDF 3 * dThird ≤ (8 / 1000 : ℝ) := by
    intro dFirst dSecond dThird hF hS hT
    have hA : (uDF 1 - uDF 0) * dFirst ≤ |uDF 1 - uDF 0| := by
      calc (uDF 1 - uDF 0) * dFirst ≤ |(uDF 1 - uDF 0) * dFirst| := le_abs_self _
        _ = |uDF 1 - uDF 0| * |dFirst| := abs_mul _ _
        _ ≤ |uDF 1 - uDF 0| * 1 := mul_le_mul_of_nonneg_left hF (abs_nonneg _)
        _ = |uDF 1 - uDF 0| := mul_one _
    have hB : (uDF 2 - uDF 0) * dSecond ≤ |uDF 2 - uDF 0| := by
      calc (uDF 2 - uDF 0) * dSecond ≤ |(uDF 2 - uDF 0) * dSecond| := le_abs_self _
        _ = |uDF 2 - uDF 0| * |dSecond| := abs_mul _ _
        _ ≤ |uDF 2 - uDF 0| * 1 := mul_le_mul_of_nonneg_left hS (abs_nonneg _)
        _ = |uDF 2 - uDF 0| := mul_one _
    have hC : uDF 3 * dThird ≤ |uDF 3| := by
      calc uDF 3 * dThird ≤ |uDF 3 * dThird| := le_abs_self _
        _ = |uDF 3| * |dThird| := abs_mul _ _
        _ ≤ |uDF 3| * 1 := mul_le_mul_of_nonneg_left hT (abs_nonneg _)
        _ = |uDF 3| := mul_one _
    linarith only [hA, hB, hC, hTotalErr]
  have hBZ := hBasis 0
  have hBO := hBasis 1
  have hBTw := hBasis 2
  have hBTh := hBasis 3
  have hDetZOBound :
      uDF 0 * (wOne 3 * (wZero 1 - wZero 0) + wZero 3 * (wOne 0 - wOne 1)) ≤ (1008 / 1000 : ℝ) := by
    have hRaw := (abs_le.mp (hDetOne hwZeroMem hwOneMem huDFMem hBTw)).1
    have hErr := hTripleErr (hDetOne hwZeroMem hwOneMem hBO hBTw)
      (hDetOne hwZeroMem hwOneMem hBTw hBTw) (hDetOne hwZeroMem hwOneMem hBTh hBTw)
    linarith only [hRaw, hDecZO, hIdZO, hErr]
  have hDetOTwBound :
      uDF 0 * (wTwo 3 * (wOne 2 - wOne 1) + wOne 3 * (wTwo 1 - wTwo 2)) ≤ (1008 / 1000 : ℝ) := by
    have hRaw := (abs_le.mp (hDetOne hwOneMem hwTwoMem huDFMem hBZ)).1
    have hErr := hTripleErr (hDetOne hwOneMem hwTwoMem hBO hBZ)
      (hDetOne hwOneMem hwTwoMem hBTw hBZ) (hDetOne hwOneMem hwTwoMem hBTh hBZ)
    linarith only [hRaw, hDecOTw, hIdOTw, hErr]
  have hDetTwZBound :
      uDF 0 * (wZero 3 * (wTwo 0 - wTwo 2) + wTwo 3 * (wZero 2 - wZero 0)) ≤ (1008 / 1000 : ℝ) := by
    have hRaw := (abs_le.mp (hDetOne hwTwoMem hwZeroMem huDFMem hBO)).1
    have hErr := hTripleErr (hDetOne hwTwoMem hwZeroMem hBO hBO)
      (hDetOne hwTwoMem hwZeroMem hBTw hBO) (hDetOne hwTwoMem hwZeroMem hBTh hBO)
    linarith only [hRaw, hDecTwZ, hIdTwZ, hErr]
  have hDetFourBound :
      uDF 0 * (wZero 3 * ((wOne 2 - wOne 1) * (wTwo 0 - wTwo 2) -
          (wOne 2 - wOne 1) * (wTwo 1 - wTwo 2) + (wOne 0 - wOne 1) * (wTwo 1 - wTwo 2)) +
        wOne 3 * ((wTwo 0 - wTwo 2) * (wZero 1 - wZero 0) -
          (wTwo 0 - wTwo 2) * (wZero 2 - wZero 0) + (wTwo 1 - wTwo 2) * (wZero 2 - wZero 0)) +
        wTwo 3 * ((wZero 1 - wZero 0) * (wOne 2 - wOne 1) -
          (wZero 1 - wZero 0) * (wOne 0 - wOne 1) + (wZero 2 - wZero 0) * (wOne 0 - wOne 1))) ≤
        (1008 / 1000 : ℝ) := by
    have hRaw := (abs_le.mp (hDetOne hwZeroMem hwOneMem hwTwoMem huDFMem)).1
    have hErr := hTripleErr (hDetOne hwZeroMem hwOneMem hwTwoMem hBO)
      (hDetOne hwZeroMem hwOneMem hwTwoMem hBTw) (hDetOne hwZeroMem hwOneMem hwTwoMem hBTh)
    linarith only [hRaw, hDecFour, hIdFour, hErr]
  by_cases hAllSmall :
      wZero 3 ≤ (17 / 25 : ℝ) ∧ wOne 3 ≤ (17 / 25 : ℝ) ∧ wTwo 3 ≤ (17 / 25 : ℝ)
  · obtain ⟨hZS, hOS, hTwS⟩ := hAllSmall
    have hQZero := quad_factor_common_ge
      (a := wOne 2 - wOne 1) (b := wTwo 0 - wTwo 2)
      (c := wOne 0 - wOne 1) (d := wTwo 1 - wTwo 2)
      (by linarith only [hSumO, hOS, hYOHi]) (by linarith only [hXOHi])
      (by linarith only [hSumTw, hTwS, hYTwHi]) (by linarith only [hSumO, hOS, hXOHi])
      (by linarith only [hSumTw, hTwS, hXTwHi]) (by linarith only [hYTwHi])
    have hQOne := quad_factor_common_ge
      (a := wTwo 0 - wTwo 2) (b := wZero 1 - wZero 0)
      (c := wTwo 1 - wTwo 2) (d := wZero 2 - wZero 0)
      (by linarith only [hSumTw, hTwS, hYTwHi]) (by linarith only [hXTwHi])
      (by linarith only [hSumZ, hZS, hYZHi]) (by linarith only [hSumTw, hTwS, hXTwHi])
      (by linarith only [hSumZ, hZS, hXZHi]) (by linarith only [hYZHi])
    have hQTwo := quad_factor_common_ge
      (a := wZero 1 - wZero 0) (b := wOne 2 - wOne 1)
      (c := wZero 2 - wZero 0) (d := wOne 0 - wOne 1)
      (by linarith only [hSumZ, hZS, hYZHi]) (by linarith only [hXZHi])
      (by linarith only [hSumO, hOS, hYOHi]) (by linarith only [hSumZ, hZS, hXZHi])
      (by linarith only [hSumO, hOS, hXOHi]) (by linarith only [hYOHi])
    have hMZero := mul_le_mul_of_nonneg_left hQZero (by linarith only [hpZLo])
    have hMOne := mul_le_mul_of_nonneg_left hQOne (by linarith only [hpOLo])
    have hMTwo := mul_le_mul_of_nonneg_left hQTwo (by linarith only [hpTwLo])
    nlinarith only [huDFLo, hpZLo, hpOLo, hpTwLo, hMZero, hMOne, hMTwo, hDetFourBound]
  · have hDZO : (568 / 1000 : ℝ) *
        (wOne 3 * (wZero 1 - wZero 0) + wZero 3 * (wOne 0 - wOne 1)) ≤ (1008 / 1000 : ℝ) := by
      have hNonneg : 0 ≤ wOne 3 * (wZero 1 - wZero 0) + wZero 3 * (wOne 0 - wOne 1) :=
        add_nonneg (mul_nonneg (by linarith only [hpOLo]) (by linarith only [hXZLo]))
          (mul_nonneg (by linarith only [hpZLo]) (by linarith only [hYOLo]))
      exact le_trans (mul_le_mul_of_nonneg_right huDFLo hNonneg) hDetZOBound
    have hDOTw : (568 / 1000 : ℝ) *
        (wTwo 3 * (wOne 2 - wOne 1) + wOne 3 * (wTwo 1 - wTwo 2)) ≤ (1008 / 1000 : ℝ) := by
      have hNonneg : 0 ≤ wTwo 3 * (wOne 2 - wOne 1) + wOne 3 * (wTwo 1 - wTwo 2) :=
        add_nonneg (mul_nonneg (by linarith only [hpTwLo]) (by linarith only [hXOLo]))
          (mul_nonneg (by linarith only [hpOLo]) (by linarith only [hYTwLo]))
      exact le_trans (mul_le_mul_of_nonneg_right huDFLo hNonneg) hDetOTwBound
    have hDTwZ : (568 / 1000 : ℝ) *
        (wZero 3 * (wTwo 0 - wTwo 2) + wTwo 3 * (wZero 2 - wZero 0)) ≤ (1008 / 1000 : ℝ) := by
      have hNonneg : 0 ≤ wZero 3 * (wTwo 0 - wTwo 2) + wTwo 3 * (wZero 2 - wZero 0) :=
        add_nonneg (mul_nonneg (by linarith only [hpZLo]) (by linarith only [hXTwLo]))
          (mul_nonneg (by linarith only [hpTwLo]) (by linarith only [hYZLo]))
      exact le_trans (mul_le_mul_of_nonneg_right huDFLo hNonneg) hDetTwZBound
    have hWeightedLe :
        (568 / 1000 : ℝ) *
          (wOne 3 * wTwo 3 * ((24 / 5 : ℝ) - (1502 / 500 : ℝ) * wZero 3) +
           wTwo 3 * wZero 3 * ((24 / 5 : ℝ) - (1502 / 500 : ℝ) * wOne 3) +
           wZero 3 * wOne 3 * ((24 / 5 : ℝ) - (1502 / 500 : ℝ) * wTwo 3)) ≤
          (1008 / 1000 : ℝ) * (wZero 3 + wOne 3 + wTwo 3) := by
      have hWFirst := mul_le_mul_of_nonneg_left hDZO (by linarith only [hpTwLo])
      have hWSecond := mul_le_mul_of_nonneg_left hDOTw (by linarith only [hpZLo])
      have hWThird := mul_le_mul_of_nonneg_left hDTwZ (by linarith only [hpOLo])
      have hProdZO : 0 ≤ wZero 3 * wOne 3 :=
        mul_nonneg (by linarith only [hpZLo]) (by linarith only [hpOLo])
      have hProdOTw : 0 ≤ wOne 3 * wTwo 3 :=
        mul_nonneg (by linarith only [hpOLo]) (by linarith only [hpTwLo])
      have hProdTwZ : 0 ≤ wTwo 3 * wZero 3 :=
        mul_nonneg (by linarith only [hpTwLo]) (by linarith only [hpZLo])
      have hSZ := mul_le_mul_of_nonneg_left hSumZ hProdOTw
      have hSO := mul_le_mul_of_nonneg_left hSumO hProdTwZ
      have hSTw := mul_le_mul_of_nonneg_left hSumTw hProdZO
      linarith only [hWFirst, hWSecond, hWThird, hSZ, hSO, hSTw]
    have hWeightedGt :
        (1008 / 1000 : ℝ) * (wZero 3 + wOne 3 + wTwo 3) <
          (568 / 1000 : ℝ) *
            (wOne 3 * wTwo 3 * ((24 / 5 : ℝ) - (1502 / 500 : ℝ) * wZero 3) +
             wTwo 3 * wZero 3 * ((24 / 5 : ℝ) - (1502 / 500 : ℝ) * wOne 3) +
             wZero 3 * wOne 3 * ((24 / 5 : ℝ) - (1502 / 500 : ℝ) * wTwo 3)) := by
      by_cases hZGe : (17 / 25 : ℝ) ≤ wZero 3
      · exact multilinear_critical_band_pos hZGe hpZHi hpOLo hpOHi hpTwLo hpTwHi
      · by_cases hOGe : (17 / 25 : ℝ) ≤ wOne 3
        · have hCyc := multilinear_critical_band_pos hOGe hpOHi hpTwLo hpTwHi hpZLo hpZHi
          linarith only [hCyc]
        · have hTwGe : (17 / 25 : ℝ) ≤ wTwo 3 := by
            by_contra hTwNot
            exact hAllSmall ⟨le_of_lt (not_le.mp hZGe), le_of_lt (not_le.mp hOGe),
              le_of_lt (not_le.mp hTwNot)⟩
          have hCyc := multilinear_critical_band_pos hTwGe hpTwHi hpZLo hpZHi hpOLo hpOHi
          linarith only [hCyc]
    linarith only [hWeightedLe, hWeightedGt]

/-- Unconditional `H_4 ≤ 91` across the `2`-dimensional interior critical `diagFace` strip
`255 / 2048 ≤ eps ≤ 1 / 8`, `1 ≤ alpha * (3 - 12 * eps) ≤ 1 + 1 / 1048576`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_critical_diagFace_band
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
    (hepsLo : (255 / 2048 : ℝ) ≤ eps) (hepsHi : eps ≤ (1 / 8 : ℝ))
    (hBandLo : 1 ≤ alpha * (3 - 12 * eps))
    (hBandHi : alpha * (3 - 12 * eps) ≤ 1 + (1 / 1048576 : ℝ)) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_critical_diagFace_band
      hc hepsLo hepsHi hBandLo hBandHi
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-! ## Section 3: Universal `12`-Dimensional Open `ℓ_∞`-Ball Perturbation Theorem -/

/-- Coordinatewise open-orthotope entry slack at coordinate `r : Fin 4` for a reference contact
matrix `cRef`, permutation `σ`, tip `i`, quarter box `m`, simplex weight `γ`, and step `η`. -/
def orthotopeEntryCoordSlack (cRef : Fin 4 → (Fin 4 → ℝ))
    (σ : Equiv.Perm (Fin 4)) (i : Fin 4) (m : Fin 88) (γ : Fin 4 → ℝ) (η : ℝ)
    (r : Fin 4) : ℝ :=
  min ((cRef (σ i) r + η * permutedQuarterDir σ cRef m r) -
        (weightedContactSum cRef γ r - γ r))
      (weightedContactSum cRef γ r -
        (cRef (σ i) r + η * permutedQuarterDir σ cRef m r))

/-- Minimum open-orthotope entry slack across all four coordinates `r ∈ Fin 4`. -/
def orthotopeEntryMinSlack (cRef : Fin 4 → (Fin 4 → ℝ))
    (σ : Equiv.Perm (Fin 4)) (i : Fin 4) (m : Fin 88) (γ : Fin 4 → ℝ) (η : ℝ) : ℝ :=
  min (min (orthotopeEntryCoordSlack cRef σ i m γ η 0)
           (orthotopeEntryCoordSlack cRef σ i m γ η 1))
      (min (orthotopeEntryCoordSlack cRef σ i m γ η 2)
           (orthotopeEntryCoordSlack cRef σ i m γ η 3))

/-- Exact `12`-dimensional open `ℓ_∞`-ball radius `orthotopeEntryMinSlack / (2 + η)` guaranteed to
preserve strict open-orthotope entry. -/
def orthotopeEntryBallRadius (cRef : Fin 4 → (Fin 4 → ℝ))
    (σ : Equiv.Perm (Fin 4)) (i : Fin 4) (m : Fin 88) (γ : Fin 4 → ℝ) (η : ℝ) : ℝ :=
  orthotopeEntryMinSlack cRef σ i m γ η / (2 + η)

/-- Strict positivity of `orthotopeEntryBallRadius cRef σ i m γ η` whenever `(cRef, σ, i, m, γ, η)`
satisfies strict open-orthotope entry with `0 < η`. -/
theorem orthotopeEntryBallRadius_pos
    {cRef : Fin 4 → (Fin 4 → ℝ)} {σ : Equiv.Perm (Fin 4)} {i : Fin 4} {m : Fin 88}
    {γ : Fin 4 → ℝ} {η : ℝ}
    (hηPos : 0 < η)
    (hOpenRef : ∀ r : Fin 4,
      weightedContactSum cRef γ r - γ r < cRef (σ i) r + η * permutedQuarterDir σ cRef m r ∧
      cRef (σ i) r + η * permutedQuarterDir σ cRef m r < weightedContactSum cRef γ r) :
    0 < orthotopeEntryBallRadius cRef σ i m γ η := by
  have hCoordPos : ∀ r : Fin 4, 0 < orthotopeEntryCoordSlack cRef σ i m γ η r := fun r =>
    lt_min (sub_pos.mpr (hOpenRef r).1) (sub_pos.mpr (hOpenRef r).2)
  have hMinPos : 0 < orthotopeEntryMinSlack cRef σ i m γ η :=
    lt_min (lt_min (hCoordPos 0) (hCoordPos 1)) (lt_min (hCoordPos 2) (hCoordPos 3))
  exact div_pos hMinPos (by linarith only [hηPos])

private lemma orthotopeEntryMinSlack_le_coord
    (cRef : Fin 4 → (Fin 4 → ℝ))
    (σ : Equiv.Perm (Fin 4)) (i : Fin 4) (m : Fin 88) (γ : Fin 4 → ℝ) (η : ℝ)
    (r : Fin 4) :
    orthotopeEntryMinSlack cRef σ i m γ η ≤ orthotopeEntryCoordSlack cRef σ i m γ η r := by
  fin_cases r <;> dsimp [orthotopeEntryMinSlack]
  · exact le_trans (min_le_left _ _) (min_le_left _ _)
  · exact le_trans (min_le_left _ _) (min_le_right _ _)
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)

/-- Exact `1`-Lipschitz continuity of `contactQuarterDir · m r` with respect to the `ℓ_∞` metric on
contact matrices (by `symmetricQuarterBox_sideSum m = 1`). -/
theorem contactQuarterDir_lipschitz_one
    {c cRef : Fin 4 → (Fin 4 → ℝ)} {ρ : ℝ}
    (hClose : ∀ j k : Fin 4, |c j k - cRef j k| ≤ ρ)
    (m : Fin 88) (r : Fin 4) :
    |contactQuarterDir c m r - contactQuarterDir cRef m r| ≤ ρ := by
  have hValid := symmetricQuarterBox_valid m
  have hSideRat := symmetricQuarterBox_sideSum m
  have hWidthNonneg : ∀ k : Fin 4, 0 ≤ ((symmetricQuarterBox m).width k : ℝ) := by
    intro k
    have hk := (hValid k).2.1
    dsimp [QBox.width]
    exact_mod_cast sub_nonneg.mpr hk
  have hWidthSum : (∑ k : Fin 4, ((symmetricQuarterBox m).width k : ℝ)) = 1 := by
    dsimp [QBox.sideSum] at hSideRat
    exact_mod_cast hSideRat
  have hDiffId : contactQuarterDir c m r - contactQuarterDir cRef m r =
      ∑ k : Fin 4, ((symmetricQuarterBox m).width k : ℝ) * (c k r - cRef k r) := by
    dsimp [contactQuarterDir]
    simp only [Fin.sum_univ_four]
    ring
  rw [hDiffId, Fin.sum_univ_four]
  rw [Fin.sum_univ_four] at hWidthSum
  have hTerm : ∀ k : Fin 4,
      |((symmetricQuarterBox m).width k : ℝ) * (c k r - cRef k r)| ≤
        ((symmetricQuarterBox m).width k : ℝ) * ρ := by
    intro k
    rw [abs_mul, abs_of_nonneg (hWidthNonneg k)]
    exact mul_le_mul_of_nonneg_left (hClose k r) (hWidthNonneg k)
  have hRhoSum :
      (((symmetricQuarterBox m).width 0 : ℝ) + ((symmetricQuarterBox m).width 1 : ℝ) +
        ((symmetricQuarterBox m).width 2 : ℝ) + ((symmetricQuarterBox m).width 3 : ℝ)) * ρ = ρ := by
    rw [hWidthSum, one_mul]
  have hZ := abs_le.mp (hTerm 0)
  have hO := abs_le.mp (hTerm 1)
  have hTw := abs_le.mp (hTerm 2)
  have hTh := abs_le.mp (hTerm 3)
  exact abs_le.mpr ⟨by linarith [hZ.1, hO.1, hTw.1, hTh.1, hRhoSum],
    by linarith [hZ.2, hO.2, hTw.2, hTh.2, hRhoSum]⟩

/-- Exact `1`-Lipschitz continuity of `permutedQuarterDir σ · m r` with respect to the `ℓ_∞` metric
on contact matrices. -/
theorem permutedQuarterDir_lipschitz_one
    {c cRef : Fin 4 → (Fin 4 → ℝ)} {ρ : ℝ}
    (σ : Equiv.Perm (Fin 4))
    (hClose : ∀ j k : Fin 4, |c j k - cRef j k| ≤ ρ)
    (m : Fin 88) (r : Fin 4) :
    |permutedQuarterDir σ c m r - permutedQuarterDir σ cRef m r| ≤ ρ := by
  dsimp [permutedQuarterDir]
  rw [coordPermLinearEquiv_symm_apply, coordPermLinearEquiv_symm_apply]
  exact contactQuarterDir_lipschitz_one
    (fun j k => hClose (σ j) (σ k)) m (σ.symm r)

/-- Exact `1`-Lipschitz continuity of `weightedContactSum · γ r` for any simplex weight `γ`. -/
theorem weightedContactSum_lipschitz_one
    {c cRef : Fin 4 → (Fin 4 → ℝ)} {γ : Fin 4 → ℝ} {ρ : ℝ}
    (hγNonneg : ∀ k : Fin 4, 0 ≤ γ k) (hγSum : (∑ k : Fin 4, γ k) = 1)
    (hClose : ∀ j k : Fin 4, |c j k - cRef j k| ≤ ρ)
    (r : Fin 4) :
    |weightedContactSum c γ r - weightedContactSum cRef γ r| ≤ ρ := by
  have hDiffId : weightedContactSum c γ r - weightedContactSum cRef γ r =
      ∑ k : Fin 4, γ k * (c k r - cRef k r) := by
    dsimp [weightedContactSum]
    simp only [Fin.sum_univ_four]
    ring
  rw [hDiffId, Fin.sum_univ_four]
  have hSumFour : γ 0 + γ 1 + γ 2 + γ 3 = 1 := by
    simpa [Fin.sum_univ_four] using hγSum
  have hTerm : ∀ k : Fin 4, |γ k * (c k r - cRef k r)| ≤ γ k * ρ := by
    intro k
    rw [abs_mul, abs_of_nonneg (hγNonneg k)]
    exact mul_le_mul_of_nonneg_left (hClose k r) (hγNonneg k)
  have hRhoSum : (γ 0 + γ 1 + γ 2 + γ 3) * ρ = ρ := by
    rw [hSumFour, one_mul]
  have hZ := abs_le.mp (hTerm 0)
  have hO := abs_le.mp (hTerm 1)
  have hTw := abs_le.mp (hTerm 2)
  have hTh := abs_le.mp (hTerm 3)
  exact abs_le.mpr ⟨by linarith [hZ.1, hO.1, hTw.1, hTh.1, hRhoSum],
    by linarith [hZ.2, hO.2, hTw.2, hTh.2, hRhoSum]⟩

/-- **Universal `12`-Dimensional `S_4`-Orbit Open `ℓ_∞`-Ball Polar Refutation Theorem**:
Every strict open-orthotope entry witness `(cRef, σ, i, m, γ, η)` refutes
`HasSymmetricGroupPolarCertificate c` across all `24` `S_4`-conjugate `12`-dimensional open
`ℓ_∞`-balls `∀ j k, k ≠ j → |c (τ j) (τ k) - cRef j k| < orthotopeEntryBallRadius cRef σ i m γ η`. -/
theorem not_hasSymmetricGroupPolarCertificate_of_orthotope_entry_ball
    {c cRef : Fin 4 → (Fin 4 → ℝ)}
    {τ σ : Equiv.Perm (Fin 4)} {i : Fin 4} {m : Fin 88}
    {γ : Fin 4 → ℝ} {η : ℝ}
    (hcRefTop : ∀ j : Fin 4, cRef j j = 1)
    (hγNonneg : ∀ k : Fin 4, 0 ≤ γ k) (hγSum : (∑ k : Fin 4, γ k) = 1) (hηPos : 0 < η)
    (hOpenRef : ∀ r : Fin 4,
      weightedContactSum cRef γ r - γ r < cRef (σ i) r + η * permutedQuarterDir σ cRef m r ∧
      cRef (σ i) r + η * permutedQuarterDir σ cRef m r < weightedContactSum cRef γ r)
    (hBall : ∀ j k : Fin 4, k ≠ j →
      |c (τ j) (τ k) - cRef j k| < orthotopeEntryBallRadius cRef σ i m γ η) :
    ¬ HasSymmetricGroupPolarCertificate c := by
  intro hCert
  have hCertPerm : HasSymmetricGroupPolarCertificate (permutedContactMatrix τ c) :=
    hasSymmetricGroupPolarCertificate_permuted τ hCert
  let cPerm : Fin 4 → (Fin 4 → ℝ) := permutedContactMatrix τ c
  have hcPermTop : ∀ j : Fin 4, cPerm j j = 1 := hCertPerm.1
  let rad : ℝ := orthotopeEntryBallRadius cRef σ i m γ η
  have hRadPos : 0 < rad := orthotopeEntryBallRadius_pos hηPos hOpenRef
  have hStrictAll : ∀ j k : Fin 4, |cPerm j k - cRef j k| < rad := by
    intro j k
    by_cases hkj : k = j
    · rw [hkj, hcPermTop j, hcRefTop j, sub_self, abs_zero]; exact hRadPos
    · exact hBall j k hkj
  have hCloseAll : ∀ j k : Fin 4, |cPerm j k - cRef j k| ≤ rad :=
    fun j k => le_of_lt (hStrictAll j k)
  have hRadMul : (2 + η) * rad = orthotopeEntryMinSlack cRef σ i m γ η := by
    dsimp [rad, orthotopeEntryBallRadius]
    exact mul_div_cancel₀ _ (by linarith only [hηPos])
  have hOpenPerm : ∀ r : Fin 4,
      weightedContactSum cPerm γ r - γ r < cPerm (σ i) r + η * permutedQuarterDir σ cPerm m r ∧
      cPerm (σ i) r + η * permutedQuarterDir σ cPerm m r < weightedContactSum cPerm γ r := by
    intro r
    have hSlackLe := orthotopeEntryMinSlack_le_coord cRef σ i m γ η r
    have hLoSlack : orthotopeEntryCoordSlack cRef σ i m γ η r ≤
        (cRef (σ i) r + η * permutedQuarterDir σ cRef m r) -
          (weightedContactSum cRef γ r - γ r) := min_le_left _ _
    have hHiSlack : orthotopeEntryCoordSlack cRef σ i m γ η r ≤
        weightedContactSum cRef γ r -
          (cRef (σ i) r + η * permutedQuarterDir σ cRef m r) := min_le_right _ _
    have hCErr := abs_lt.mp (hStrictAll (σ i) r)
    have hDirErr := abs_le.mp (permutedQuarterDir_lipschitz_one σ hCloseAll m r)
    have hWErr := abs_le.mp (weightedContactSum_lipschitz_one hγNonneg hγSum hCloseAll r)
    have hEtaDirLo : -(η * rad) ≤ η * (permutedQuarterDir σ cPerm m r - permutedQuarterDir σ cRef m r) := by
      have hM := mul_le_mul_of_nonneg_left hDirErr.1 (le_of_lt hηPos)
      linarith only [hM]
    have hEtaDirHi : η * (permutedQuarterDir σ cPerm m r - permutedQuarterDir σ cRef m r) ≤ η * rad :=
      mul_le_mul_of_nonneg_left hDirErr.2 (le_of_lt hηPos)
    exact ⟨by linarith only [hRadMul, hSlackLe, hLoSlack, hCErr.1, hEtaDirLo, hWErr.2],
           by linarith only [hRadMul, hSlackLe, hHiSlack, hCErr.2, hEtaDirHi, hWErr.1]⟩
  exact not_hasSymmetricGroupPolarCertificate_of_orthotope_entry hγNonneg hγSum hηPos hOpenPerm
    hCertPerm

/-- **Universal `12`-Dimensional `S_4`-Orbit Open `ℓ_∞`-Ball Covering Corollary (`H_4 ≤ 91`)**:
Establishes `CoveredBySmallerHomothets K 91` for every Case-2 body whose contact matrix `c` lies
within `< orthotopeEntryBallRadius cRef σ i m γ η` of any `S_4`-conjugate of a strict
open-orthotope entry witness `cRef`. -/
theorem coveredBySmallerHomothets_ninety_one_of_orthotope_entry_ball
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c cRef : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ}
    {τ σ : Equiv.Perm (Fin 4)} {i : Fin 4} {m : Fin 88}
    {γ : Fin 4 → ℝ} {η : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hcRefTop : ∀ j : Fin 4, cRef j j = 1)
    (hγNonneg : ∀ k : Fin 4, 0 ≤ γ k) (hγSum : (∑ k : Fin 4, γ k) = 1) (hηPos : 0 < η)
    (hOpenRef : ∀ r : Fin 4,
      weightedContactSum cRef γ r - γ r < cRef (σ i) r + η * permutedQuarterDir σ cRef m r ∧
      cRef (σ i) r + η * permutedQuarterDir σ cRef m r < weightedContactSum cRef γ r)
    (hBall : ∀ j k : Fin 4, k ≠ j →
      |c (τ j) (τ k) - cRef j k| < orthotopeEntryBallRadius cRef σ i m γ η) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    (not_hasSymmetricGroupPolarCertificate_of_orthotope_entry_ball
      hcRefTop hγNonneg hγSum hηPos hOpenRef hBall)

end

end TruthMines.HadwigerCoveringFourDim
