import TruthMines.HadwigerCoveringFourDim.PartialRetreatAndReductions

/-!
# Algebraic Polar Obstruction Theory and Unconditional Subcase-2b Regimes for `H_4 ≤ 91`

Building on `coveredBySmallerHomothets_ninety_one_master_reduction` in
`PartialRetreatAndReductions.lean`, this module analyzes the residual Case-2 Subcase-2b
Free-Tip Evasion locus and establishes:

1. **Exact Chord Collapse & Zero-Loss Open-Orthotope Interior of `P_0(c)`**:
   - `chord_basepoint_eq_contact_sub_stdBasis`: In Case 2, uniqueness of the four upper facet
     contacts forces `a k = c k - stdBasis k` for every `k : Fin 4`, collapsing the 24 parameters
     `(a, c)` to the 12 off-diagonal entries of `c`.
   - `chordHull_orthotope_subset` & `chordHull_orthotope_mem_interior`: For every simplex weight
     `γ` (`∀ k, 0 ≤ γ k`, `∑ k, γ k = 1`), the axis-parallel orthotope
     `∏_r [(∑_k γ_k c_k)_r - γ_r, (∑_k γ_k c_k)_r]` lies inside `K`, and its open interior lies
     inside `interior K`. In particular, `contactCentroid c + (-1/8, 1/8)^4 ⊆ interior K`.
2. **Unconditional `H_4 ≤ 91` for Outer-Corner Contacts
   (`coveredBySmallerHomothets_ninety_one_of_outer_corner_contact`)**:
   Whenever at least one upper contact `c i` satisfies `c i k ∈ (0, 1/4) ∪ (3/4, 1)` for all
   `k ≠ i`, stepping slightly past `t = 1` along the matching corner quarter-box direction enters
   `contactCentroid c + (-1/8, 1/8)^4 ⊆ interior K`, yielding `CoveredBySmallerHomothets K 91`.
3. **Complete Elimination of `Illuminates` via Width-One Blocking Polar Outer Normals
   (`exists_blocking_diffPolar_of_not_illuminates` &
   `coveredBySmallerHomothets_ninety_one_pure_polar_reduction`)**:
   Every non-illuminated contact-direction pair `(c i, d)` admits a supporting outer normal
   `u ∈ DiffPolar K` and width witness `yMin ∈ K` with `∑ k, u k * d k ≥ 0` and
   `∑ k, u k * (c i k - yMin k) = 1`, converting the residual Subcase-2b branch into a purely
   finite-dimensional polar determinant system with zero topological predicates.
4. **Unconditional `H_4 ≤ 91` on a 12-Dimensional Open Midpoint Hypercube
   (`not_subcase_two_b_near_midpoint` & `coveredBySmallerHomothets_ninety_one_near_midpoint`)**:
   Across the 12-dimensional open hypercube `|c i k - 1/2| < 1 / 16384` (`i ≠ k`) centered at the
   symmetric midpoint configuration, the 14-vector polar family `{e_k} ∪ {w^{(i,j)}} ∪ {u^{(0,1)}}`
   forces a `4 × 4` determinant strictly larger than `1`, proving `CoveredBySmallerHomothets K 91`.
5. **Complete Unconditional Resolution of All Symmetric-Contact Case-2 Bodies
   (`coveredBySmallerHomothets_ninety_one_of_symmetric_contacts`)**:
   Every Case-2 body whose four upper contacts have symmetric off-diagonal entries (`c i k = t`
   for all `i ≠ k`, across every `t ∈ (0, 1)`) is covered by `91` smaller positive homothets.
-/

set_option autoImplicit false

namespace TruthMines.HadwigerCoveringFourDim

open Set
open scoped BigOperators

/-! ## Section 1: Chord Collapse and Open-Orthotope Decomposition of `conv {c_k, c_k - e_k}` -/

/-- In Case 2, uniqueness of upper facet contacts inside `[0, 1]^4` forces every axis-parallel
unit chord basepoint `a k` to equal `c k - stdBasis k`. -/
theorem chord_basepoint_eq_contact_sub_stdBasis {K : Set (Fin 4 → ℝ)}
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    {a c : Fin 4 → (Fin 4 → ℝ)}
    (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j) :
    ∀ k : Fin 4, a k = c k - stdBasis k := by
  intro k
  have hLo : 0 ≤ a k k := (hcube (a k) (ha k).1 k).1
  have hHi : (a k + stdBasis k) k ≤ 1 := (hcube (a k + stdBasis k) (ha k).2 k).2
  have hBasisSelf : stdBasis k k = 1 := by simp [stdBasis]
  have hTop : (a k + stdBasis k) k = 1 := by
    simp only [Pi.add_apply, hBasisSelf] at hHi ⊢
    linarith
  have hUpperEq : a k + stdBasis k = c k := hcUniq k (a k + stdBasis k) (ha k).2 hTop
  ext r
  have hCoord := congr_fun hUpperEq r
  simp only [Pi.add_apply, Pi.sub_apply] at hCoord ⊢
  linarith

/-- Nominal quarter-box direction expressed directly in terms of the four upper contacts `c`. -/
noncomputable def contactQuarterDir (c : Fin 4 → (Fin 4 → ℝ)) (m : Fin 88) : Fin 4 → ℝ :=
  fun j =>
    (∑ k : Fin 4, ((symmetricQuarterBox m).width k : ℝ) *
      (c k j - (1 / 2 : ℝ) * stdBasis k j)) -
    ((symmetricQuarterBox m).center j : ℝ)

/-- Under `a k = c k - stdBasis k`, `nominalQuarterBoxDir a m` agrees identically with
`contactQuarterDir c m`. -/
theorem nominalQuarterBoxDir_eq_contactQuarterDir
    {a c : Fin 4 → (Fin 4 → ℝ)} (haEq : ∀ k : Fin 4, a k = c k - stdBasis k) (m : Fin 88) :
    nominalQuarterBoxDir a m = contactQuarterDir c m := by
  ext j
  dsimp [nominalQuarterBoxDir, contactQuarterDir]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [haEq k]
  simp only [Pi.sub_apply]
  ring

/-- Weighted convex combination `∑_k γ_k c_k` of the four upper contacts. -/
def weightedContactSum (c : Fin 4 → (Fin 4 → ℝ)) (γ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun r => ∑ k : Fin 4, γ k * c k r

/-- **Closed-Orthotope Inclusion in `conv {c_k, c_k - e_k}`**:
For any nonnegative weights `γ : Fin 4 → ℝ` summing to `1`, the entire closed axis-parallel
orthotope `∏_r [weightedContactSum c γ r - γ r, weightedContactSum c γ r]` is contained in `K`. -/
theorem chordHull_orthotope_subset {K : Set (Fin 4 → ℝ)} (hconv : Convex ℝ K)
    {c : Fin 4 → (Fin 4 → ℝ)}
    (hcMem : ∀ k : Fin 4, c k ∈ K) (hcSubMem : ∀ k : Fin 4, c k - stdBasis k ∈ K)
    {γ z : Fin 4 → ℝ} (hγNonneg : ∀ k : Fin 4, 0 ≤ γ k) (hγSum : (∑ k : Fin 4, γ k) = 1)
    (hzBox : ∀ r : Fin 4,
      weightedContactSum c γ r - γ r ≤ z r ∧ z r ≤ weightedContactSum c γ r) :
    z ∈ K := by
  let θ : Fin 4 → ℝ := fun r =>
    if γ r = 0 then 0 else (weightedContactSum c γ r - z r) / γ r
  have hθBounds : ∀ r : Fin 4, 0 ≤ θ r ∧ θ r ≤ 1 := by
    intro r
    dsimp [θ]
    split_ifs with hZero
    · exact ⟨le_refl 0, zero_le_one⟩
    · have hPos : 0 < γ r := lt_of_le_of_ne (hγNonneg r) (Ne.symm hZero)
      exact ⟨div_nonneg (sub_nonneg.mpr (hzBox r).2) (le_of_lt hPos),
        (div_le_one hPos).mpr (by linarith [(hzBox r).1])⟩
  have hθProd : ∀ r : Fin 4, θ r * γ r = weightedContactSum c γ r - z r := by
    intro r
    dsimp [θ]
    split_ifs with hZero
    · have hBounds := hzBox r
      rw [hZero] at hBounds
      linarith
    · exact div_mul_cancel₀ _ hZero
  let chordPt : Fin 4 → (Fin 4 → ℝ) := fun k =>
    (1 - θ k) • c k + θ k • (c k - stdBasis k)
  have hChordMem : ∀ k : Fin 4, chordPt k ∈ K := by
    intro k
    exact hconv (hcMem k) (hcSubMem k) (sub_nonneg.mpr (hθBounds k).2) (hθBounds k).1
      (sub_add_cancel 1 (θ k))
  have hCombMem : (∑ k ∈ Finset.univ, γ k • chordPt k) ∈ K :=
    hconv.sum_mem (fun k _ => hγNonneg k) hγSum (fun k _ => hChordMem k)
  have hCombEq : (∑ k ∈ Finset.univ, γ k • chordPt k) = z := by
    ext r
    have hChordCoord : ∀ k : Fin 4, chordPt k r = c k r - θ k * stdBasis k r := by
      intro k
      dsimp [chordPt]
      ring
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hChordCoord]
    have hSplit : (∑ k : Fin 4, γ k * (c k r - θ k * stdBasis k r)) =
        weightedContactSum c γ r - ∑ k : Fin 4, (γ k * θ k) * stdBasis k r := by
      dsimp [weightedContactSum]
      simp only [Fin.sum_univ_four]
      ring
    rw [hSplit]
    have hBasisSum : (∑ k : Fin 4, (γ k * θ k) * stdBasis k r) = θ r * γ r := by
      rw [Finset.sum_eq_single r]
      · dsimp [stdBasis]; simp [mul_comm]
      · intro k _ hkr
        dsimp [stdBasis]
        split_ifs with hEq
        · exact False.elim (hkr hEq.symm)
        · ring
      · intro hrNotMem
        exact False.elim (hrNotMem (Finset.mem_univ r))
    rw [hBasisSum, hθProd r]
    ring
  rwa [hCombEq] at hCombMem

/-- **Open-Orthotope Interior Inclusion**:
Whenever `z` lies strictly inside `∏_r (weightedContactSum c γ r - γ r, weightedContactSum c γ r)`
for weights `γ_k ≥ 0` summing to `1`, `z` belongs to `interior K`. -/
theorem chordHull_orthotope_mem_interior {K : Set (Fin 4 → ℝ)} (hconv : Convex ℝ K)
    {c : Fin 4 → (Fin 4 → ℝ)}
    (hcMem : ∀ k : Fin 4, c k ∈ K) (hcSubMem : ∀ k : Fin 4, c k - stdBasis k ∈ K)
    {γ z : Fin 4 → ℝ} (hγNonneg : ∀ k : Fin 4, 0 ≤ γ k) (hγSum : (∑ k : Fin 4, γ k) = 1)
    (hzOpen : ∀ r : Fin 4,
      weightedContactSum c γ r - γ r < z r ∧ z r < weightedContactSum c γ r) :
    z ∈ interior K := by
  let margin : Fin 4 → ℝ := fun r =>
    min (z r - (weightedContactSum c γ r - γ r)) (weightedContactSum c γ r - z r)
  have hMarginPos : ∀ r : Fin 4, 0 < margin r := fun r =>
    lt_min (sub_pos.mpr (hzOpen r).1) (sub_pos.mpr (hzOpen r).2)
  let rad : ℝ := min (min (margin 0) (margin 1)) (min (margin 2) (margin 3))
  have hRadPos : 0 < rad :=
    lt_min (lt_min (hMarginPos 0) (hMarginPos 1)) (lt_min (hMarginPos 2) (hMarginPos 3))
  have hRadLe : ∀ r : Fin 4, rad ≤ margin r := by
    intro r
    fin_cases r
    · exact le_trans (min_le_left _ _) (min_le_left _ _)
    · exact le_trans (min_le_left _ _) (min_le_right _ _)
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (min_le_right _ _)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨rad, hRadPos, fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  refine chordHull_orthotope_subset hconv hcMem hcSubMem hγNonneg hγSum fun r => ?_
  have hCoordLt : |y r - z r| < margin r :=
    lt_of_le_of_lt (norm_le_pi_norm (y - z) r) (lt_of_lt_of_le hy (hRadLe r))
  have hAbs := abs_lt.mp hCoordLt
  have hLoMargin : margin r ≤ z r - (weightedContactSum c γ r - γ r) := min_le_left _ _
  have hHiMargin : margin r ≤ weightedContactSum c γ r - z r := min_le_right _ _
  exact ⟨by linarith, by linarith⟩

/-- Centroid `μ(c) = (1/4) ∑_k (c_k - (1/2) e_k)` of the four unit chords `[c_k - e_k, c_k]`. -/
noncomputable def contactCentroid (c : Fin 4 → (Fin 4 → ℝ)) : Fin 4 → ℝ :=
  fun r => (1 / 4 : ℝ) * ∑ k : Fin 4, (c k r - (1 / 2 : ℝ) * stdBasis k r)

/-- The open `ℓ_∞`-cube `contactCentroid c + (-1/8, 1/8)^4` lies entirely inside `interior K`. -/
theorem contactCentroid_openCube_mem_interior {K : Set (Fin 4 → ℝ)} (hconv : Convex ℝ K)
    {c : Fin 4 → (Fin 4 → ℝ)}
    (hcMem : ∀ k : Fin 4, c k ∈ K) (hcSubMem : ∀ k : Fin 4, c k - stdBasis k ∈ K)
    {z : Fin 4 → ℝ} (hzCube : ∀ r : Fin 4, |z r - contactCentroid c r| < 1 / 8) :
    z ∈ interior K := by
  let γ : Fin 4 → ℝ := fun _ => 1 / 4
  refine chordHull_orthotope_mem_interior hconv hcMem hcSubMem
    (γ := γ) (fun _ => by norm_num) (by simp [γ]) fun r => ?_
  have hSumId : weightedContactSum c γ r = contactCentroid c r + 1 / 8 := by
    dsimp [weightedContactSum, contactCentroid, γ, stdBasis]
    fin_cases r <;> simp [Fin.sum_univ_four] <;> ring
  have hAbs := abs_lt.mp (hzCube r)
  rw [hSumId]
  dsimp [γ]
  exact ⟨by linarith, by linarith⟩

/-! ## Section 2: Unconditional `H_4 ≤ 91` for Outer-Corner Contacts -/

/-- Index `m ∈ Fin 88` (`m < 16`) of the corner quarter-box `.corner (flag 0) (flag 1) (flag 2) (flag 3)`. -/
def cornerMaskOfFlags (flag : Fin 4 → Bool) : Fin 88 :=
  ⟨(if flag 0 then 1 else 0) + (if flag 1 then 2 else 0) +
    (if flag 2 then 4 else 0) + (if flag 3 then 8 else 0),
    by split_ifs <;> omega⟩

private lemma cornerMaskOfFlags_width_rat :
    ∀ (flag : Fin 4 → Bool) (k : Fin 4),
      (symmetricQuarterBox (cornerMaskOfFlags flag)).width k = 1 / 4 := by
  decide +kernel

private lemma cornerMaskOfFlags_center_rat :
    ∀ (flag : Fin 4 → Bool) (k : Fin 4),
      (symmetricQuarterBox (cornerMaskOfFlags flag)).center k =
        if flag k then 7 / 8 else 1 / 8 := by
  decide +kernel

/-- Exact formula for `contactQuarterDir` on any of the 16 corner quarter-boxes. -/
theorem contactQuarterDir_cornerMask (c : Fin 4 → (Fin 4 → ℝ)) (flag : Fin 4 → Bool) (r : Fin 4) :
    contactQuarterDir c (cornerMaskOfFlags flag) r =
      contactCentroid c r - (if flag r then (7 / 8 : ℝ) else (1 / 8 : ℝ)) := by
  dsimp [contactQuarterDir, contactCentroid]
  have hWidth : ∀ k : Fin 4,
      ((symmetricQuarterBox (cornerMaskOfFlags flag)).width k : ℝ) = 1 / 4 := by
    intro k
    rw [cornerMaskOfFlags_width_rat flag k]
    norm_num
  have hCenter : ((symmetricQuarterBox (cornerMaskOfFlags flag)).center r : ℝ) =
      if flag r then (7 / 8 : ℝ) else (1 / 8 : ℝ) := by
    rw [cornerMaskOfFlags_center_rat flag r]
    cases flag r <;> norm_num
  simp_rw [hWidth]
  rw [hCenter, ← Finset.mul_sum]

/-- Any upper contact `c i` whose three off-diagonal coordinates all lie in `(0, 1/4) ∪ (3/4, 1)`
is illuminated by its matching corner quarter-box direction. -/
theorem illuminates_of_outer_corner_contact {K : Set (Fin 4 → ℝ)} (hconv : Convex ℝ K)
    {c : Fin 4 → (Fin 4 → ℝ)}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcSubMem : ∀ j : Fin 4, c j - stdBasis j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    {i : Fin 4}
    (hOuter : ∀ k : Fin 4, k ≠ i → c i k < 1 / 4 ∨ 3 / 4 < c i k) :
    let flag : Fin 4 → Bool := fun k => decide ((1 / 2 : ℝ) ≤ c i k)
    Illuminates K (contactQuarterDir c (cornerMaskOfFlags flag)) (c i) := by
  intro flag
  let centerCoord : Fin 4 → ℝ := fun r => if flag r then (7 / 8 : ℝ) else (1 / 8 : ℝ)
  let dir : Fin 4 → ℝ := contactQuarterDir c (cornerMaskOfFlags flag)
  have hDirEq : ∀ r : Fin 4, dir r = contactCentroid c r - centerCoord r :=
    fun r => contactQuarterDir_cornerMask c flag r
  have hFlagTop : flag i = true := by
    dsimp [flag]
    rw [hcTop i]
    exact decide_eq_true (by norm_num)
  have hCentroidLt : contactCentroid c i < 7 / 8 := by
    fin_cases i
    · dsimp [contactCentroid, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue]
      norm_num
      linarith [hcTop 0, (hcRel 1 0 (by decide)).2, (hcRel 2 0 (by decide)).2,
        (hcRel 3 0 (by decide)).2]
    · dsimp [contactCentroid, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue]
      norm_num
      linarith [hcTop 1, (hcRel 0 1 (by decide)).2, (hcRel 2 1 (by decide)).2,
        (hcRel 3 1 (by decide)).2]
    · dsimp [contactCentroid, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue]
      norm_num
      linarith [hcTop 2, (hcRel 0 2 (by decide)).2, (hcRel 1 2 (by decide)).2,
        (hcRel 3 2 (by decide)).2]
    · dsimp [contactCentroid, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue]
      norm_num
      linarith [hcTop 3, (hcRel 0 3 (by decide)).2, (hcRel 1 3 (by decide)).2,
        (hcRel 2 3 (by decide)).2]
  have hDirTopNeg : dir i < 0 := by
    rw [hDirEq i]
    dsimp [centerCoord]
    rw [hFlagTop]
    simp only [↓reduceIte]
    linarith
  have hOffSlack : ∀ k : Fin 4, k ≠ i → |c i k - centerCoord k| < 1 / 8 := by
    intro k hki
    have hBounds := hcRel i k hki
    rcases hOuter k hki with hLtQuarter | hGtThreeQuarter
    · have hFlagFalse : flag k = false := by
        dsimp [flag]
        exact decide_eq_false (by linarith)
      dsimp [centerCoord]
      rw [hFlagFalse]
      simp only [Bool.false_eq_true, ↓reduceIte, abs_lt]
      exact ⟨by linarith [hBounds.1], by linarith⟩
    · have hFlagTrue : flag k = true := by
        dsimp [flag]
        exact decide_eq_true (by linarith)
      dsimp [centerCoord]
      rw [hFlagTrue]
      simp only [↓reduceIte, abs_lt]
      exact ⟨by linarith, by linarith [hBounds.2]⟩
  let stepCoord : Fin 4 → ℝ := fun r =>
    if r = i then (1 / 8 : ℝ) / (-dir i)
    else ((1 / 8 : ℝ) - |c i r - centerCoord r|) / (|dir r| + 1)
  have hStepCoordPos : ∀ r : Fin 4, 0 < stepCoord r := by
    intro r
    dsimp [stepCoord]
    split_ifs with hri
    · exact div_pos (by norm_num) (neg_pos.mpr hDirTopNeg)
    · exact div_pos (sub_pos.mpr (hOffSlack r hri)) (by positivity)
  let η : ℝ := min (min (stepCoord 0) (stepCoord 1)) (min (stepCoord 2) (stepCoord 3))
  have hηPos : 0 < η :=
    lt_min (lt_min (hStepCoordPos 0) (hStepCoordPos 1))
      (lt_min (hStepCoordPos 2) (hStepCoordPos 3))
  have hηLe : ∀ r : Fin 4, η ≤ stepCoord r := by
    intro r
    fin_cases r
    · exact le_trans (min_le_left _ _) (min_le_left _ _)
    · exact le_trans (min_le_left _ _) (min_le_right _ _)
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨1 + η, by linarith, contactCentroid_openCube_mem_interior hconv hcMem hcSubMem fun r => ?_⟩
  have hShift : (c i + (1 + η) • dir) r - contactCentroid c r =
      (c i r - centerCoord r) + η * dir r := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hDirEq r]
    ring
  rw [hShift]
  by_cases hri : r = i
  · subst hri
    have hCenterTop : centerCoord r = 7 / 8 := by
      dsimp [centerCoord]; rw [hFlagTop]; simp
    rw [hcTop r, hCenterTop]
    have hBound : η ≤ (1 / 8 : ℝ) / (-dir r) := by
      simpa [stepCoord] using hηLe r
    have hMul : η * (-dir r) ≤ 1 / 8 := (le_div_iff₀ (neg_pos.mpr hDirTopNeg)).mp hBound
    have hMulPos : 0 < η * (-dir r) := mul_pos hηPos (neg_pos.mpr hDirTopNeg)
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  · have hBound : η ≤ ((1 / 8 : ℝ) - |c i r - centerCoord r|) / (|dir r| + 1) := by
      simpa [stepCoord, hri] using hηLe r
    have hDenPos : 0 < |dir r| + 1 := by positivity
    have hMul : η * (|dir r| + 1) ≤ (1 / 8 : ℝ) - |c i r - centerCoord r| :=
      (le_div_iff₀ hDenPos).mp hBound
    have hAbsProd : |η * dir r| < (1 / 8 : ℝ) - |c i r - centerCoord r| := by
      rw [abs_mul, abs_of_pos hηPos]
      calc η * |dir r| < η * (|dir r| + 1) := by linarith
        _ ≤ (1 / 8 : ℝ) - |c i r - centerCoord r| := hMul
    calc |(c i r - centerCoord r) + η * dir r|
        ≤ |c i r - centerCoord r| + |η * dir r| := abs_add_le _ _
      _ < 1 / 8 := by linarith

/-- **Unconditional `H_4 ≤ 91` for Outer-Corner Contacts**:
Every Case-2 normalized body `K ⊆ [0, 1]^4` having at least one exceptional upper contact `c i`
with `c i k ∈ (0, 1/4) ∪ (3/4, 1)` for all `k ≠ i` is covered by `91` smaller positive homothets. -/
theorem coveredBySmallerHomothets_ninety_one_of_outer_corner_contact {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    {i : Fin 4}
    (hOuter : ∀ k : Fin 4, k ≠ i → c i k < 1 / 4 ∨ 3 / 4 < c i k) :
    CoveredBySmallerHomothets K 91 := by
  have haEq : ∀ k : Fin 4, a k = c k - stdBasis k :=
    chord_basepoint_eq_contact_sub_stdBasis hcube ha hcUniq
  have hcSubMem : ∀ k : Fin 4, c k - stdBasis k ∈ K := by
    intro k; rw [← haEq k]; exact (ha k).1
  let flag : Fin 4 → Bool := fun k => decide ((1 / 2 : ℝ) ≤ c i k)
  have hIllum : Illuminates K (nominalQuarterBoxDir a (cornerMaskOfFlags flag)) (c i) := by
    rw [nominalQuarterBoxDir_eq_contactQuarterDir haEq]
    exact illuminates_of_outer_corner_contact hconv hcMem hcSubMem hcTop hcRel hOuter
  exact coveredBySmallerHomothets_ninety_one_of_free_tip
    hcomp hconv hint hcube ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone hIllum

/-! ## Section 3: Blocking Polar Outer Normals and Pure Finite-Dimensional Polar Reduction -/

/-- Closest-point strict separation of an exterior point `q ∉ K` from a nonempty compact convex
set `K ⊆ ℝ^4`: returns a nonzero outer normal `raw = q - zStar` such that every `y ∈ K` satisfies
`∑ k, raw k * (y k - q k) < 0` (and in fact `≤ -(∑ k, raw k ^ 2)`). -/
private theorem exists_closest_point_separator {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {q : Fin 4 → ℝ} (hqNot : q ∉ K) :
    ∃ raw : Fin 4 → ℝ, raw ≠ 0 ∧
      ∀ y ∈ K, (∑ k : Fin 4, raw k * (y k - q k)) ≤ 0 := by
  let distSq : (Fin 4 → ℝ) → ℝ := fun z => ∑ k : Fin 4, (z k - q k) ^ 2
  have hCont : Continuous distSq :=
    continuous_finsetSum Finset.univ fun k _ =>
      ((continuous_apply k).sub continuous_const).pow 2
  obtain ⟨zStar, hzStarMem, hzStarMin⟩ :=
    hcomp.exists_isMinOn hne hCont.continuousOn
  let raw : Fin 4 → ℝ := q - zStar
  have hRawNe : raw ≠ 0 := by
    intro hZero
    have hEq : q = zStar := sub_eq_zero.mp hZero
    rw [hEq] at hqNot
    exact hqNot hzStarMem
  have hRawSqPos : 0 < ∑ k : Fin 4, raw k ^ 2 := by
    by_contra hle
    have hZero : (∑ k : Fin 4, raw k ^ 2) = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun k _ => sq_nonneg _)
    apply hRawNe
    ext k
    have hFour : raw 0 ^ 2 + raw 1 ^ 2 + raw 2 ^ 2 + raw 3 ^ 2 = 0 := by
      simpa [Fin.sum_univ_four] using hZero
    have hkLe : raw k ^ 2 ≤ 0 := by
      fin_cases k <;> dsimp <;>
        linarith [sq_nonneg (raw 0), sq_nonneg (raw 1), sq_nonneg (raw 2), sq_nonneg (raw 3)]
    exact sq_eq_zero_iff.mp (le_antisymm hkLe (sq_nonneg _))
  have hVar : ∀ y ∈ K, (∑ k : Fin 4, raw k * (y k - zStar k)) ≤ 0 := by
    intro y hyMem
    by_contra hPosNot
    have hPos : 0 < ∑ k : Fin 4, raw k * (y k - zStar k) := not_le.mp hPosNot
    let num : ℝ := ∑ k : Fin 4, raw k * (y k - zStar k)
    let den : ℝ := ∑ k : Fin 4, (y k - zStar k) ^ 2
    have hDenNonneg : 0 ≤ den := Finset.sum_nonneg fun _ _ => sq_nonneg _
    let step : ℝ := min 1 (num / (den + 1))
    have hStepPos : 0 < step := lt_min one_pos (div_pos hPos (by linarith))
    have hStepLe : step ≤ 1 := min_le_left _ _
    have hStepBound : step * (den + 1) ≤ num :=
      (le_div_iff₀ (by linarith)).mp (min_le_right 1 (num / (den + 1)))
    let zStep : Fin 4 → ℝ := (1 - step) • zStar + step • y
    have hzStepMem : zStep ∈ K :=
      hconv hzStarMem hyMem (sub_nonneg.mpr hStepLe) (le_of_lt hStepPos)
        (sub_add_cancel 1 step)
    have hMinLe : distSq zStar ≤ distSq zStep := isMinOn_iff.mp hzStarMin zStep hzStepMem
    have hQuad : distSq zStep - distSq zStar = -2 * step * num + step ^ 2 * den := by
      dsimp [distSq, zStep, num, den, raw]
      simp only [Fin.sum_univ_four]
      ring
    have hStepDen : step * den < num := by
      calc step * den < step * (den + 1) := by nlinarith
        _ ≤ num := hStepBound
    nlinarith
  refine ⟨raw, hRawNe, fun y hyMem => ?_⟩
  have hDecomp : (∑ k : Fin 4, raw k * (y k - q k)) =
      (∑ k : Fin 4, raw k * (y k - zStar k)) - ∑ k : Fin 4, raw k ^ 2 := by
    dsimp [raw]
    simp only [Fin.sum_univ_four]
    ring
  linarith [hVar y hyMem]

/-- **Width-One Blocking Polar Outer Normal Theorem**:
Whenever `d` fails to illuminate `c ∈ K` for a compact convex body `K ⊆ ℝ^4` with nonempty
interior, there exist a difference-body polar vector `u ∈ DiffPolar K` and a width witness
`yMin ∈ K` such that:
1. `u` is a supporting outer normal of `K` at `c` (`∀ y ∈ K, ∑ k, u k * y k ≤ ∑ k, u k * c k`),
2. `u` blocks `d` (`0 ≤ ∑ k, u k * d k`), and
3. `K` has exact directional width `1` along `u` attained between `c` and `yMin`
   (`∑ k, u k * (c k - yMin k) = 1`). -/
theorem exists_blocking_diffPolar_of_not_illuminates {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    {c d : Fin 4 → ℝ} (hcMem : c ∈ K) (hNotIllum : ¬ Illuminates K d c) :
    ∃ u ∈ DiffPolar K, ∃ yMin ∈ K,
      (∀ y ∈ K, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c k) ∧
      0 ≤ (∑ k : Fin 4, u k * d k) ∧
      (∑ k : Fin 4, u k * (c k - yMin k)) = 1 := by
  open Filter Topology in
  let stepSeq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hStepPos : ∀ n : ℕ, 0 < stepSeq n := fun n => by
    dsimp [stepSeq]; positivity
  have hExtSeq : ∀ n : ℕ,
      ∃ q : Fin 4 → ℝ, ‖q - (c + (stepSeq n) • d)‖ < (stepSeq n) ^ 2 ∧ q ∉ K := by
    intro n
    have hNotInt : c + (stepSeq n) • d ∉ interior K := fun hInt =>
      hNotIllum ⟨stepSeq n, hStepPos n, hInt⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hNotInt
    push Not at hNotInt
    obtain ⟨q, hqBall, hqNotK⟩ :=
      Set.not_subset.mp (hNotInt ((stepSeq n) ^ 2) (sq_pos_of_pos (hStepPos n)))
    rw [Metric.mem_ball, dist_eq_norm] at hqBall
    exact ⟨q, hqBall, hqNotK⟩
  choose qSeq hqDist hqNotK using hExtSeq
  have hSepSeq : ∀ n : ℕ, ∃ raw : Fin 4 → ℝ, raw ≠ 0 ∧
      ∀ y ∈ K, (∑ k : Fin 4, raw k * (y k - qSeq n k)) ≤ 0 :=
    fun n => exists_closest_point_separator hcomp hconv ⟨c, hcMem⟩ (hqNotK n)
  choose rawSeq hRawNe hRawSep using hSepSeq
  have hRawNormPos : ∀ n : ℕ, 0 < ‖rawSeq n‖ := fun n => norm_pos_iff.mpr (hRawNe n)
  let unitSeq : ℕ → (Fin 4 → ℝ) := fun n => (‖rawSeq n‖⁻¹) • rawSeq n
  have hUnitSphere : ∀ n : ℕ, unitSeq n ∈ Metric.sphere (0 : Fin 4 → ℝ) 1 := by
    intro n
    rw [mem_sphere_zero_iff_norm]
    dsimp [unitSeq]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hRawNormPos n)),
      inv_mul_cancel₀ (ne_of_gt (hRawNormPos n))]
  have hUnitSep : ∀ (n : ℕ), ∀ y ∈ K,
      (∑ k : Fin 4, unitSeq n k * (y k - qSeq n k)) ≤ 0 := by
    intro n y hyMem
    have hBase := hRawSep n y hyMem
    have hInvNonneg : 0 ≤ ‖rawSeq n‖⁻¹ := le_of_lt (inv_pos.mpr (hRawNormPos n))
    have hScale : (∑ k : Fin 4, unitSeq n k * (y k - qSeq n k)) =
        ‖rawSeq n‖⁻¹ * ∑ k : Fin 4, rawSeq n k * (y k - qSeq n k) := by
      dsimp [unitSeq]
      simp only [Fin.sum_univ_four]
      ring
    rw [hScale]
    exact mul_nonpos_of_nonneg_of_nonpos hInvNonneg hBase
  obtain ⟨νStar, hνSphere, φ, hφMono, hφTend⟩ :=
    (isCompact_sphere (0 : Fin 4 → ℝ) 1).tendsto_subseq hUnitSphere
  have hνNorm : ‖νStar‖ = 1 := mem_sphere_zero_iff_norm.mp hνSphere
  have hνNeZero : νStar ≠ 0 := by
    intro hZero; rw [hZero, norm_zero] at hνNorm; norm_num at hνNorm
  have hStepTendZero : Tendsto (fun m : ℕ => stepSeq (φ m)) atTop (𝓝 0) := by
    have hNat : Tendsto (fun m : ℕ => ((φ m : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφMono.tendsto_atTop).atTop_add tendsto_const_nhds
    exact (tendsto_inv_atTop_zero.comp hNat).congr fun _ => by simp [stepSeq, one_div]
  have hqSubTendZero : ∀ k : Fin 4,
      Tendsto (fun m : ℕ => qSeq (φ m) k - c k) atTop (𝓝 0) := by
    intro k
    have hBound : ∀ m : ℕ, |qSeq (φ m) k - c k| ≤
        stepSeq (φ m) * ‖d‖ + (stepSeq (φ m)) ^ 2 := by
      intro m
      have hSplit : qSeq (φ m) - c =
          (stepSeq (φ m)) • d + (qSeq (φ m) - (c + (stepSeq (φ m)) • d)) := by
        ext r; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; ring
      calc |qSeq (φ m) k - c k|
          = ‖(qSeq (φ m) - c) k‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖qSeq (φ m) - c‖ := norm_le_pi_norm (qSeq (φ m) - c) k
        _ ≤ ‖(stepSeq (φ m)) • d‖ + ‖qSeq (φ m) - (c + (stepSeq (φ m)) • d)‖ := by
            rw [hSplit]; exact norm_add_le _ _
        _ ≤ stepSeq (φ m) * ‖d‖ + (stepSeq (φ m)) ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hStepPos (φ m))]
            linarith [hqDist (φ m)]
    have hUpperZero : Tendsto (fun m : ℕ => stepSeq (φ m) * ‖d‖ + (stepSeq (φ m)) ^ 2)
        atTop (𝓝 0) := by
      have hFirst : Tendsto (fun m : ℕ => stepSeq (φ m) * ‖d‖) atTop (𝓝 (0 * ‖d‖)) :=
        hStepTendZero.mul tendsto_const_nhds
      have hSecond : Tendsto (fun m : ℕ => (stepSeq (φ m)) ^ 2) atTop (𝓝 (0 ^ 2)) :=
        hStepTendZero.pow 2
      simpa using hFirst.add hSecond
    have hAbsZero : Tendsto (fun m : ℕ => |qSeq (φ m) k - c k|) atTop (𝓝 0) :=
      squeeze_zero (fun _ => abs_nonneg _) hBound hUpperZero
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hAbsZero)
  have hνCoordTend : ∀ k : Fin 4,
      Tendsto (fun m : ℕ => unitSeq (φ m) k) atTop (𝓝 (νStar k)) :=
    fun k => ((continuous_apply k).tendsto νStar).comp hφTend
  have hνSupport : ∀ y ∈ K, (∑ k : Fin 4, νStar k * y k) ≤ ∑ k : Fin 4, νStar k * c k := by
    intro y hyMem
    have hqCoordTend : ∀ k : Fin 4, Tendsto (fun m : ℕ => qSeq (φ m) k) atTop (𝓝 (c k)) := by
      intro k
      have hAdd := (hqSubTendZero k).add (tendsto_const_nhds (x := c k))
      simpa using hAdd
    have hDiffLim : Tendsto
        (fun m : ℕ => ∑ k : Fin 4, unitSeq (φ m) k * (y k - qSeq (φ m) k))
        atTop (𝓝 (∑ k : Fin 4, νStar k * (y k - c k))) := by
      refine tendsto_finsetSum Finset.univ fun k _ => ?_
      exact (hνCoordTend k).mul (tendsto_const_nhds.sub (hqCoordTend k))
    have hLeZero : (∑ k : Fin 4, νStar k * (y k - c k)) ≤ 0 :=
      le_of_tendsto_of_tendsto hDiffLim tendsto_const_nhds
        (Filter.Eventually.of_forall fun m => hUnitSep (φ m) y hyMem)
    have hSub : (∑ k : Fin 4, νStar k * (y k - c k)) =
        (∑ k : Fin 4, νStar k * y k) - ∑ k : Fin 4, νStar k * c k := by
      simp only [Fin.sum_univ_four]; ring
    linarith
  have hνDir : 0 ≤ ∑ k : Fin 4, νStar k * d k := by
    let errSeq : ℕ → (Fin 4 → ℝ) := fun m =>
      (stepSeq (φ m))⁻¹ • (qSeq (φ m) - (c + (stepSeq (φ m)) • d))
    have hErrTendZero : ∀ k : Fin 4, Tendsto (fun m : ℕ => errSeq m k) atTop (𝓝 0) := by
      intro k
      have hBound : ∀ m : ℕ, |errSeq m k| ≤ stepSeq (φ m) := by
        intro m
        have hPos := hStepPos (φ m)
        calc |errSeq m k|
            = ‖(errSeq m) k‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖errSeq m‖ := norm_le_pi_norm (errSeq m) k
          _ = (stepSeq (φ m))⁻¹ * ‖qSeq (φ m) - (c + (stepSeq (φ m)) • d)‖ := by
              dsimp [errSeq]
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hPos)]
          _ ≤ (stepSeq (φ m))⁻¹ * (stepSeq (φ m)) ^ 2 := by
              exact mul_le_mul_of_nonneg_left (le_of_lt (hqDist (φ m)))
                (le_of_lt (inv_pos.mpr hPos))
          _ = stepSeq (φ m) := by
              field_simp [ne_of_gt hPos]
      have hAbsZero : Tendsto (fun m : ℕ => |errSeq m k|) atTop (𝓝 0) :=
        squeeze_zero (fun _ => abs_nonneg _) hBound hStepTendZero
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hAbsZero)
    have hNonnegSeq : ∀ m : ℕ,
        0 ≤ ∑ k : Fin 4, unitSeq (φ m) k * (d k + errSeq m k) := by
      intro m
      have hAtC := hUnitSep (φ m) c hcMem
      have hPos := hStepPos (φ m)
      have hId : (∑ k : Fin 4, unitSeq (φ m) k * (d k + errSeq m k)) =
          -(stepSeq (φ m))⁻¹ * ∑ k : Fin 4, unitSeq (φ m) k * (c k - qSeq (φ m) k) := by
        dsimp [errSeq]
        simp only [Fin.sum_univ_four]
        field_simp [ne_of_gt hPos]
        ring
      rw [hId]
      have hNegNonneg : 0 ≤ -∑ k : Fin 4, unitSeq (φ m) k * (c k - qSeq (φ m) k) := by linarith
      have hProd : 0 ≤ (stepSeq (φ m))⁻¹ *
          (-∑ k : Fin 4, unitSeq (φ m) k * (c k - qSeq (φ m) k)) :=
        mul_nonneg (le_of_lt (inv_pos.mpr hPos)) hNegNonneg
      linarith
    have hDirLim : Tendsto
        (fun m : ℕ => ∑ k : Fin 4, unitSeq (φ m) k * (d k + errSeq m k))
        atTop (𝓝 (∑ k : Fin 4, νStar k * (d k + 0))) := by
      refine tendsto_finsetSum Finset.univ fun k _ => ?_
      exact (hνCoordTend k).mul (tendsto_const_nhds.add (hErrTendZero k))
    have hGe := le_of_tendsto_of_tendsto tendsto_const_nhds hDirLim
      (Filter.Eventually.of_forall hNonnegSeq)
    simpa using hGe
  -- Normalize `νStar` by the attained maximum directional width `widthVal > 0` on `K`.
  let projFun : (Fin 4 → ℝ) → ℝ := fun y => ∑ k : Fin 4, νStar k * (c k - y k)
  have hProjCont : Continuous projFun :=
    continuous_finsetSum Finset.univ fun k _ =>
      continuous_const.mul (continuous_const.sub (continuous_apply k))
  obtain ⟨yMin, hyMinMem, hyMinMax⟩ :=
    hcomp.exists_isMaxOn ⟨c, hcMem⟩ hProjCont.continuousOn
  let widthVal : ℝ := projFun yMin
  have hWidthPos : 0 < widthVal := by
    obtain ⟨oInt, hoInt⟩ := hint
    obtain ⟨ρ, hρPos, hBall⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hoInt)
    have hStepBall : 0 < ρ / 2 := half_pos hρPos
    have hoPlus : oInt + (ρ / 2) • νStar ∈ K := by
      apply interior_subset (hBall ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hνNorm, mul_one,
        Real.norm_eq_abs, abs_of_pos hStepBall]
      exact half_lt_self hρPos
    have hoMinus : oInt - (ρ / 2) • νStar ∈ K := by
      apply interior_subset (hBall ?_)
      rw [Metric.mem_ball, dist_eq_norm]
      have hDiff : (oInt - (ρ / 2) • νStar) - oInt = -((ρ / 2) • νStar) := by abel
      rw [hDiff, norm_neg, norm_smul, hνNorm, mul_one, Real.norm_eq_abs, abs_of_pos hStepBall]
      exact half_lt_self hρPos
    have hUpperPlus := hνSupport _ hoPlus
    have hMaxMinus : projFun (oInt - (ρ / 2) • νStar) ≤ widthVal :=
      isMaxOn_iff.mp hyMinMax _ hoMinus
    have hνSqPos : 0 < ∑ k : Fin 4, νStar k ^ 2 := by
      by_contra hle
      have hZero : (∑ k : Fin 4, νStar k ^ 2) = 0 :=
        le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      apply hνNeZero
      ext k
      have hFour : νStar 0 ^ 2 + νStar 1 ^ 2 + νStar 2 ^ 2 + νStar 3 ^ 2 = 0 := by
        simpa [Fin.sum_univ_four] using hZero
      have hkLe : νStar k ^ 2 ≤ 0 := by
        fin_cases k <;> dsimp <;>
          linarith [sq_nonneg (νStar 0), sq_nonneg (νStar 1),
            sq_nonneg (νStar 2), sq_nonneg (νStar 3)]
      exact sq_eq_zero_iff.mp (le_antisymm hkLe (sq_nonneg _))
    have hNonnegPlus : 0 ≤ projFun (oInt + (ρ / 2) • νStar) := by
      dsimp [projFun]
      simp only [Fin.sum_univ_four]
      simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hUpperPlus
      linarith
    have hSpan : ρ * (∑ k : Fin 4, νStar k ^ 2) =
        projFun (oInt - (ρ / 2) • νStar) - projFun (oInt + (ρ / 2) • νStar) := by
      dsimp [projFun]
      simp only [Fin.sum_univ_four]
      ring
    have hProdPos : 0 < ρ * (∑ k : Fin 4, νStar k ^ 2) := mul_pos hρPos hνSqPos
    dsimp [widthVal] at hMaxMinus ⊢
    linarith
  let u : Fin 4 → ℝ := fun k => νStar k / widthVal
  have huPolar : u ∈ DiffPolar K := by
    intro x hx y hy
    have hxLe := hνSupport x hx
    have hyLe := hνSupport y hy
    have hxMax : projFun x ≤ widthVal := isMaxOn_iff.mp hyMinMax x hx
    have hyMax : projFun y ≤ widthVal := isMaxOn_iff.mp hyMinMax y hy
    have hUpper : (∑ k : Fin 4, νStar k * (x k - y k)) ≤ widthVal := by
      have hId : (∑ k : Fin 4, νStar k * (x k - y k)) =
          projFun y - ((∑ k : Fin 4, νStar k * c k) - ∑ k : Fin 4, νStar k * x k) := by
        dsimp [projFun]; simp only [Fin.sum_univ_four]; ring
      linarith
    have hLower : -widthVal ≤ ∑ k : Fin 4, νStar k * (x k - y k) := by
      have hId : -(∑ k : Fin 4, νStar k * (x k - y k)) =
          projFun x - ((∑ k : Fin 4, νStar k * c k) - ∑ k : Fin 4, νStar k * y k) := by
        dsimp [projFun]; simp only [Fin.sum_univ_four]; ring
      linarith
    have hDiv : (∑ k : Fin 4, u k * (x k - y k)) =
        (∑ k : Fin 4, νStar k * (x k - y k)) / widthVal := by
      dsimp [u]; simp only [Fin.sum_univ_four]; ring
    rw [hDiv, abs_div, abs_of_pos hWidthPos, div_le_one hWidthPos, abs_le]
    exact ⟨hLower, hUpper⟩
  refine ⟨u, huPolar, yMin, hyMinMem, ?_, ?_, ?_⟩
  · intro y hyMem
    have hSub : (∑ k : Fin 4, u k * y k) - (∑ k : Fin 4, u k * c k) =
        ((∑ k : Fin 4, νStar k * y k) - (∑ k : Fin 4, νStar k * c k)) / widthVal := by
      dsimp [u]; simp only [Fin.sum_univ_four]; ring
    have hNonpos : ((∑ k : Fin 4, νStar k * y k) - (∑ k : Fin 4, νStar k * c k)) / widthVal ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hνSupport y hyMem]) (le_of_lt hWidthPos)
    linarith
  · have hDiv : (∑ k : Fin 4, u k * d k) = (∑ k : Fin 4, νStar k * d k) / widthVal := by
      dsimp [u]; simp only [Fin.sum_univ_four]; ring
    rw [hDiv]
    exact div_nonneg hνDir (le_of_lt hWidthPos)
  · have hDiv : (∑ k : Fin 4, u k * (c k - yMin k)) = widthVal / widthVal := by
      dsimp [u, widthVal, projFun]; simp only [Fin.sum_univ_four]; ring
    rw [hDiv, div_self (ne_of_gt hWidthPos)]

/-- **Pure Finite-Dimensional Polar Certificate for Subcase-2b Free-Tip Evasion**:
Encodes all polar, width-1, outer-normal, and `4 × 4` determinant constraints forced on the four
upper contacts `c : Fin 4 → (Fin 4 → ℝ)` without any topological predicates. -/
def HasSubcaseTwoBPolarCertificate (c : Fin 4 → (Fin 4 → ℝ)) : Prop :=
  (∀ j : Fin 4, c j j = 1) ∧
  (∀ j k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1) ∧
  (∀ i j : Fin 4, i ≠ j → 1 ≤ ∑ k : Fin 4, |c i k - c j k|) ∧
  ∃ (PointPool PolarPool : Set (Fin 4 → ℝ)),
    (∀ x ∈ PointPool, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1) ∧
    (∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool) ∧
    (∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1) ∧
    (∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1) ∧
    (∀ k : Fin 4, stdBasis k ∈ PolarPool) ∧
    (∀ i j : Fin 4, i ≠ j →
      ∃ w ∈ PolarPool, (∑ k : Fin 4, w k * (c i k - c j k)) = 1) ∧
    (∀ (i : Fin 4) (m : Fin 88),
      ∃ u ∈ PolarPool, ∃ yMin ∈ PointPool,
        (∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c i k) ∧
        0 ≤ (∑ k : Fin 4, u k * contactQuarterDir c m k) ∧
        (∑ k : Fin 4, u k * (c i k - yMin k)) = 1)

/-- **Pure Finite-Dimensional Polar Master Reduction for `H_4 ≤ 91`**:
Every compact convex body `KInit ⊆ ℝ^4` with nonempty interior is EITHER covered by `91` smaller
positive homothets, OR produces a 12-parameter contact matrix `c` satisfying
`HasSubcaseTwoBPolarCertificate c` (and simultaneously avoiding the outer-corner contact locus). -/
theorem coveredBySmallerHomothets_ninety_one_pure_polar_reduction {KInit : Set (Fin 4 → ℝ)}
    (hcompInit : IsCompact KInit) (hconvInit : Convex ℝ KInit)
    (hintInit : (interior KInit).Nonempty) :
    CoveredBySmallerHomothets KInit 91 ∨
      ∃ c : Fin 4 → (Fin 4 → ℝ),
        HasSubcaseTwoBPolarCertificate c ∧
        (∀ i : Fin 4, ∃ k : Fin 4, k ≠ i ∧ (1 / 4 : ℝ) ≤ c i k ∧ c i k ≤ 3 / 4) := by
  rcases coveredBySmallerHomothets_ninety_one_master_reduction hcompInit hconvInit hintInit with
    hCovered | ⟨T, hcomp, hconv, hint, hcube, hMaxDet, hLower, a, c, ε, ha, hcProps, hPairs, hNoFree⟩
  · exact Or.inl hCovered
  · right
    have hcMem : ∀ j : Fin 4, c j ∈ (T '' KInit) := fun j => (hcProps j).1
    have hcTop : ∀ j : Fin 4, c j j = 1 := fun j => (hcProps j).2.1
    have hcRel : ∀ j k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1 := fun j k hkj =>
      (hcProps j).2.2.1 k hkj
    have hcUniq : ∀ j : Fin 4, ∀ y ∈ (T '' KInit), y j = 1 → y = c j :=
      fun j => (hcProps j).2.2.2.1
    have haEq : ∀ k : Fin 4, a k = c k - stdBasis k :=
      chord_basepoint_eq_contact_sub_stdBasis hcube ha hcUniq
    have hcSubMem : ∀ k : Fin 4, c k - stdBasis k ∈ (T '' KInit) := by
      intro k; rw [← haEq k]; exact (ha k).1
    refine ⟨c, ⟨hcTop, hcRel, fun i j hij => (hPairs i j hij).2,
      T '' KInit, DiffPolar (T '' KInit), hcube, fun k => ⟨hcMem k, hcSubMem k⟩,
      fun w hw x hx y hy => hw x hx y hy, hMaxDet,
      fun k => stdBasis_mem_diffPolar_of_unitCube hcube k,
      fun i j hij => (hPairs i j hij).1, fun i m => ?_⟩, fun i => ?_⟩
    · have hNotIllum : ¬ Illuminates (T '' KInit) (contactQuarterDir c m) (c i) := by
        rw [← nominalQuarterBoxDir_eq_contactQuarterDir haEq m]
        exact hNoFree i m
      exact exists_blocking_diffPolar_of_not_illuminates hcomp hconv hint (hcMem i) hNotIllum
    · by_contra hAllOuter
      push Not at hAllOuter
      have hOuter : ∀ k : Fin 4, k ≠ i → c i k < 1 / 4 ∨ 3 / 4 < c i k := by
        intro k hki
        by_cases hLt : c i k < 1 / 4
        · exact Or.inl hLt
        · exact Or.inr (hAllOuter k hki (not_lt.mp hLt))
      let flag : Fin 4 → Bool := fun k => decide ((1 / 2 : ℝ) ≤ c i k)
      have hIllum : Illuminates (T '' KInit) (nominalQuarterBoxDir a (cornerMaskOfFlags flag))
          (c i) := by
        rw [nominalQuarterBoxDir_eq_contactQuarterDir haEq]
        exact illuminates_of_outer_corner_contact hconv hcMem hcSubMem hcTop hcRel hOuter
      exact hNoFree i (cornerMaskOfFlags flag) hIllum


/-! ## Section 4: Unconditional `H_4 ≤ 91` on a 12-Dimensional Open Midpoint Hypercube -/

private def detThreeCols (colP colQ colR : Fin 4) (rowA rowB rowC : Fin 4 → ℝ) : ℝ :=
  rowA colP * rowB colQ * rowC colR +
  rowA colQ * rowB colR * rowC colP +
  rowA colR * rowB colP * rowC colQ -
  rowA colP * rowB colR * rowC colQ -
  rowA colQ * rowB colP * rowC colR -
  rowA colR * rowB colQ * rowC colP

private theorem det_four_rows_eq (rowA rowB rowC rowD : Fin 4 → ℝ) :
    (Matrix.of ![rowA, rowB, rowC, rowD]).det =
      -rowD 0 * detThreeCols 1 2 3 rowA rowB rowC +
       rowD 1 * detThreeCols 0 2 3 rowA rowB rowC -
       rowD 2 * detThreeCols 0 1 3 rowA rowB rowC +
       rowD 3 * detThreeCols 0 1 2 rowA rowB rowC := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.submatrix_apply, Fin.succAbove_zero,
    Matrix.det_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  dsimp [Fin.succAbove, detThreeCols]
  norm_num
  ring

private lemma abs_triple_mul_sub_le {xA xB xC yA yB yC δ : ℝ}
    (hxB : |xB| ≤ 1) (hxC : |xC| ≤ 1) (hyA : |yA| ≤ 1) (hyB : |yB| ≤ 1)
    (hdA : |xA - yA| ≤ δ) (hdB : |xB - yB| ≤ δ) (hdC : |xC - yC| ≤ δ) :
    |xA * xB * xC - yA * yB * yC| ≤ 3 * δ := by
  have hDecomp : xA * xB * xC - yA * yB * yC =
      (xA - yA) * xB * xC + yA * (xB - yB) * xC + yA * yB * (xC - yC) := by ring
  rw [hDecomp]
  have hFirst : |(xA - yA) * xB * xC| ≤ δ := by
    rw [abs_mul, abs_mul]
    have hProd : |xA - yA| * |xB| ≤ δ * 1 :=
      mul_le_mul hdA hxB (abs_nonneg _) (le_trans (abs_nonneg _) hdA)
    have hProdTwo : (|xA - yA| * |xB|) * |xC| ≤ (δ * 1) * 1 :=
      mul_le_mul hProd hxC (abs_nonneg _) (by linarith [abs_nonneg (xA - yA)])
    linarith
  have hSecond : |yA * (xB - yB) * xC| ≤ δ := by
    rw [abs_mul, abs_mul]
    have hProd : |yA| * |xB - yB| ≤ 1 * δ :=
      mul_le_mul hyA hdB (abs_nonneg _) zero_le_one
    have hProdTwo : (|yA| * |xB - yB|) * |xC| ≤ (1 * δ) * 1 :=
      mul_le_mul hProd hxC (abs_nonneg _) (by linarith [abs_nonneg (xB - yB)])
    linarith
  have hThird : |yA * yB * (xC - yC)| ≤ δ := by
    rw [abs_mul, abs_mul]
    have hProd : |yA| * |yB| ≤ 1 * 1 :=
      mul_le_mul hyA hyB (abs_nonneg _) zero_le_one
    have hProdTwo : (|yA| * |yB|) * |xC - yC| ≤ (1 * 1) * δ :=
      mul_le_mul hProd hdC (abs_nonneg _) (by norm_num)
    linarith
  calc |(xA - yA) * xB * xC + yA * (xB - yB) * xC + yA * yB * (xC - yC)|
      ≤ |(xA - yA) * xB * xC + yA * (xB - yB) * xC| + |yA * yB * (xC - yC)| := abs_add_le _ _
    _ ≤ |(xA - yA) * xB * xC| + |yA * (xB - yB) * xC| + |yA * yB * (xC - yC)| := by
        linarith [abs_add_le ((xA - yA) * xB * xC) (yA * (xB - yB) * xC)]
    _ ≤ 3 * δ := by linarith

private lemma abs_detThreeCols_sub_le (colP colQ colR : Fin 4)
    {rowA rowB rowC refA refB refC : Fin 4 → ℝ} {δ : ℝ}
    (hRowB : ∀ k, |rowB k| ≤ 1) (hRowC : ∀ k, |rowC k| ≤ 1)
    (hRefA : ∀ k, |refA k| ≤ 1) (hRefB : ∀ k, |refB k| ≤ 1)
    (hdA : ∀ k, |rowA k - refA k| ≤ δ) (hdB : ∀ k, |rowB k - refB k| ≤ δ)
    (hdC : ∀ k, |rowC k - refC k| ≤ δ) :
    |detThreeCols colP colQ colR rowA rowB rowC -
      detThreeCols colP colQ colR refA refB refC| ≤ 18 * δ := by
  have hTermFirst := abs_triple_mul_sub_le (hRowB colQ) (hRowC colR) (hRefA colP) (hRefB colQ)
    (hdA colP) (hdB colQ) (hdC colR)
  have hTermSecond := abs_triple_mul_sub_le (hRowB colR) (hRowC colP) (hRefA colQ) (hRefB colR)
    (hdA colQ) (hdB colR) (hdC colP)
  have hTermThird := abs_triple_mul_sub_le (hRowB colP) (hRowC colQ) (hRefA colR) (hRefB colP)
    (hdA colR) (hdB colP) (hdC colQ)
  have hTermFourth := abs_triple_mul_sub_le (hRowB colR) (hRowC colQ) (hRefA colP) (hRefB colR)
    (hdA colP) (hdB colR) (hdC colQ)
  have hTermFifth := abs_triple_mul_sub_le (hRowB colP) (hRowC colR) (hRefA colQ) (hRefB colP)
    (hdA colQ) (hdB colP) (hdC colR)
  have hTermSixth := abs_triple_mul_sub_le (hRowB colQ) (hRowC colP) (hRefA colR) (hRefB colQ)
    (hdA colR) (hdB colQ) (hdC colP)
  have hSplit : detThreeCols colP colQ colR rowA rowB rowC -
      detThreeCols colP colQ colR refA refB refC =
      ((rowA colP * rowB colQ * rowC colR - refA colP * refB colQ * refC colR) +
       (rowA colQ * rowB colR * rowC colP - refA colQ * refB colR * refC colP) +
       (rowA colR * rowB colP * rowC colQ - refA colR * refB colP * refC colQ)) -
      ((rowA colP * rowB colR * rowC colQ - refA colP * refB colR * refC colQ) +
       (rowA colQ * rowB colP * rowC colR - refA colQ * refB colP * refC colR) +
       (rowA colR * rowB colQ * rowC colP - refA colR * refB colQ * refC colP)) := by
    dsimp [detThreeCols]; ring
  rw [hSplit]
  have hPosPart :
      |(rowA colP * rowB colQ * rowC colR - refA colP * refB colQ * refC colR) +
       (rowA colQ * rowB colR * rowC colP - refA colQ * refB colR * refC colP) +
       (rowA colR * rowB colP * rowC colQ - refA colR * refB colP * refC colQ)| ≤ 9 * δ := by
    calc _ ≤ |(rowA colP * rowB colQ * rowC colR - refA colP * refB colQ * refC colR) +
              (rowA colQ * rowB colR * rowC colP - refA colQ * refB colR * refC colP)| +
             |rowA colR * rowB colP * rowC colQ - refA colR * refB colP * refC colQ| := abs_add_le _ _
      _ ≤ 9 * δ := by
          linarith [abs_add_le
            (rowA colP * rowB colQ * rowC colR - refA colP * refB colQ * refC colR)
            (rowA colQ * rowB colR * rowC colP - refA colQ * refB colR * refC colP)]
  have hNegPart :
      |(rowA colP * rowB colR * rowC colQ - refA colP * refB colR * refC colQ) +
       (rowA colQ * rowB colP * rowC colR - refA colQ * refB colP * refC colR) +
       (rowA colR * rowB colQ * rowC colP - refA colR * refB colQ * refC colP)| ≤ 9 * δ := by
    calc _ ≤ |(rowA colP * rowB colR * rowC colQ - refA colP * refB colR * refC colQ) +
              (rowA colQ * rowB colP * rowC colR - refA colQ * refB colP * refC colR)| +
             |rowA colR * rowB colQ * rowC colP - refA colR * refB colQ * refC colP| := abs_add_le _ _
      _ ≤ 9 * δ := by
          linarith [abs_add_le
            (rowA colP * rowB colR * rowC colQ - refA colP * refB colR * refC colQ)
            (rowA colQ * rowB colP * rowC colR - refA colQ * refB colP * refC colR)]
  calc _ ≤ _ + _ := abs_sub _ _
    _ ≤ 18 * δ := by linarith

/-- Perturbing three `[-1, 1]^4` rows of a `4 × 4` matrix by at most `δ` per entry while holding
a fourth `[-1, 1]^4` row fixed changes the determinant by at most `72 * δ`. -/
private theorem abs_det_four_threeRow_perturbation
    {rowA rowB rowC refA refB refC rowD : Fin 4 → ℝ} {δ : ℝ} (_hδNonneg : 0 ≤ δ)
    (hRowB : ∀ k, |rowB k| ≤ 1) (hRowC : ∀ k, |rowC k| ≤ 1)
    (hRefA : ∀ k, |refA k| ≤ 1) (hRefB : ∀ k, |refB k| ≤ 1)
    (hRowD : ∀ k, |rowD k| ≤ 1)
    (hdA : ∀ k, |rowA k - refA k| ≤ δ) (hdB : ∀ k, |rowB k - refB k| ≤ δ)
    (hdC : ∀ k, |rowC k - refC k| ≤ δ) :
    |(Matrix.of ![rowA, rowB, rowC, rowD]).det -
      (Matrix.of ![refA, refB, refC, rowD]).det| ≤ 72 * δ := by
  rw [det_four_rows_eq rowA rowB rowC rowD, det_four_rows_eq refA refB refC rowD]
  have hCofZero := abs_detThreeCols_sub_le 1 2 3 hRowB hRowC hRefA hRefB hdA hdB hdC
  have hCofOne := abs_detThreeCols_sub_le 0 2 3 hRowB hRowC hRefA hRefB hdA hdB hdC
  have hCofTwo := abs_detThreeCols_sub_le 0 1 3 hRowB hRowC hRefA hRefB hdA hdB hdC
  have hCofThree := abs_detThreeCols_sub_le 0 1 2 hRowB hRowC hRefA hRefB hdA hdB hdC
  have hMulZero : |rowD 0 * (detThreeCols 1 2 3 rowA rowB rowC -
      detThreeCols 1 2 3 refA refB refC)| ≤ 18 * δ := by
    rw [abs_mul]; nlinarith [hRowD 0, abs_nonneg (rowD 0)]
  have hMulOne : |rowD 1 * (detThreeCols 0 2 3 rowA rowB rowC -
      detThreeCols 0 2 3 refA refB refC)| ≤ 18 * δ := by
    rw [abs_mul]; nlinarith [hRowD 1, abs_nonneg (rowD 1)]
  have hMulTwo : |rowD 2 * (detThreeCols 0 1 3 rowA rowB rowC -
      detThreeCols 0 1 3 refA refB refC)| ≤ 18 * δ := by
    rw [abs_mul]; nlinarith [hRowD 2, abs_nonneg (rowD 2)]
  have hMulThree : |rowD 3 * (detThreeCols 0 1 2 rowA rowB rowC -
      detThreeCols 0 1 2 refA refB refC)| ≤ 18 * δ := by
    rw [abs_mul]; nlinarith [hRowD 3, abs_nonneg (rowD 3)]
  have hArrange :
      (-rowD 0 * detThreeCols 1 2 3 rowA rowB rowC +
        rowD 1 * detThreeCols 0 2 3 rowA rowB rowC -
        rowD 2 * detThreeCols 0 1 3 rowA rowB rowC +
        rowD 3 * detThreeCols 0 1 2 rowA rowB rowC) -
      (-rowD 0 * detThreeCols 1 2 3 refA refB refC +
        rowD 1 * detThreeCols 0 2 3 refA refB refC -
        rowD 2 * detThreeCols 0 1 3 refA refB refC +
        rowD 3 * detThreeCols 0 1 2 refA refB refC) =
      (-(rowD 0 * (detThreeCols 1 2 3 rowA rowB rowC - detThreeCols 1 2 3 refA refB refC)) +
        rowD 1 * (detThreeCols 0 2 3 rowA rowB rowC - detThreeCols 0 2 3 refA refB refC)) +
      (-(rowD 2 * (detThreeCols 0 1 3 rowA rowB rowC - detThreeCols 0 1 3 refA refB refC)) +
        rowD 3 * (detThreeCols 0 1 2 rowA rowB rowC - detThreeCols 0 1 2 refA refB refC)) := by
    ring
  rw [hArrange]
  have hPartFirst := abs_add_le
    (-(rowD 0 * (detThreeCols 1 2 3 rowA rowB rowC - detThreeCols 1 2 3 refA refB refC)))
    (rowD 1 * (detThreeCols 0 2 3 rowA rowB rowC - detThreeCols 0 2 3 refA refB refC))
  have hPartSecond := abs_add_le
    (-(rowD 2 * (detThreeCols 0 1 3 rowA rowB rowC - detThreeCols 0 1 3 refA refB refC)))
    (rowD 3 * (detThreeCols 0 1 2 rowA rowB rowC - detThreeCols 0 1 2 refA refB refC))
  rw [abs_neg] at hPartFirst hPartSecond
  calc _ ≤ _ + _ := abs_add_le _ _
    _ ≤ 72 * δ := by linarith

private lemma polar_coord_abs_le_one {PointPool PolarPool : Set (Fin 4 → ℝ)}
    {c : Fin 4 → (Fin 4 → ℝ)}
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    {w : Fin 4 → ℝ} (hw : w ∈ PolarPool) (r : Fin 4) :
    |w r| ≤ 1 := by
  have hPair := hPolar w hw (c r) (hChords r).1 (c r - stdBasis r) (hChords r).2
  have hSimp : (∑ k : Fin 4, w k * (c r k - (c r - stdBasis r) k)) = w r := by
    fin_cases r <;> simp [stdBasis]
  rwa [hSimp] at hPair

private lemma polar_pair_diag_near_one {c : Fin 4 → (Fin 4 → ℝ)} {eps : ℝ}
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcMid : ∀ j k : Fin 4, k ≠ j → |c j k - 1 / 2| ≤ eps)
    {i j : Fin 4} (hij : i ≠ j)
    {w : Fin 4 → ℝ} (hwAbs : ∀ r : Fin 4, |w r| ≤ 1)
    (hwPair : (∑ k : Fin 4, w k * (c i k - c j k)) = 1) :
    1 - 12 * eps ≤ w i ∧ w j ≤ -1 + 12 * eps := by
  have hTermBound : ∀ k : Fin 4,
      w k * (c i k - c j k) ≤
        if k = i then w i / 2 + eps
        else if k = j then -w j / 2 + eps
        else 2 * eps := by
    intro k
    split_ifs with hki hkj
    · subst hki
      rw [hcTop k]
      have hMid := abs_le.mp (hcMid j k hij)
      have hwB := abs_le.mp (hwAbs k)
      have hId : w k * (1 - c j k) = w k / 2 + w k * (1 / 2 - c j k) := by ring
      rw [hId]
      have hErr : |w k * (1 / 2 - c j k)| ≤ 1 * eps := by
        rw [abs_mul]
        exact mul_le_mul (hwAbs k) (by rw [abs_sub_comm]; exact hcMid j k hij)
          (abs_nonneg _) zero_le_one
      linarith [(abs_le.mp hErr).2]
    · subst hkj
      rw [hcTop k]
      have hwB := abs_le.mp (hwAbs k)
      have hId : w k * (c i k - 1) = -w k / 2 + w k * (c i k - 1 / 2) := by ring
      rw [hId]
      have hErr : |w k * (c i k - 1 / 2)| ≤ 1 * eps := by
        rw [abs_mul]
        exact mul_le_mul (hwAbs k) (hcMid i k hij.symm) (abs_nonneg _) zero_le_one
      linarith [(abs_le.mp hErr).2]
    · have hDiff : |c i k - c j k| ≤ 2 * eps := by
        have hFirst := hcMid i k hki
        have hSecond := hcMid j k hkj
        calc |c i k - c j k|
            = |(c i k - 1 / 2) - (c j k - 1 / 2)| := by ring_nf
          _ ≤ |c i k - 1 / 2| + |c j k - 1 / 2| := abs_sub _ _
          _ ≤ 2 * eps := by linarith
      have hErr : |w k * (c i k - c j k)| ≤ 1 * (2 * eps) := by
        rw [abs_mul]
        exact mul_le_mul (hwAbs k) hDiff (abs_nonneg _) zero_le_one
      linarith [(abs_le.mp hErr).2]
  have hSumLe : (∑ k : Fin 4, w k * (c i k - c j k)) ≤ (w i - w j) / 2 + 6 * eps := by
    have hZero := hTermBound 0
    have hOne := hTermBound 1
    have hTwo := hTermBound 2
    have hThree := hTermBound 3
    rw [Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp at hij hZero hOne hTwo hThree ⊢ <;> linarith
  have hwiUpper : w i ≤ 1 := (abs_le.mp (hwAbs i)).2
  have hwjLower : -1 ≤ w j := (abs_le.mp (hwAbs j)).1
  exact ⟨by linarith, by linarith⟩

private lemma offDiag_lower_of_twoByTwo {aNeg bNeg bPos aOff eps : ℝ}
    (hEpsNonneg : 0 ≤ eps) (hEpsSmall : 12 * eps ≤ 1)
    (haNeg : aNeg ≤ -1 + 12 * eps) (hbNeg : bNeg ≤ -1 + 12 * eps)
    (hbPos : 1 - 12 * eps ≤ bPos ∧ bPos ≤ 1)
    (haOff : |aOff| ≤ 1)
    (hDet : |aNeg * bNeg - aOff * bPos| ≤ 1) :
    -36 * eps ≤ aOff := by
  have hProdGe : 1 - 24 * eps ≤ aNeg * bNeg := by
    have hSq : (1 - 12 * eps) * (1 - 12 * eps) ≤ (-aNeg) * (-bNeg) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  have hDetUpper : aNeg * bNeg - aOff * bPos ≤ 1 := (abs_le.mp hDet).2
  have hDiffAbs : |aOff * (1 - bPos)| ≤ 12 * eps := by
    have hSubNonneg : 0 ≤ 1 - bPos := sub_nonneg.mpr hbPos.2
    rw [abs_mul, abs_of_nonneg hSubNonneg]
    have hMul : |aOff| * (1 - bPos) ≤ 1 * (12 * eps) :=
      mul_le_mul haOff (by linarith [hbPos.1]) (by linarith [hbPos.2]) zero_le_one
    linarith
  have hDiffLe := (abs_le.mp hDiffAbs).1
  linarith

/-- Extracted `e_0 - e_j` polar approximations (`j ∈ {1, 2, 3}`) near the midpoint configuration. -/
private theorem midpoint_pair_rows_near_ref
    {c : Fin 4 → (Fin 4 → ℝ)} {eps : ℝ}
    (hEpsNonneg : 0 ≤ eps) (hEpsSmall : 12 * eps ≤ 1)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcMidLe : ∀ j k : Fin 4, k ≠ j → |c j k - 1 / 2| ≤ eps)
    {PointPool PolarPool : Set (Fin 4 → ℝ)}
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    (hPairs : ∀ i j : Fin 4, i ≠ j →
      ∃ w ∈ PolarPool, (∑ k : Fin 4, w k * (c i k - c j k)) = 1) :
    ∃ (wZeroOne wZeroTwo wZeroThree : Fin 4 → ℝ),
      wZeroOne ∈ PolarPool ∧ wZeroTwo ∈ PolarPool ∧ wZeroThree ∈ PolarPool ∧
      (∀ k, |wZeroOne k| ≤ 1) ∧ (∀ k, |wZeroTwo k| ≤ 1) ∧ (∀ k, |wZeroThree k| ≤ 1) ∧
      (∀ k, |wZeroOne k - (stdBasis 0 - stdBasis 1) k| ≤ 36 * eps) ∧
      (∀ k, |wZeroTwo k - (stdBasis 0 - stdBasis 2) k| ≤ 36 * eps) ∧
      (∀ k, |wZeroThree k - (stdBasis 0 - stdBasis 3) k| ≤ 36 * eps) := by
  have hPairChoice : ∀ p : {q : Fin 4 × Fin 4 // q.1 ≠ q.2},
      ∃ w ∈ PolarPool, (∑ k : Fin 4, w k * (c p.1.1 k - c p.1.2 k)) = 1 :=
    fun p => hPairs p.1.1 p.1.2 p.2
  choose wSub hwSubMem hwSubEq using hPairChoice
  let wAt : (i j : Fin 4) → (i ≠ j) → (Fin 4 → ℝ) := fun i j hij => wSub ⟨(i, j), hij⟩
  have hwAtMem : ∀ (i j : Fin 4) (hij : i ≠ j), wAt i j hij ∈ PolarPool :=
    fun i j hij => hwSubMem ⟨(i, j), hij⟩
  have hwAtAbs : ∀ (i j : Fin 4) (hij : i ≠ j) (r : Fin 4), |wAt i j hij r| ≤ 1 :=
    fun i j hij r => polar_coord_abs_le_one hChords hPolar (hwAtMem i j hij) r
  have hwAtDiag : ∀ (i j : Fin 4) (hij : i ≠ j),
      1 - 12 * eps ≤ wAt i j hij i ∧ wAt i j hij j ≤ -1 + 12 * eps :=
    fun i j hij => polar_pair_diag_near_one hcTop hcMidLe hij
      (hwAtAbs i j hij) (hwSubEq ⟨(i, j), hij⟩)
  have hMinorDet : ∀ (vFirst vSecond : Fin 4 → ℝ) (pKeep qKeep : Fin 4),
      vFirst ∈ PolarPool → vSecond ∈ PolarPool →
      |(Matrix.of ![vFirst, vSecond, stdBasis pKeep, stdBasis qKeep]).det| ≤ 1 := by
    intro vFirst vSecond pKeep qKeep hvFirst hvSecond
    refine hMaxDet ![vFirst, vSecond, stdBasis pKeep, stdBasis qKeep] fun idx => ?_
    fin_cases idx
    · exact hvFirst
    · exact hvSecond
    · exact hBasis pKeep
    · exact hBasis qKeep
  let wZeroOne := wAt 0 1 (by decide)
  let wZeroTwo := wAt 0 2 (by decide)
  let wZeroThree := wAt 0 3 (by decide)
  let wOneTwo := wAt 1 2 (by decide)
  let wOneThree := wAt 1 3 (by decide)
  let wTwoOne := wAt 2 1 (by decide)
  let wTwoThree := wAt 2 3 (by decide)
  let wThreeOne := wAt 3 1 (by decide)
  let wThreeTwo := wAt 3 2 (by decide)
  have hwZeroOneTwo : |wZeroOne 2| ≤ 36 * eps := by
    have hDetLo := hMinorDet wZeroOne wOneTwo 0 3 (hwAtMem 0 1 (by decide)) (hwAtMem 1 2 (by decide))
    have hEvalLo : (Matrix.of ![wZeroOne, wOneTwo, stdBasis 0, stdBasis 3]).det =
        wZeroOne 1 * wOneTwo 2 - wZeroOne 2 * wOneTwo 1 := by
      rw [det_four_rows_eq]; dsimp [detThreeCols, stdBasis]; ring
    rw [hEvalLo] at hDetLo
    have hLo := offDiag_lower_of_twoByTwo hEpsNonneg hEpsSmall
      (hwAtDiag 0 1 (by decide)).2 (hwAtDiag 1 2 (by decide)).2
      ⟨(hwAtDiag 1 2 (by decide)).1, (abs_le.mp (hwAtAbs 1 2 (by decide) 1)).2⟩
      (hwAtAbs 0 1 (by decide) 2) hDetLo
    have hDetHi := hMinorDet wZeroOne wZeroTwo 1 3 (hwAtMem 0 1 (by decide)) (hwAtMem 0 2 (by decide))
    have hEvalHi : (Matrix.of ![wZeroOne, wZeroTwo, stdBasis 1, stdBasis 3]).det =
        (-wZeroOne 0) * wZeroTwo 2 - (-wZeroOne 2) * wZeroTwo 0 := by
      rw [det_four_rows_eq]; dsimp [detThreeCols, stdBasis]; ring
    rw [hEvalHi] at hDetHi
    have hHi := offDiag_lower_of_twoByTwo hEpsNonneg hEpsSmall
      (by linarith only [(hwAtDiag 0 1 (by decide)).1]) (hwAtDiag 0 2 (by decide)).2
      ⟨(hwAtDiag 0 2 (by decide)).1, (abs_le.mp (hwAtAbs 0 2 (by decide) 0)).2⟩
      (by rw [abs_neg]; exact hwAtAbs 0 1 (by decide) 2) hDetHi
    rw [abs_le]; dsimp [wZeroOne] at hLo hHi ⊢; exact ⟨by linarith only [hLo], by linarith only [hHi]⟩
  have hwZeroOneThree : |wZeroOne 3| ≤ 36 * eps := by
    have hDetLo := hMinorDet wZeroOne wOneThree 0 2 (hwAtMem 0 1 (by decide)) (hwAtMem 1 3 (by decide))
    have hEvalLo : (Matrix.of ![wZeroOne, wOneThree, stdBasis 0, stdBasis 2]).det =
        -(wZeroOne 1 * wOneThree 3 - wZeroOne 3 * wOneThree 1) := by
      rw [det_four_rows_eq]; dsimp [detThreeCols, stdBasis]; ring
    rw [hEvalLo, abs_neg] at hDetLo
    have hLo := offDiag_lower_of_twoByTwo hEpsNonneg hEpsSmall
      (hwAtDiag 0 1 (by decide)).2 (hwAtDiag 1 3 (by decide)).2
      ⟨(hwAtDiag 1 3 (by decide)).1, (abs_le.mp (hwAtAbs 1 3 (by decide) 1)).2⟩
      (hwAtAbs 0 1 (by decide) 3) hDetLo
    have hDetHi := hMinorDet wZeroOne wZeroThree 1 2 (hwAtMem 0 1 (by decide)) (hwAtMem 0 3 (by decide))
    have hEvalHi : (Matrix.of ![wZeroOne, wZeroThree, stdBasis 1, stdBasis 2]).det =
        -((-wZeroOne 0) * wZeroThree 3 - (-wZeroOne 3) * wZeroThree 0) := by
      rw [det_four_rows_eq]; dsimp [detThreeCols, stdBasis]; ring
    rw [hEvalHi, abs_neg] at hDetHi
    have hHi := offDiag_lower_of_twoByTwo hEpsNonneg hEpsSmall
      (by linarith only [(hwAtDiag 0 1 (by decide)).1]) (hwAtDiag 0 3 (by decide)).2
      ⟨(hwAtDiag 0 3 (by decide)).1, (abs_le.mp (hwAtAbs 0 3 (by decide) 0)).2⟩
      (by rw [abs_neg]; exact hwAtAbs 0 1 (by decide) 3) hDetHi
    rw [abs_le]; dsimp [wZeroOne] at hLo hHi ⊢; exact ⟨by linarith only [hLo], by linarith only [hHi]⟩
  have hwZeroTwoOne : |wZeroTwo 1| ≤ 36 * eps := by
    have hDetLo := hMinorDet wZeroTwo wTwoOne 0 3 (hwAtMem 0 2 (by decide)) (hwAtMem 2 1 (by decide))
    have hEvalLo : (Matrix.of ![wZeroTwo, wTwoOne, stdBasis 0, stdBasis 3]).det =
        -(wZeroTwo 2 * wTwoOne 1 - wZeroTwo 1 * wTwoOne 2) := by
      rw [det_four_rows_eq]; dsimp [detThreeCols, stdBasis]; ring
    rw [hEvalLo, abs_neg] at hDetLo
    have hLo := offDiag_lower_of_twoByTwo hEpsNonneg hEpsSmall
      (hwAtDiag 0 2 (by decide)).2 (hwAtDiag 2 1 (by decide)).2
      ⟨(hwAtDiag 2 1 (by decide)).1, (abs_le.mp (hwAtAbs 2 1 (by decide) 2)).2⟩
      (hwAtAbs 0 2 (by decide) 1) hDetLo
    have hDetHi := hMinorDet wZeroTwo wZeroOne 2 3 (hwAtMem 0 2 (by decide)) (hwAtMem 0 1 (by decide))
    have hEvalHi : (Matrix.of ![wZeroTwo, wZeroOne, stdBasis 2, stdBasis 3]).det =
        -((-wZeroTwo 0) * wZeroOne 1 - (-wZeroTwo 1) * wZeroOne 0) := by
      rw [det_four_rows_eq]; dsimp [detThreeCols, stdBasis]; ring
    rw [hEvalHi, abs_neg] at hDetHi
    have hHi := offDiag_lower_of_twoByTwo hEpsNonneg hEpsSmall
      (by linarith only [(hwAtDiag 0 2 (by decide)).1]) (hwAtDiag 0 1 (by decide)).2
      ⟨(hwAtDiag 0 1 (by decide)).1, (abs_le.mp (hwAtAbs 0 1 (by decide) 0)).2⟩
      (by rw [abs_neg]; exact hwAtAbs 0 2 (by decide) 1) hDetHi
    rw [abs_le]; dsimp [wZeroTwo] at hLo hHi ⊢; exact ⟨by linarith only [hLo], by linarith only [hHi]⟩
  have hwZeroTwoThree : |wZeroTwo 3| ≤ 36 * eps := by
    have hDetLo := hMinorDet wZeroTwo wTwoThree 0 1 (hwAtMem 0 2 (by decide)) (hwAtMem 2 3 (by decide))
    have hEvalLo : (Matrix.of ![wZeroTwo, wTwoThree, stdBasis 0, stdBasis 1]).det =
        wZeroTwo 2 * wTwoThree 3 - wZeroTwo 3 * wTwoThree 2 := by
      rw [det_four_rows_eq]; dsimp [detThreeCols, stdBasis]; ring
    rw [hEvalLo] at hDetLo
    have hLo := offDiag_lower_of_twoByTwo hEpsNonneg hEpsSmall
      (hwAtDiag 0 2 (by decide)).2 (hwAtDiag 2 3 (by decide)).2
      ⟨(hwAtDiag 2 3 (by decide)).1, (abs_le.mp (hwAtAbs 2 3 (by decide) 2)).2⟩
      (hwAtAbs 0 2 (by decide) 3) hDetLo
    have hDetHi := hMinorDet wZeroTwo wZeroThree 1 2 (hwAtMem 0 2 (by decide)) (hwAtMem 0 3 (by decide))
    have hEvalHi : (Matrix.of ![wZeroTwo, wZeroThree, stdBasis 1, stdBasis 2]).det =
        -((-wZeroTwo 0) * wZeroThree 3 - (-wZeroTwo 3) * wZeroThree 0) := by
      rw [det_four_rows_eq]; dsimp [detThreeCols, stdBasis]; ring
    rw [hEvalHi, abs_neg] at hDetHi
    have hHi := offDiag_lower_of_twoByTwo hEpsNonneg hEpsSmall
      (by linarith only [(hwAtDiag 0 2 (by decide)).1]) (hwAtDiag 0 3 (by decide)).2
      ⟨(hwAtDiag 0 3 (by decide)).1, (abs_le.mp (hwAtAbs 0 3 (by decide) 0)).2⟩
      (by rw [abs_neg]; exact hwAtAbs 0 2 (by decide) 3) hDetHi
    rw [abs_le]; dsimp [wZeroTwo] at hLo hHi ⊢; exact ⟨by linarith only [hLo], by linarith only [hHi]⟩
  have hwZeroThreeOne : |wZeroThree 1| ≤ 36 * eps := by
    have hDetLo := hMinorDet wZeroThree wThreeOne 0 2 (hwAtMem 0 3 (by decide)) (hwAtMem 3 1 (by decide))
    have hEvalLo : (Matrix.of ![wZeroThree, wThreeOne, stdBasis 0, stdBasis 2]).det =
        wZeroThree 3 * wThreeOne 1 - wZeroThree 1 * wThreeOne 3 := by
      rw [det_four_rows_eq]; dsimp [detThreeCols, stdBasis]; ring
    rw [hEvalLo] at hDetLo
    have hLo := offDiag_lower_of_twoByTwo hEpsNonneg hEpsSmall
      (hwAtDiag 0 3 (by decide)).2 (hwAtDiag 3 1 (by decide)).2
      ⟨(hwAtDiag 3 1 (by decide)).1, (abs_le.mp (hwAtAbs 3 1 (by decide) 3)).2⟩
      (hwAtAbs 0 3 (by decide) 1) hDetLo
    have hDetHi := hMinorDet wZeroThree wZeroOne 2 3 (hwAtMem 0 3 (by decide)) (hwAtMem 0 1 (by decide))
    have hEvalHi : (Matrix.of ![wZeroThree, wZeroOne, stdBasis 2, stdBasis 3]).det =
        -((-wZeroThree 0) * wZeroOne 1 - (-wZeroThree 1) * wZeroOne 0) := by
      rw [det_four_rows_eq]; dsimp [detThreeCols, stdBasis]; ring
    rw [hEvalHi, abs_neg] at hDetHi
    have hHi := offDiag_lower_of_twoByTwo hEpsNonneg hEpsSmall
      (by linarith only [(hwAtDiag 0 3 (by decide)).1]) (hwAtDiag 0 1 (by decide)).2
      ⟨(hwAtDiag 0 1 (by decide)).1, (abs_le.mp (hwAtAbs 0 1 (by decide) 0)).2⟩
      (by rw [abs_neg]; exact hwAtAbs 0 3 (by decide) 1) hDetHi
    rw [abs_le]; dsimp [wZeroThree] at hLo hHi ⊢; exact ⟨by linarith only [hLo], by linarith only [hHi]⟩
  have hwZeroThreeTwo : |wZeroThree 2| ≤ 36 * eps := by
    have hDetLo := hMinorDet wZeroThree wThreeTwo 0 1 (hwAtMem 0 3 (by decide)) (hwAtMem 3 2 (by decide))
    have hEvalLo : (Matrix.of ![wZeroThree, wThreeTwo, stdBasis 0, stdBasis 1]).det =
        -(wZeroThree 3 * wThreeTwo 2 - wZeroThree 2 * wThreeTwo 3) := by
      rw [det_four_rows_eq]; dsimp [detThreeCols, stdBasis]; ring
    rw [hEvalLo, abs_neg] at hDetLo
    have hLo := offDiag_lower_of_twoByTwo hEpsNonneg hEpsSmall
      (hwAtDiag 0 3 (by decide)).2 (hwAtDiag 3 2 (by decide)).2
      ⟨(hwAtDiag 3 2 (by decide)).1, (abs_le.mp (hwAtAbs 3 2 (by decide) 3)).2⟩
      (hwAtAbs 0 3 (by decide) 2) hDetLo
    have hDetHi := hMinorDet wZeroThree wZeroTwo 1 3 (hwAtMem 0 3 (by decide)) (hwAtMem 0 2 (by decide))
    have hEvalHi : (Matrix.of ![wZeroThree, wZeroTwo, stdBasis 1, stdBasis 3]).det =
        (-wZeroThree 0) * wZeroTwo 2 - (-wZeroThree 2) * wZeroTwo 0 := by
      rw [det_four_rows_eq]; dsimp [detThreeCols, stdBasis]; ring
    rw [hEvalHi] at hDetHi
    have hHi := offDiag_lower_of_twoByTwo hEpsNonneg hEpsSmall
      (by linarith only [(hwAtDiag 0 3 (by decide)).1]) (hwAtDiag 0 2 (by decide)).2
      ⟨(hwAtDiag 0 2 (by decide)).1, (abs_le.mp (hwAtAbs 0 2 (by decide) 0)).2⟩
      (by rw [abs_neg]; exact hwAtAbs 0 3 (by decide) 2) hDetHi
    rw [abs_le]; dsimp [wZeroThree] at hLo hHi ⊢; exact ⟨by linarith only [hLo], by linarith only [hHi]⟩
  refine ⟨wZeroOne, wZeroTwo, wZeroThree,
    hwAtMem 0 1 (by decide), hwAtMem 0 2 (by decide), hwAtMem 0 3 (by decide),
    hwAtAbs 0 1 (by decide), hwAtAbs 0 2 (by decide), hwAtAbs 0 3 (by decide),
    fun k => ?_, fun k => ?_, fun k => ?_⟩
  · fin_cases k
    · dsimp [stdBasis]; rw [abs_le]
      have hD := (hwAtDiag 0 1 (by decide)).1
      have hU := (abs_le.mp (hwAtAbs 0 1 (by decide) 0)).2
      dsimp [wZeroOne]; exact ⟨by linarith only [hD, hEpsNonneg], by linarith only [hU, hEpsNonneg]⟩
    · dsimp [stdBasis]; rw [abs_le]
      have hL := (abs_le.mp (hwAtAbs 0 1 (by decide) 1)).1
      have hD := (hwAtDiag 0 1 (by decide)).2
      dsimp [wZeroOne]; exact ⟨by linarith only [hL, hEpsNonneg], by linarith only [hD, hEpsNonneg]⟩
    · simpa [stdBasis] using hwZeroOneTwo
    · simpa [stdBasis] using hwZeroOneThree
  · fin_cases k
    · dsimp [stdBasis]; rw [abs_le]
      have hD := (hwAtDiag 0 2 (by decide)).1
      have hU := (abs_le.mp (hwAtAbs 0 2 (by decide) 0)).2
      dsimp [wZeroTwo]; exact ⟨by linarith only [hD, hEpsNonneg], by linarith only [hU, hEpsNonneg]⟩
    · simpa [stdBasis] using hwZeroTwoOne
    · dsimp [stdBasis]; rw [abs_le]
      have hL := (abs_le.mp (hwAtAbs 0 2 (by decide) 2)).1
      have hD := (hwAtDiag 0 2 (by decide)).2
      dsimp [wZeroTwo]; exact ⟨by linarith only [hL, hEpsNonneg], by linarith only [hD, hEpsNonneg]⟩
    · simpa [stdBasis] using hwZeroTwoThree
  · fin_cases k
    · dsimp [stdBasis]; rw [abs_le]
      have hD := (hwAtDiag 0 3 (by decide)).1
      have hU := (abs_le.mp (hwAtAbs 0 3 (by decide) 0)).2
      dsimp [wZeroThree]; exact ⟨by linarith only [hD, hEpsNonneg], by linarith only [hU, hEpsNonneg]⟩
    · simpa [stdBasis] using hwZeroThreeOne
    · simpa [stdBasis] using hwZeroThreeTwo
    · dsimp [stdBasis]; rw [abs_le]
      have hL := (abs_le.mp (hwAtAbs 0 3 (by decide) 3)).1
      have hD := (hwAtDiag 0 3 (by decide)).2
      dsimp [wZeroThree]; exact ⟨by linarith only [hL, hEpsNonneg], by linarith only [hD, hEpsNonneg]⟩

/-- Linear inequalities forced on the Tip-0 opposite-corner (`m = 1`) blocking polar normal `u`. -/
private theorem midpoint_corner_blocker_bounds
    {c : Fin 4 → (Fin 4 → ℝ)} {eps : ℝ}
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcMidLe : ∀ j k : Fin 4, k ≠ j → |c j k - 1 / 2| ≤ eps)
    {PointPool PolarPool : Set (Fin 4 → ℝ)}
    (hCube : ∀ x ∈ PointPool, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    {u yMin : Fin 4 → ℝ} (huPolar : u ∈ PolarPool) (hyMinMem : yMin ∈ PointPool)
    (huSupport : ∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c 0 k)
    (huDir : 0 ≤ ∑ k : Fin 4,
      u k * contactQuarterDir c (cornerMaskOfFlags (fun k => decide (k = 0))) k)
    (huWidth : (∑ k : Fin 4, u k * (c 0 k - yMin k)) = 1) :
    (∀ k : Fin 4, |u k| ≤ 1) ∧
    0 ≤ u 0 ∧
    (∀ r : Fin 4, r ≠ 0 → |u r| ≤ u 0 + 12 * eps) ∧
    -8 * eps ≤ -u 0 + u 1 + u 2 + u 3 ∧
    1 - 3 * eps ≤ u 0 + (1 / 2 : ℝ) * (|u 1| + |u 2| + |u 3|) := by
  have huAbs : ∀ k : Fin 4, |u k| ≤ 1 :=
    fun k => polar_coord_abs_le_one hChords hPolar huPolar k
  have huZeroNonneg : 0 ≤ u 0 := by
    have hBase := huSupport (c 0 - stdBasis 0) (hChords 0).2
    simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue, ↓reduceIte] at hBase
    norm_num at hBase
    linarith only [hBase]
  have huDom : ∀ r : Fin 4, r ≠ 0 → |u r| ≤ u 0 + 12 * eps := by
    intro r hrZero
    have hUpperPt := huSupport (c r) (hChords r).1
    have hLowerPt := huSupport (c r - stdBasis r) (hChords r).2
    have hMidCoord : ∀ k : Fin 4, k ≠ 0 → k ≠ r → |c r k - c 0 k| ≤ 2 * eps := by
      intro k hkZero hkr
      calc |c r k - c 0 k|
          = |(c r k - 1 / 2) - (c 0 k - 1 / 2)| := by ring_nf
        _ ≤ |c r k - 1 / 2| + |c 0 k - 1 / 2| := abs_sub _ _
        _ ≤ 2 * eps := by linarith only [hcMidLe r k hkr, hcMidLe 0 k hkZero]
    have hZAbs : |u 0 * c r 0 - u 0 / 2| ≤ eps := by
      have hId : u 0 * c r 0 - u 0 / 2 = u 0 * (c r 0 - 1 / 2) := by ring
      rw [hId, abs_mul]
      calc |u 0| * |c r 0 - 1 / 2| ≤ 1 * eps :=
          mul_le_mul (huAbs 0) (hcMidLe r 0 hrZero.symm) (abs_nonneg _) zero_le_one
        _ = eps := one_mul eps
    have hTAbs : |u r / 2 - u r * c 0 r| ≤ eps := by
      have hId : u r / 2 - u r * c 0 r = -(u r * (c 0 r - 1 / 2)) := by ring
      rw [hId, abs_neg, abs_mul]
      calc |u r| * |c 0 r - 1 / 2| ≤ 1 * eps :=
          mul_le_mul (huAbs r) (hcMidLe 0 r hrZero) (abs_nonneg _) zero_le_one
        _ = eps := one_mul eps
    have hRemProd : ∀ k : Fin 4, k ≠ 0 → k ≠ r → |u k * c r k - u k * c 0 k| ≤ 2 * eps := by
      intro k hkZero hkr
      have hSub : u k * c r k - u k * c 0 k = u k * (c r k - c 0 k) := by ring
      rw [hSub, abs_mul]
      calc |u k| * |c r k - c 0 k| ≤ 1 * (2 * eps) :=
          mul_le_mul (huAbs k) (hMidCoord k hkZero hkr) (abs_nonneg _) zero_le_one
        _ = 2 * eps := one_mul _
    fin_cases r
    · exact False.elim (hrZero rfl)
    · dsimp at hUpperPt hLowerPt hZAbs hTAbs hRemProd ⊢
      obtain ⟨hRemTwoLo, hRemTwoHi⟩ := abs_le.mp (hRemProd 2 (by decide) (by decide))
      obtain ⟨hRemThreeLo, hRemThreeHi⟩ := abs_le.mp (hRemProd 3 (by decide) (by decide))
      obtain ⟨hZLo, hZHi⟩ := abs_le.mp hZAbs
      obtain ⟨hTLo, hTHi⟩ := abs_le.mp hTAbs
      simp only [Fin.sum_univ_four, stdBasis, Fin.isValue] at hUpperPt hLowerPt
      rw [hcTop 0, hcTop 1] at hUpperPt hLowerPt
      norm_num at hUpperPt hLowerPt
      rw [abs_le]
      exact ⟨by linarith only [hLowerPt, hZLo, hTLo, hRemTwoLo, hRemThreeLo],
             by linarith only [hUpperPt, hZLo, hTLo, hRemTwoLo, hRemThreeLo]⟩
    · dsimp at hUpperPt hLowerPt hZAbs hTAbs hRemProd ⊢
      obtain ⟨hRemOneLo, hRemOneHi⟩ := abs_le.mp (hRemProd 1 (by decide) (by decide))
      obtain ⟨hRemThreeLo, hRemThreeHi⟩ := abs_le.mp (hRemProd 3 (by decide) (by decide))
      obtain ⟨hZLo, hZHi⟩ := abs_le.mp hZAbs
      obtain ⟨hTLo, hTHi⟩ := abs_le.mp hTAbs
      simp only [Fin.sum_univ_four, stdBasis, Fin.isValue] at hUpperPt hLowerPt
      rw [hcTop 0, hcTop 2] at hUpperPt hLowerPt
      norm_num at hUpperPt hLowerPt
      rw [abs_le]
      exact ⟨by linarith only [hLowerPt, hZLo, hTLo, hRemOneLo, hRemThreeLo],
             by linarith only [hUpperPt, hZLo, hTLo, hRemOneLo, hRemThreeLo]⟩
    · dsimp at hUpperPt hLowerPt hZAbs hTAbs hRemProd ⊢
      obtain ⟨hRemOneLo, hRemOneHi⟩ := abs_le.mp (hRemProd 1 (by decide) (by decide))
      obtain ⟨hRemTwoLo, hRemTwoHi⟩ := abs_le.mp (hRemProd 2 (by decide) (by decide))
      obtain ⟨hZLo, hZHi⟩ := abs_le.mp hZAbs
      obtain ⟨hTLo, hTHi⟩ := abs_le.mp hTAbs
      simp only [Fin.sum_univ_four, stdBasis, Fin.isValue] at hUpperPt hLowerPt
      rw [hcTop 0, hcTop 3] at hUpperPt hLowerPt
      norm_num at hUpperPt hLowerPt
      rw [abs_le]
      exact ⟨by linarith only [hLowerPt, hZLo, hTLo, hRemOneLo, hRemTwoLo],
             by linarith only [hUpperPt, hZLo, hTLo, hRemOneLo, hRemTwoLo]⟩
  have hCentroidNearHalf : ∀ r : Fin 4, |contactCentroid c r - 1 / 2| ≤ (3 / 4 : ℝ) * eps := by
    intro r
    fin_cases r
    · dsimp [contactCentroid, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue]; rw [hcTop 0]; norm_num; rw [abs_le]
      obtain ⟨hOneLo, hOneHi⟩ := abs_le.mp (hcMidLe 1 0 (by decide))
      obtain ⟨hTwoLo, hTwoHi⟩ := abs_le.mp (hcMidLe 2 0 (by decide))
      obtain ⟨hThreeLo, hThreeHi⟩ := abs_le.mp (hcMidLe 3 0 (by decide))
      exact ⟨by linarith only [hOneLo, hTwoLo, hThreeLo],
             by linarith only [hOneHi, hTwoHi, hThreeHi]⟩
    · dsimp [contactCentroid, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue]; rw [hcTop 1]; norm_num; rw [abs_le]
      obtain ⟨hZeroLo, hZeroHi⟩ := abs_le.mp (hcMidLe 0 1 (by decide))
      obtain ⟨hTwoLo, hTwoHi⟩ := abs_le.mp (hcMidLe 2 1 (by decide))
      obtain ⟨hThreeLo, hThreeHi⟩ := abs_le.mp (hcMidLe 3 1 (by decide))
      exact ⟨by linarith only [hZeroLo, hTwoLo, hThreeLo],
             by linarith only [hZeroHi, hTwoHi, hThreeHi]⟩
    · dsimp [contactCentroid, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue]; rw [hcTop 2]; norm_num; rw [abs_le]
      obtain ⟨hZeroLo, hZeroHi⟩ := abs_le.mp (hcMidLe 0 2 (by decide))
      obtain ⟨hOneLo, hOneHi⟩ := abs_le.mp (hcMidLe 1 2 (by decide))
      obtain ⟨hThreeLo, hThreeHi⟩ := abs_le.mp (hcMidLe 3 2 (by decide))
      exact ⟨by linarith only [hZeroLo, hOneLo, hThreeLo],
             by linarith only [hZeroHi, hOneHi, hThreeHi]⟩
    · dsimp [contactCentroid, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue]; rw [hcTop 3]; norm_num; rw [abs_le]
      obtain ⟨hZeroLo, hZeroHi⟩ := abs_le.mp (hcMidLe 0 3 (by decide))
      obtain ⟨hOneLo, hOneHi⟩ := abs_le.mp (hcMidLe 1 3 (by decide))
      obtain ⟨hTwoLo, hTwoHi⟩ := abs_le.mp (hcMidLe 2 3 (by decide))
      exact ⟨by linarith only [hZeroLo, hOneLo, hTwoLo],
             by linarith only [hZeroHi, hOneHi, hTwoHi]⟩
  have huDirCone : -8 * eps ≤ -u 0 + u 1 + u 2 + u 3 := by
    let flagTipZero : Fin 4 → Bool := fun k => decide (k = 0)
    have hTermUpper : ∀ r : Fin 4,
        u r * contactQuarterDir c (cornerMaskOfFlags flagTipZero) r ≤
          (3 / 4 : ℝ) * eps + u r * (1 / 2 - if flagTipZero r then 7 / 8 else 1 / 8) := by
      intro r
      have hProd : |u r * (contactCentroid c r - 1 / 2)| ≤ (3 / 4 : ℝ) * eps := by
        rw [abs_mul]
        calc |u r| * |contactCentroid c r - 1 / 2| ≤ 1 * ((3 / 4 : ℝ) * eps) :=
            mul_le_mul (huAbs r) (hCentroidNearHalf r) (abs_nonneg _) zero_le_one
          _ = (3 / 4 : ℝ) * eps := one_mul _
      have hUpper := (abs_le.mp hProd).2
      have hEq : u r * contactQuarterDir c (cornerMaskOfFlags flagTipZero) r =
          u r * (contactCentroid c r - 1 / 2) +
          u r * (1 / 2 - if flagTipZero r then 7 / 8 else 1 / 8) := by
        rw [contactQuarterDir_cornerMask]; ring
      linarith only [hUpper, hEq]
    have hZ := hTermUpper 0
    have hO := hTermUpper 1
    have hTw := hTermUpper 2
    have hTh := hTermUpper 3
    dsimp [flagTipZero] at hZ hO hTw hTh
    norm_num at hZ hO hTw hTh
    have hSumUpper : (∑ r : Fin 4, u r * contactQuarterDir c (cornerMaskOfFlags flagTipZero) r) ≤
        3 * eps + (3 / 8 : ℝ) * (-u 0 + u 1 + u 2 + u 3) := by
      rw [Fin.sum_univ_four]
      linarith only [hZ, hO, hTw, hTh]
    have hZeroLe : 0 ≤ 3 * eps + (3 / 8 : ℝ) * (-u 0 + u 1 + u 2 + u 3) :=
      le_trans huDir hSumUpper
    linarith only [hZeroLe]
  have huWidthLower : 1 - 3 * eps ≤ u 0 + (1 / 2 : ℝ) * (|u 1| + |u 2| + |u 3|) := by
    have hTermZero : u 0 * (c 0 0 - yMin 0) ≤ u 0 := by
      rw [hcTop 0]
      have hyZero := (hCube yMin hyMinMem 0).1
      nlinarith only [huZeroNonneg, hyZero]
    have hTermOff : ∀ r : Fin 4, r ≠ 0 → u r * (c 0 r - yMin r) ≤ (1 / 2 : ℝ) * |u r| + eps := by
      intro r hrZero
      have hyBounds := hCube yMin hyMinMem r
      obtain ⟨hcLo, hcHi⟩ := abs_le.mp (hcMidLe 0 r hrZero)
      have hDiffLe : |c 0 r - yMin r| ≤ 1 / 2 + eps := by
        rw [abs_le]; exact ⟨by linarith only [hcLo, hyBounds.2], by linarith only [hcHi, hyBounds.1]⟩
      calc u r * (c 0 r - yMin r)
          ≤ |u r * (c 0 r - yMin r)| := le_abs_self _
        _ = |u r| * |c 0 r - yMin r| := abs_mul _ _
        _ ≤ |u r| * (1 / 2 + eps) := mul_le_mul_of_nonneg_left hDiffLe (abs_nonneg _)
        _ = (1 / 2 : ℝ) * |u r| + |u r| * eps := by ring
        _ ≤ (1 / 2 : ℝ) * |u r| + eps := by
            have hEpsNonneg : 0 ≤ eps := by linarith only [hcLo, hcHi]
            nlinarith only [huAbs r, hEpsNonneg]
    have hOne := hTermOff 1 (by decide)
    have hTwo := hTermOff 2 (by decide)
    have hThree := hTermOff 3 (by decide)
    rw [Fin.sum_univ_four] at huWidth
    linarith only [huWidth, hTermZero, hOne, hTwo, hThree]
  exact ⟨huAbs, huZeroNonneg, huDom, huDirCone, huWidthLower⟩

/-- Pure 4-variable arithmetic contradiction at `eps = 1 / 16384`: no `(uZero, uOne, uTwo, uThree)`
can simultaneously satisfy the four perturbed determinant bounds `< 6/5` and the Tip-0 width/cone
inequalities. -/
private lemma midpoint_four_sums_contradiction {uZero uOne uTwo uThree : ℝ}
    (_huZero : 0 ≤ uZero)
    (hDomOneLo : -(uZero + 12 * (1 / 16384 : ℝ)) ≤ uOne)
    (hDomOneHi : uOne ≤ uZero + 12 * (1 / 16384 : ℝ))
    (hDomTwoLo : -(uZero + 12 * (1 / 16384 : ℝ)) ≤ uTwo)
    (hDomTwoHi : uTwo ≤ uZero + 12 * (1 / 16384 : ℝ))
    (_hDomThreeLo : -(uZero + 12 * (1 / 16384 : ℝ)) ≤ uThree)
    (hDomThreeHi : uThree ≤ uZero + 12 * (1 / 16384 : ℝ))
    (hCone : -8 * (1 / 16384 : ℝ) ≤ -uZero + uOne + uTwo + uThree)
    (hWidth : 1 - 3 * (1 / 16384 : ℝ) ≤ uZero + (1 / 2 : ℝ) * (|uOne| + |uTwo| + |uThree|))
    (hAll : uZero + uOne + uTwo + uThree ≤ 1 + 2592 * (1 / 16384 : ℝ))
    (hOmitThree : uZero + uOne + uTwo ≤ 1 + 2592 * (1 / 16384 : ℝ))
    (hOmitTwo : uZero + uOne + uThree ≤ 1 + 2592 * (1 / 16384 : ℝ))
    (hOmitOne : uZero + uTwo + uThree ≤ 1 + 2592 * (1 / 16384 : ℝ)) :
    False := by
  rcases le_total 0 uOne with hSOne | hSOne <;>
    rcases le_total 0 uTwo with hSTwo | hSTwo <;>
    rcases le_total 0 uThree with hSThree | hSThree <;>
    simp only [abs_of_nonneg, abs_of_nonpos, *] at hWidth <;>
    linarith

/-- **14-Vector Polar Determinant Obstruction on the 12-Dimensional Midpoint Hypercube**:
No contact matrix `c` with `|c i k - 1/2| < 1 / 16384` for all `i ≠ k` admits a Subcase-2b polar
certificate (`HasSubcaseTwoBPolarCertificate c`). -/
theorem not_hasSubcaseTwoBPolarCertificate_near_midpoint
    {c : Fin 4 → (Fin 4 → ℝ)}
    (hcMid : ∀ j k : Fin 4, k ≠ j → |c j k - 1 / 2| < (1 / 16384 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  rintro ⟨hcTop, _, _, PointPool, PolarPool, hCube, hChords, hPolar, hMaxDet, hBasis,
    hPairs, hBlocks⟩
  have hcMidLe : ∀ j k : Fin 4, k ≠ j → |c j k - 1 / 2| ≤ (1 / 16384 : ℝ) :=
    fun j k hkj => le_of_lt (hcMid j k hkj)
  obtain ⟨wZeroOne, wZeroTwo, wZeroThree, hwMemOne, hwMemTwo, hwMemThree,
    _, hwAbsTwo, hwAbsThree, hErrFirst, hErrSecond, hErrThird⟩ :=
    midpoint_pair_rows_near_ref (by norm_num) (by norm_num) hcTop hcMidLe
      hChords hPolar hMaxDet hBasis hPairs
  obtain ⟨u, huPolar, yMin, hyMinMem, huSupport, huDir, huWidth⟩ :=
    hBlocks 0 (cornerMaskOfFlags (fun k => decide (k = 0)))
  obtain ⟨huAbs, huZeroNonneg, huDom, huDirCone, huWidthLower⟩ :=
    midpoint_corner_blocker_bounds hcTop hcMidLe hCube hChords hPolar
      huPolar hyMinMem huSupport huDir huWidth
  let refFirst : Fin 4 → ℝ := stdBasis 0 - stdBasis 1
  let refSecond : Fin 4 → ℝ := stdBasis 0 - stdBasis 2
  let refThird : Fin 4 → ℝ := stdBasis 0 - stdBasis 3
  have hRefFirstAbs : ∀ k : Fin 4, |refFirst k| ≤ 1 := by
    intro k; fin_cases k <;> simp [refFirst, stdBasis]
  have hRefSecondAbs : ∀ k : Fin 4, |refSecond k| ≤ 1 := by
    intro k; fin_cases k <;> simp [refSecond, stdBasis]
  have hBasisAbs : ∀ (j k : Fin 4), |stdBasis j k| ≤ 1 := by
    intro j k; fin_cases j <;> fin_cases k <;> simp [stdBasis]
  have hZeroDiff : ∀ (j k : Fin 4), |stdBasis j k - stdBasis j k| ≤ 36 * (1 / 16384 : ℝ) := by
    intro j k; rw [sub_self, abs_zero]; norm_num
  have hDetAllMax : |(Matrix.of ![wZeroOne, wZeroTwo, wZeroThree, u]).det| ≤ 1 := by
    refine hMaxDet ![wZeroOne, wZeroTwo, wZeroThree, u] fun idx => ?_
    fin_cases idx <;> assumption
  have hDetOmitThreeMax : |(Matrix.of ![wZeroOne, wZeroTwo, stdBasis 3, u]).det| ≤ 1 := by
    refine hMaxDet ![wZeroOne, wZeroTwo, stdBasis 3, u] fun idx => ?_
    fin_cases idx
    · exact hwMemOne
    · exact hwMemTwo
    · exact hBasis 3
    · exact huPolar
  have hDetOmitTwoMax : |(Matrix.of ![wZeroOne, stdBasis 2, wZeroThree, u]).det| ≤ 1 := by
    refine hMaxDet ![wZeroOne, stdBasis 2, wZeroThree, u] fun idx => ?_
    fin_cases idx
    · exact hwMemOne
    · exact hBasis 2
    · exact hwMemThree
    · exact huPolar
  have hDetOmitOneMax : |(Matrix.of ![stdBasis 1, wZeroTwo, wZeroThree, u]).det| ≤ 1 := by
    refine hMaxDet ![stdBasis 1, wZeroTwo, wZeroThree, u] fun idx => ?_
    fin_cases idx
    · exact hBasis 1
    · exact hwMemTwo
    · exact hwMemThree
    · exact huPolar
  have hPertAll := abs_det_four_threeRow_perturbation (by norm_num : (0 : ℝ) ≤ 36 * (1 / 16384))
    hwAbsTwo hwAbsThree hRefFirstAbs hRefSecondAbs huAbs hErrFirst hErrSecond hErrThird
  have hPertOmitThree := abs_det_four_threeRow_perturbation (by norm_num : (0 : ℝ) ≤ 36 * (1 / 16384))
    hwAbsTwo (hBasisAbs 3) hRefFirstAbs hRefSecondAbs huAbs hErrFirst hErrSecond (hZeroDiff 3)
  have hPertOmitTwo := abs_det_four_threeRow_perturbation (by norm_num : (0 : ℝ) ≤ 36 * (1 / 16384))
    (hBasisAbs 2) hwAbsThree hRefFirstAbs (hBasisAbs 2) huAbs hErrFirst (hZeroDiff 2) hErrThird
  have hPertOmitOne := abs_det_four_threeRow_perturbation (by norm_num : (0 : ℝ) ≤ 36 * (1 / 16384))
    hwAbsTwo hwAbsThree (hBasisAbs 1) hRefSecondAbs huAbs (hZeroDiff 1) hErrSecond hErrThird
  have hRefDetAll : (Matrix.of ![refFirst, refSecond, refThird, u]).det =
      u 0 + u 1 + u 2 + u 3 := by
    rw [det_four_rows_eq]; dsimp [detThreeCols, refFirst, refSecond, refThird, stdBasis]; ring
  have hRefDetOmitThree : (Matrix.of ![refFirst, refSecond, stdBasis 3, u]).det =
      -(u 0 + u 1 + u 2) := by
    rw [det_four_rows_eq]; dsimp [detThreeCols, refFirst, refSecond, stdBasis]; ring
  have hRefDetOmitTwo : (Matrix.of ![refFirst, stdBasis 2, refThird, u]).det =
      -(u 0 + u 1 + u 3) := by
    rw [det_four_rows_eq]; dsimp [detThreeCols, refFirst, refThird, stdBasis]; ring
  have hRefDetOmitOne : (Matrix.of ![stdBasis 1, refSecond, refThird, u]).det =
      -(u 0 + u 2 + u 3) := by
    rw [det_four_rows_eq]; dsimp [detThreeCols, refSecond, refThird, stdBasis]; ring
  rw [hRefDetAll] at hPertAll
  rw [hRefDetOmitThree] at hPertOmitThree
  rw [hRefDetOmitTwo] at hPertOmitTwo
  rw [hRefDetOmitOne] at hPertOmitOne
  exact midpoint_four_sums_contradiction huZeroNonneg
    (abs_le.mp (huDom 1 (by decide))).1 (abs_le.mp (huDom 1 (by decide))).2
    (abs_le.mp (huDom 2 (by decide))).1 (abs_le.mp (huDom 2 (by decide))).2
    (abs_le.mp (huDom 3 (by decide))).1 (abs_le.mp (huDom 3 (by decide))).2
    huDirCone huWidthLower
    (by linarith only [(abs_le.mp hDetAllMax).2, (abs_le.mp hPertAll).1])
    (by linarith only [(abs_le.mp hDetOmitThreeMax).1, (abs_le.mp hPertOmitThree).2])
    (by linarith only [(abs_le.mp hDetOmitTwoMax).1, (abs_le.mp hPertOmitTwo).2])
    (by linarith only [(abs_le.mp hDetOmitOneMax).1, (abs_le.mp hPertOmitOne).2])

/-- **Unconditional `H_4 ≤ 91` Across the 12-Dimensional Midpoint Hypercube**:
Every Case-2 normalized maximum-determinant body `K ⊆ [0, 1]^4` whose four exceptional upper
contacts lie in the 12-dimensional open hypercube `|c j k - 1/2| < 1 / 16384` (`k ≠ j`) is
covered by `91` smaller positive homothets. -/
theorem coveredBySmallerHomothets_ninety_one_near_midpoint {K : Set (Fin 4 → ℝ)}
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
    (hcMid : ∀ j k : Fin 4, k ≠ j → |c j k - 1 / 2| < (1 / 16384 : ℝ)) :
    CoveredBySmallerHomothets K 91 := by
  classical
  by_cases hShared : ∃ iPair : Fin 4, ∃ jPair : Fin 4, iPair ≠ jPair ∧
      ∀ w ∈ DiffPolar K, (∑ k : Fin 4, w k * (c iPair k - c jPair k)) < 1
  · obtain ⟨iPair, jPair, hnePair, hPolarLt⟩ := hShared
    exact coveredBySmallerHomothets_ninety_one_of_shared_tip
      hcomp hconv hint hcube ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone hnePair hPolarLt
  · by_cases hFree : ∃ iFree : Fin 4, ∃ mFree : Fin 88,
        Illuminates K (nominalQuarterBoxDir a mFree) (c iFree)
    · obtain ⟨iFree, mFree, hFreeIllum⟩ := hFree
      exact coveredBySmallerHomothets_ninety_one_of_free_tip
        hcomp hconv hint hcube ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone hFreeIllum
    · push Not at hShared hFree
      have haEq : ∀ k : Fin 4, a k = c k - stdBasis k :=
        chord_basepoint_eq_contact_sub_stdBasis hcube ha hcUniq
      have hcSubMem : ∀ k : Fin 4, c k - stdBasis k ∈ K := by
        intro k; rw [← haEq k]; exact (ha k).1
      have hCert : HasSubcaseTwoBPolarCertificate c := by
        refine ⟨hcTop, hcRel, fun i j hij => ?_,
          K, DiffPolar K, hcube, fun k => ⟨hcMem k, hcSubMem k⟩,
          fun w hw x hx y hy => hw x hx y hy, hMaxDet,
          fun k => stdBasis_mem_diffPolar_of_unitCube hcube k,
          fun i j hij => ?_, fun i m => ?_⟩
        · by_contra hLt
          have hNotShared : ¬ ∃ d : Fin 4 → ℝ, d ≠ 0 ∧
              Illuminates K d (c i) ∧ Illuminates K d (c j) := by
            rw [shared_tip_direction_iff_polar_lt_one hcomp hconv hint (hcMem i) (hcMem j)]
            intro hAllLt
            obtain ⟨w, hwMem, hwGe⟩ := hShared i j hij
            linarith [hAllLt w hwMem]
          exact hNotShared (shared_tip_direction_of_manhattan_lt_one hcomp hconv hint ha
            (hcMem i) (hcMem j) (not_le.mp hLt))
        · obtain ⟨w, hwMem, hwGe⟩ := hShared i j hij
          have hwLe : (∑ k : Fin 4, w k * (c i k - c j k)) ≤ 1 :=
            (abs_le.mp (hwMem (c i) (hcMem i) (c j) (hcMem j))).2
          exact ⟨w, hwMem, le_antisymm hwLe hwGe⟩
        · have hNotIllum : ¬ Illuminates K (contactQuarterDir c m) (c i) := by
            rw [← nominalQuarterBoxDir_eq_contactQuarterDir haEq m]
            exact hFree i m
          exact exists_blocking_diffPolar_of_not_illuminates hcomp hconv hint (hcMem i) hNotIllum
      exact False.elim (not_hasSubcaseTwoBPolarCertificate_near_midpoint hcMid hCert)


/-! ## Section 5: Complete Unconditional Resolution of All Symmetric-Contact Case-2 Bodies -/

private lemma symmetricQuarterBox_selected_specs :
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

private lemma symmetric_contact_coord {c : Fin 4 → (Fin 4 → ℝ)} {t : ℝ}
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcSym : ∀ j k : Fin 4, k ≠ j → c j k = t) (j k : Fin 4) :
    c j k = if k = j then 1 else t := by
  split_ifs with hkj
  · subst hkj; exact hcTop k
  · exact hcSym j k hkj

private lemma symmetric_contactQuarterDir_selected {c : Fin 4 → (Fin 4 → ℝ)} {t : ℝ}
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcSym : ∀ j k : Fin 4, k ≠ j → c j k = t) :
    contactQuarterDir c ⟨1, by decide⟩ =
      ![(3 / 4 : ℝ) * t - 3 / 4, (3 / 4 : ℝ) * t, (3 / 4 : ℝ) * t, (3 / 4 : ℝ) * t] ∧
    contactQuarterDir c ⟨17, by decide⟩ =
      ![t / 2 - 1 / 4, t - 1, (3 / 4 : ℝ) * t, (3 / 4 : ℝ) * t] ∧
    contactQuarterDir c ⟨41, by decide⟩ =
      ![t - 1, (3 / 4 : ℝ) * t, (3 / 4 : ℝ) * t, t / 2 - 1 / 4] ∧
    contactQuarterDir c ⟨49, by decide⟩ =
      ![t / 2 - 1 / 4, t - 1, t / 2 - 1 / 4, t] ∧
    contactQuarterDir c ⟨54, by decide⟩ =
      ![t - 1, t / 2 - 1 / 4, t, t / 2 - 1 / 4] ∧
    contactQuarterDir c ⟨68, by decide⟩ =
      ![t - 1, t / 2 - 1 / 4, t / 2, t] ∧
    contactQuarterDir c ⟨74, by decide⟩ =
      ![t - 1, t, t / 2 - 1 / 4, t / 2] := by
  obtain ⟨hBOne, hBSeventeen, hBFortyOne, hBFortyNine, hBFiftyFour, hBSixtyEight, hBSeventyFour⟩ :=
    symmetricQuarterBox_selected_specs
  have hcEq := symmetric_contact_coord hcTop hcSym
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext j; fin_cases j <;> (
      dsimp [contactQuarterDir, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue, hcEq]
      rw [(hBOne 0).1, (hBOne 1).1, (hBOne 2).1, (hBOne 3).1]
      first | rw [(hBOne 0).2] | rw [(hBOne 1).2] | rw [(hBOne 2).2] | rw [(hBOne 3).2]
      norm_num; ring)
  · ext j; fin_cases j <;> (
      dsimp [contactQuarterDir, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue, hcEq]
      rw [(hBSeventeen 0).1, (hBSeventeen 1).1, (hBSeventeen 2).1, (hBSeventeen 3).1]
      first | rw [(hBSeventeen 0).2] | rw [(hBSeventeen 1).2] | rw [(hBSeventeen 2).2] | rw [(hBSeventeen 3).2]
      norm_num; ring)
  · ext j; fin_cases j <;> (
      dsimp [contactQuarterDir, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue, hcEq]
      rw [(hBFortyOne 0).1, (hBFortyOne 1).1, (hBFortyOne 2).1, (hBFortyOne 3).1]
      first | rw [(hBFortyOne 0).2] | rw [(hBFortyOne 1).2] | rw [(hBFortyOne 2).2] | rw [(hBFortyOne 3).2]
      norm_num; ring)
  · ext j; fin_cases j <;> (
      dsimp [contactQuarterDir, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue, hcEq]
      rw [(hBFortyNine 0).1, (hBFortyNine 1).1, (hBFortyNine 2).1, (hBFortyNine 3).1]
      first | rw [(hBFortyNine 0).2] | rw [(hBFortyNine 1).2] | rw [(hBFortyNine 2).2] | rw [(hBFortyNine 3).2]
      norm_num; ring)
  · ext j; fin_cases j <;> (
      dsimp [contactQuarterDir, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue, hcEq]
      rw [(hBFiftyFour 0).1, (hBFiftyFour 1).1, (hBFiftyFour 2).1, (hBFiftyFour 3).1]
      first | rw [(hBFiftyFour 0).2] | rw [(hBFiftyFour 1).2] | rw [(hBFiftyFour 2).2] | rw [(hBFiftyFour 3).2]
      norm_num; ring)
  · ext j; fin_cases j <;> (
      dsimp [contactQuarterDir, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue, hcEq]
      rw [(hBSixtyEight 0).1, (hBSixtyEight 1).1, (hBSixtyEight 2).1, (hBSixtyEight 3).1]
      first | rw [(hBSixtyEight 0).2] | rw [(hBSixtyEight 1).2] | rw [(hBSixtyEight 2).2] | rw [(hBSixtyEight 3).2]
      norm_num; ring)
  · ext j; fin_cases j <;> (
      dsimp [contactQuarterDir, stdBasis]
      simp only [Fin.sum_univ_four, Fin.isValue, hcEq]
      rw [(hBSeventyFour 0).1, (hBSeventyFour 1).1, (hBSeventyFour 2).1, (hBSeventyFour 3).1]
      first | rw [(hBSeventyFour 0).2] | rw [(hBSeventyFour 1).2] | rw [(hBSeventyFour 2).2] | rw [(hBSeventyFour 3).2]
      norm_num; ring)

private lemma symmetric_weightedContactSum_eq {c : Fin 4 → (Fin 4 → ℝ)} {t : ℝ}
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcSym : ∀ j k : Fin 4, k ≠ j → c j k = t)
    {γ : Fin 4 → ℝ} (hγSum : (∑ k : Fin 4, γ k) = 1) (r : Fin 4) :
    weightedContactSum c γ r = t + (1 - t) * γ r := by
  have hcEq := symmetric_contact_coord hcTop hcSym
  have hSumFour : γ 0 * t + γ 1 * t + γ 2 * t + γ 3 * t = t := by
    have hOne : γ 0 + γ 1 + γ 2 + γ 3 = 1 := by simpa [Fin.sum_univ_four] using hγSum
    calc γ 0 * t + γ 1 * t + γ 2 * t + γ 3 * t
        = (γ 0 + γ 1 + γ 2 + γ 3) * t := by ring
      _ = 1 * t := by rw [hOne]
      _ = t := one_mul t
  fin_cases r <;> (
    dsimp [weightedContactSum]
    simp only [Fin.sum_univ_four, Fin.isValue, hcEq]
    norm_num
    linarith only [hSumFour])

/-- Adjacent-face quarter-box `m = 68` illuminates `c 0` into `interior K` across the entire open
interval `t ∈ (1/4, 1/3)`. -/
private theorem illuminates_symmetric_quarter_to_third {K : Set (Fin 4 → ℝ)} (hconv : Convex ℝ K)
    {c : Fin 4 → (Fin 4 → ℝ)} {t : ℝ}
    (hcMem : ∀ k : Fin 4, c k ∈ K) (hcSubMem : ∀ k : Fin 4, c k - stdBasis k ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcSym : ∀ j k : Fin 4, k ≠ j → c j k = t)
    (htLo : 1 / 4 < t) (htHi : t < 1 / 3) :
    Illuminates K (contactQuarterDir c ⟨68, by decide⟩) (c 0) := by
  have htPos : 0 < t := by linarith
  have hOneSubPos : 0 < 1 - t := by linarith
  let gap : ℝ := (4 * t - 1) * (1 - 3 * t) / (4 * t * (1 - t))
  have hGapPos : 0 < gap :=
    div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) hOneSubPos)
  have hGapLtOne : gap < 1 := by
    dsimp [gap]
    rw [div_lt_one (mul_pos (by linarith) hOneSubPos)]
    nlinarith
  let γ : Fin 4 → ℝ :=
    ![gap / 4, (1 - 2 * t) / (4 * t) + gap / 4, t / (2 * (1 - t)) + gap / 4,
      t / (1 - t) + gap / 4]
  have hγNonneg : ∀ k : Fin 4, 0 ≤ γ k := by
    intro k
    fin_cases k
    · dsimp [γ]; linarith
    · dsimp [γ]; exact add_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
    · dsimp [γ]; exact add_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
    · dsimp [γ]; exact add_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
  have hγSum : (∑ k : Fin 4, γ k) = 1 := by
    rw [Fin.sum_univ_four]
    dsimp [γ, gap]
    field_simp [ne_of_gt htPos, ne_of_gt hOneSubPos]
    ring
  let η : ℝ := gap / 8
  have hηPos : 0 < η := by dsimp [η]; linarith
  have hηLtOne : η < 1 := by dsimp [η]; linarith
  have hDirEq := (symmetric_contactQuarterDir_selected hcTop hcSym).2.2.2.2.2.1
  refine ⟨1 - η, by linarith, chordHull_orthotope_mem_interior hconv hcMem hcSubMem
    hγNonneg hγSum fun r => ?_⟩
  rw [symmetric_weightedContactSum_eq hcTop hcSym hγSum r, hDirEq]
  have hcZero := symmetric_contact_coord hcTop hcSym 0 r
  fin_cases r
  · dsimp [γ] at hcZero ⊢
    rw [hcZero]
    have hLoId : (1 + (1 - η) * (t - 1)) - (t + (1 - t) * (gap / 4) - gap / 4) =
        η * (1 - t) + t * (gap / 4) := by ring
    have hHiId : (t + (1 - t) * (gap / 4)) - (1 + (1 - η) * (t - 1)) =
        (1 - t) * (gap / 8) := by dsimp [η]; ring
    exact ⟨by nlinarith, by nlinarith⟩
  · dsimp [γ] at hcZero ⊢
    rw [hcZero]
    have hγOnePos : 0 < (1 - 2 * t) / (4 * t) + gap / 4 :=
      add_pos (div_pos (by linarith) (by linarith)) (by linarith)
    have hLoId : (t + (1 - η) * (t / 2 - 1 / 4)) -
        (t + (1 - t) * ((1 - 2 * t) / (4 * t) + gap / 4) - ((1 - 2 * t) / (4 * t) + gap / 4)) =
        η * (1 / 4 - t / 2) + t * (gap / 4) := by
      field_simp [ne_of_gt htPos]; ring
    have hHiId : (t + (1 - t) * ((1 - 2 * t) / (4 * t) + gap / 4)) -
        (t + (1 - η) * (t / 2 - 1 / 4)) =
        (1 - t) * ((1 - 2 * t) / (4 * t) + gap / 4) + (1 - η) * (1 / 4 - t / 2) := by ring
    exact ⟨by nlinarith, by nlinarith⟩
  · dsimp [γ] at hcZero ⊢
    rw [hcZero]
    have hγTwoPos : 0 < t / (2 * (1 - t)) + gap / 4 :=
      add_pos (div_pos htPos (by linarith)) (by linarith)
    have hLoId : (t + (1 - η) * (t / 2)) -
        (t + (1 - t) * (t / (2 * (1 - t)) + gap / 4) - (t / (2 * (1 - t)) + gap / 4)) =
        (1 - η) * (t / 2) + t * (t / (2 * (1 - t)) + gap / 4) := by ring
    have hHiId : (t + (1 - t) * (t / (2 * (1 - t)) + gap / 4)) -
        (t + (1 - η) * (t / 2)) =
        (1 - t) * (gap / 4) + η * (t / 2) := by
      field_simp [ne_of_gt hOneSubPos]; ring
    exact ⟨by nlinarith, by nlinarith⟩
  · dsimp [γ] at hcZero ⊢
    rw [hcZero]
    have hγThreePos : 0 < t / (1 - t) + gap / 4 :=
      add_pos (div_pos htPos hOneSubPos) (by linarith)
    have hLoId : (t + (1 - η) * t) -
        (t + (1 - t) * (t / (1 - t) + gap / 4) - (t / (1 - t) + gap / 4)) =
        (1 - η) * t + t * (t / (1 - t) + gap / 4) := by ring
    have hHiId : (t + (1 - t) * (t / (1 - t) + gap / 4)) -
        (t + (1 - η) * t) =
        (1 - t) * (gap / 4) + η * t := by
      field_simp [ne_of_gt hOneSubPos]; ring
    exact ⟨by nlinarith, by nlinarith⟩

/-- Diagonal-face quarter-box `m = 54` illuminates `c 0` into `interior K` across the entire open
interval `t ∈ (1/3, 1/2)`. -/
private theorem illuminates_symmetric_third_to_half {K : Set (Fin 4 → ℝ)} (hconv : Convex ℝ K)
    {c : Fin 4 → (Fin 4 → ℝ)} {t : ℝ}
    (hcMem : ∀ k : Fin 4, c k ∈ K) (hcSubMem : ∀ k : Fin 4, c k - stdBasis k ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcSym : ∀ j k : Fin 4, k ≠ j → c j k = t)
    (htLo : 1 / 3 < t) (htHi : t < 1 / 2) :
    Illuminates K (contactQuarterDir c ⟨54, by decide⟩) (c 0) := by
  have htPos : 0 < t := by linarith
  have hOneSubPos : 0 < 1 - t := by linarith
  let gap : ℝ := (3 * t - 1) * (1 - 2 * t) / (2 * t * (1 - t))
  have hGapPos : 0 < gap :=
    div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) hOneSubPos)
  have hGapLtOne : gap < 1 := by
    dsimp [gap]
    rw [div_lt_one (mul_pos (by linarith) hOneSubPos)]
    nlinarith
  let γ : Fin 4 → ℝ :=
    ![gap / 4, (1 - 2 * t) / (4 * t) + gap / 4, t / (1 - t) + gap / 4,
      (1 - 2 * t) / (4 * t) + gap / 4]
  have hγNonneg : ∀ k : Fin 4, 0 ≤ γ k := by
    intro k
    fin_cases k
    · dsimp [γ]; linarith
    · dsimp [γ]; exact add_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
    · dsimp [γ]; exact add_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
    · dsimp [γ]; exact add_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
  have hγSum : (∑ k : Fin 4, γ k) = 1 := by
    rw [Fin.sum_univ_four]
    dsimp [γ, gap]
    field_simp [ne_of_gt htPos, ne_of_gt hOneSubPos]
    ring
  let η : ℝ := gap / 8
  have hηPos : 0 < η := by dsimp [η]; linarith
  have hηLtOne : η < 1 := by dsimp [η]; linarith
  have hDirEq := (symmetric_contactQuarterDir_selected hcTop hcSym).2.2.2.2.1
  refine ⟨1 - η, by linarith, chordHull_orthotope_mem_interior hconv hcMem hcSubMem
    hγNonneg hγSum fun r => ?_⟩
  rw [symmetric_weightedContactSum_eq hcTop hcSym hγSum r, hDirEq]
  have hcZero := symmetric_contact_coord hcTop hcSym 0 r
  fin_cases r
  · dsimp [γ] at hcZero ⊢
    rw [hcZero]
    have hLoId : (1 + (1 - η) * (t - 1)) - (t + (1 - t) * (gap / 4) - gap / 4) =
        η * (1 - t) + t * (gap / 4) := by ring
    have hHiId : (t + (1 - t) * (gap / 4)) - (1 + (1 - η) * (t - 1)) =
        (1 - t) * (gap / 8) := by dsimp [η]; ring
    exact ⟨by nlinarith, by nlinarith⟩
  · dsimp [γ] at hcZero ⊢
    rw [hcZero]
    have hγOnePos : 0 < (1 - 2 * t) / (4 * t) + gap / 4 :=
      add_pos (div_pos (by linarith) (by linarith)) (by linarith)
    have hLoId : (t + (1 - η) * (t / 2 - 1 / 4)) -
        (t + (1 - t) * ((1 - 2 * t) / (4 * t) + gap / 4) - ((1 - 2 * t) / (4 * t) + gap / 4)) =
        η * (1 / 4 - t / 2) + t * (gap / 4) := by
      field_simp [ne_of_gt htPos]; ring
    have hHiId : (t + (1 - t) * ((1 - 2 * t) / (4 * t) + gap / 4)) -
        (t + (1 - η) * (t / 2 - 1 / 4)) =
        (1 - t) * ((1 - 2 * t) / (4 * t) + gap / 4) + (1 - η) * (1 / 4 - t / 2) := by ring
    exact ⟨by nlinarith, by nlinarith⟩
  · dsimp [γ] at hcZero ⊢
    rw [hcZero]
    have hγTwoPos : 0 < t / (1 - t) + gap / 4 :=
      add_pos (div_pos htPos hOneSubPos) (by linarith)
    have hLoId : (t + (1 - η) * t) -
        (t + (1 - t) * (t / (1 - t) + gap / 4) - (t / (1 - t) + gap / 4)) =
        (1 - η) * t + t * (t / (1 - t) + gap / 4) := by ring
    have hHiId : (t + (1 - t) * (t / (1 - t) + gap / 4)) -
        (t + (1 - η) * t) =
        (1 - t) * (gap / 4) + η * t := by
      field_simp [ne_of_gt hOneSubPos]; ring
    exact ⟨by nlinarith, by nlinarith⟩
  · dsimp [γ] at hcZero ⊢
    rw [hcZero]
    have hγThreePos : 0 < (1 - 2 * t) / (4 * t) + gap / 4 :=
      add_pos (div_pos (by linarith) (by linarith)) (by linarith)
    have hLoId : (t + (1 - η) * (t / 2 - 1 / 4)) -
        (t + (1 - t) * ((1 - 2 * t) / (4 * t) + gap / 4) - ((1 - 2 * t) / (4 * t) + gap / 4)) =
        η * (1 / 4 - t / 2) + t * (gap / 4) := by
      field_simp [ne_of_gt htPos]; ring
    have hHiId : (t + (1 - t) * ((1 - 2 * t) / (4 * t) + gap / 4)) -
        (t + (1 - η) * (t / 2 - 1 / 4)) =
        (1 - t) * ((1 - 2 * t) / (4 * t) + gap / 4) + (1 - η) * (1 / 4 - t / 2) := by ring
    exact ⟨by nlinarith, by nlinarith⟩

/-- Unpacks the 8 supporting outer-normal inequalities `u · v ≤ u · c tip` on `{c k, c k - e_k}`
for a symmetric contact matrix at `tip = 0` or `tip = 1`. -/
private lemma symmetric_tipZero_chord_inequalities {PointPool : Set (Fin 4 → ℝ)}
    {c : Fin 4 → (Fin 4 → ℝ)} {t : ℝ}
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcSym : ∀ j k : Fin 4, k ≠ j → c j k = t)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u : Fin 4 → ℝ}
    (huSupport : ∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c 0 k) :
    0 ≤ u 0 ∧
    (1 - t) * (u 1 - u 0) ≤ 0 ∧ (1 - t) * (-u 0) - t * u 1 ≤ 0 ∧
    (1 - t) * (u 2 - u 0) ≤ 0 ∧ (1 - t) * (-u 0) - t * u 2 ≤ 0 ∧
    (1 - t) * (u 3 - u 0) ≤ 0 ∧ (1 - t) * (-u 0) - t * u 3 ≤ 0 := by
  have hcEq := symmetric_contact_coord hcTop hcSym
  have hBZero := huSupport (c 0 - stdBasis 0) (hChords 0).2
  have hCOne := huSupport (c 1) (hChords 1).1
  have hBOne := huSupport (c 1 - stdBasis 1) (hChords 1).2
  have hCTwo := huSupport (c 2) (hChords 2).1
  have hBTwo := huSupport (c 2 - stdBasis 2) (hChords 2).2
  have hCThree := huSupport (c 3) (hChords 3).1
  have hBThree := huSupport (c 3 - stdBasis 3) (hChords 3).2
  simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue, hcEq]
    at hBZero hCOne hBOne hCTwo hBTwo hCThree hBThree
  norm_num at hBZero hCOne hBOne hCTwo hBTwo hCThree hBThree
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma symmetric_tipOne_chord_inequalities {PointPool : Set (Fin 4 → ℝ)}
    {c : Fin 4 → (Fin 4 → ℝ)} {t : ℝ}
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcSym : ∀ j k : Fin 4, k ≠ j → c j k = t)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u : Fin 4 → ℝ}
    (huSupport : ∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c 1 k) :
    0 ≤ u 1 ∧
    (1 - t) * (u 0 - u 1) ≤ 0 ∧ (1 - t) * (-u 1) - t * u 0 ≤ 0 ∧
    (1 - t) * (u 2 - u 1) ≤ 0 ∧ (1 - t) * (-u 1) - t * u 2 ≤ 0 ∧
    (1 - t) * (u 3 - u 1) ≤ 0 ∧ (1 - t) * (-u 1) - t * u 3 ≤ 0 := by
  have hcEq := symmetric_contact_coord hcTop hcSym
  have hBOne := huSupport (c 1 - stdBasis 1) (hChords 1).2
  have hCZero := huSupport (c 0) (hChords 0).1
  have hBZero := huSupport (c 0 - stdBasis 0) (hChords 0).2
  have hCTwo := huSupport (c 2) (hChords 2).1
  have hBTwo := huSupport (c 2 - stdBasis 2) (hChords 2).2
  have hCThree := huSupport (c 3) (hChords 3).1
  have hBThree := huSupport (c 3 - stdBasis 3) (hChords 3).2
  simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue, hcEq]
    at hBOne hCZero hBZero hCTwo hBTwo hCThree hBThree
  norm_num at hBOne hCZero hBZero hCTwo hBTwo hCThree hBThree
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Polar Determinant Obstruction at `t = 1/4` (`256 / 189 > 1`)**:
No symmetric contact matrix at `t = 1/4` admits a Subcase-2b polar certificate. -/
theorem not_hasSubcaseTwoBPolarCertificate_quarter_symmetric
    {c : Fin 4 → (Fin 4 → ℝ)}
    (hcSym : ∀ j k : Fin 4, k ≠ j → c j k = (1 / 4 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  rintro ⟨hcTop, _, _, PointPool, PolarPool, hCube, hChords, _, hMaxDet, _, _, hBlocks⟩
  obtain ⟨hDirOne, hDirSeventeen, hDirFortyOne, _, _, hDirSixtyEight, hDirSeventyFour⟩ :=
    symmetric_contactQuarterDir_selected hcTop hcSym
  have hcEq := symmetric_contact_coord hcTop hcSym
  -- Extract the 5 forced blocking polar vectors.
  obtain ⟨uCorner, huCornerMem, yCorner, hyCornerMem, hSupCorner, hDirCorner, hWidCorner⟩ :=
    hBlocks 0 ⟨1, by decide⟩
  obtain ⟨uEdge, huEdgeMem, yEdge, hyEdgeMem, hSupEdge, hDirEdge, hWidEdge⟩ :=
    hBlocks 0 ⟨41, by decide⟩
  obtain ⟨uAdjFirst, huAdjFirstMem, yAdjFirst, hyAdjFirstMem, hSupAdjFirst, hDirAdjFirst,
    hWidAdjFirst⟩ := hBlocks 0 ⟨68, by decide⟩
  obtain ⟨uAdjSecond, huAdjSecondMem, yAdjSecond, hyAdjSecondMem, hSupAdjSecond, hDirAdjSecond,
    hWidAdjSecond⟩ := hBlocks 0 ⟨74, by decide⟩
  obtain ⟨uTipOne, _, yTipOne, _, hSupTipOne, hDirTipOne, hWidTipOne⟩ :=
    hBlocks 1 ⟨17, by decide⟩
  -- Ray uniqueness for all 5 vectors via Farkas linear combination.
  have hRayCorner : uCorner 1 = uCorner 0 ∧ uCorner 2 = uCorner 0 ∧ uCorner 3 = uCorner 0 := by
    have hV := symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupCorner
    rw [hDirOne, Fin.sum_univ_four] at hDirCorner
    dsimp at hDirCorner; norm_num at hV hDirCorner
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ := hV
    exact ⟨by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirCorner],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirCorner],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirCorner]⟩
  have hRayEdge : uEdge 1 = uEdge 0 ∧ uEdge 2 = uEdge 0 ∧ uEdge 3 = -3 * uEdge 0 := by
    have hV := symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupEdge
    rw [hDirFortyOne, Fin.sum_univ_four] at hDirEdge
    dsimp at hDirEdge; norm_num at hV hDirEdge
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ := hV
    exact ⟨by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirEdge],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirEdge],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirEdge]⟩
  have hRayAdjFirst :
      uAdjFirst 1 = -3 * uAdjFirst 0 ∧ uAdjFirst 2 = uAdjFirst 0 ∧ uAdjFirst 3 = uAdjFirst 0 := by
    have hV := symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupAdjFirst
    rw [hDirSixtyEight, Fin.sum_univ_four] at hDirAdjFirst
    dsimp at hDirAdjFirst; norm_num at hV hDirAdjFirst
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ := hV
    exact ⟨by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirAdjFirst],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirAdjFirst],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirAdjFirst]⟩
  have hRayAdjSecond :
      uAdjSecond 1 = uAdjSecond 0 ∧ uAdjSecond 2 = -3 * uAdjSecond 0 ∧
        uAdjSecond 3 = uAdjSecond 0 := by
    have hV := symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupAdjSecond
    rw [hDirSeventyFour, Fin.sum_univ_four] at hDirAdjSecond
    dsimp at hDirAdjSecond; norm_num at hV hDirAdjSecond
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ := hV
    exact ⟨by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirAdjSecond],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirAdjSecond],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirAdjSecond]⟩
  have hRayTipOne :
      uTipOne 0 = -3 * uTipOne 1 ∧ uTipOne 2 = uTipOne 1 ∧ uTipOne 3 = uTipOne 1 := by
    have hV := symmetric_tipOne_chord_inequalities hcTop hcSym hChords hSupTipOne
    rw [hDirSeventeen, Fin.sum_univ_four] at hDirTipOne
    dsimp at hDirTipOne; norm_num at hV hDirTipOne
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ := hV
    exact ⟨by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirTipOne],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirTipOne],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirTipOne]⟩
  -- `4 / 7 ≤ uCorner 0` from `yCorner ∈ [0, 1]^4`.
  have hCornerLower : (4 / 7 : ℝ) ≤ uCorner 0 := by
    have hNonneg := (symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupCorner).1
    have hyZ := (hCube yCorner hyCornerMem 0).1
    have hyO := (hCube yCorner hyCornerMem 1).1
    have hyTw := (hCube yCorner hyCornerMem 2).1
    have hyTh := (hCube yCorner hyCornerMem 3).1
    simp only [Fin.sum_univ_four, Fin.isValue, hcEq,
      hRayCorner.1, hRayCorner.2.1, hRayCorner.2.2] at hWidCorner
    norm_num at hWidCorner
    nlinarith only [hNonneg, hyZ, hyO, hyTw, hyTh, hWidCorner]
  -- Strict positivity of the lead coordinates of the four `(1, 1, 1, -3)`-type rays, yielding
  -- the four halfspace inequalities `ray · y ≤ 3/4` across `PointPool`.
  have hHalfEdge : ∀ y ∈ PointPool, y 0 + y 1 + y 2 - 3 * y 3 ≤ 3 / 4 := by
    have hNonneg := (symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupEdge).1
    have hPos : 0 < uEdge 0 := by
      refine lt_of_le_of_ne hNonneg fun hZero => ?_
      simp only [Fin.sum_univ_four, Fin.isValue, hRayEdge.1, hRayEdge.2.1, hRayEdge.2.2,
        ← hZero] at hWidEdge
      norm_num at hWidEdge
    intro y hy
    have hSup := hSupEdge y hy
    simp only [Fin.sum_univ_four, Fin.isValue, hcEq,
      hRayEdge.1, hRayEdge.2.1, hRayEdge.2.2] at hSup
    norm_num at hSup
    nlinarith only [hPos, hSup]
  have hHalfAdjFirst : ∀ y ∈ PointPool, y 0 - 3 * y 1 + y 2 + y 3 ≤ 3 / 4 := by
    have hNonneg := (symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupAdjFirst).1
    have hPos : 0 < uAdjFirst 0 := by
      refine lt_of_le_of_ne hNonneg fun hZero => ?_
      simp only [Fin.sum_univ_four, Fin.isValue, hRayAdjFirst.1, hRayAdjFirst.2.1,
        hRayAdjFirst.2.2, ← hZero] at hWidAdjFirst
      norm_num at hWidAdjFirst
    intro y hy
    have hSup := hSupAdjFirst y hy
    simp only [Fin.sum_univ_four, Fin.isValue, hcEq,
      hRayAdjFirst.1, hRayAdjFirst.2.1, hRayAdjFirst.2.2] at hSup
    norm_num at hSup
    nlinarith only [hPos, hSup]
  have hHalfAdjSecond : ∀ y ∈ PointPool, y 0 + y 1 - 3 * y 2 + y 3 ≤ 3 / 4 := by
    have hNonneg := (symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupAdjSecond).1
    have hPos : 0 < uAdjSecond 0 := by
      refine lt_of_le_of_ne hNonneg fun hZero => ?_
      simp only [Fin.sum_univ_four, Fin.isValue, hRayAdjSecond.1, hRayAdjSecond.2.1,
        hRayAdjSecond.2.2, ← hZero] at hWidAdjSecond
      norm_num at hWidAdjSecond
    intro y hy
    have hSup := hSupAdjSecond y hy
    simp only [Fin.sum_univ_four, Fin.isValue, hcEq,
      hRayAdjSecond.1, hRayAdjSecond.2.1, hRayAdjSecond.2.2] at hSup
    norm_num at hSup
    nlinarith only [hPos, hSup]
  have hHalfTipOne : ∀ y ∈ PointPool, -3 * y 0 + y 1 + y 2 + y 3 ≤ 3 / 4 := by
    have hNonneg := (symmetric_tipOne_chord_inequalities hcTop hcSym hChords hSupTipOne).1
    have hPos : 0 < uTipOne 1 := by
      refine lt_of_le_of_ne hNonneg fun hZero => ?_
      simp only [Fin.sum_univ_four, Fin.isValue, hRayTipOne.1, hRayTipOne.2.1,
        hRayTipOne.2.2, ← hZero] at hWidTipOne
      norm_num at hWidTipOne
    intro y hy
    have hSup := hSupTipOne y hy
    simp only [Fin.sum_univ_four, Fin.isValue, hcEq,
      hRayTipOne.1, hRayTipOne.2.1, hRayTipOne.2.2] at hSup
    norm_num at hSup
    nlinarith only [hPos, hSup]
  -- Adding three complementary halfspace bounds gives `width ≤ 3`, hence `1 / 3 ≤ u 0`.
  have hEdgeLower : (1 / 3 : ℝ) ≤ uEdge 0 := by
    have hNonneg := (symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupEdge).1
    have hA := hHalfAdjFirst yEdge hyEdgeMem
    have hB := hHalfAdjSecond yEdge hyEdgeMem
    have hC := hHalfTipOne yEdge hyEdgeMem
    simp only [Fin.sum_univ_four, Fin.isValue, hcEq,
      hRayEdge.1, hRayEdge.2.1, hRayEdge.2.2] at hWidEdge
    norm_num at hWidEdge
    nlinarith only [hNonneg, hA, hB, hC, hWidEdge]
  have hAdjFirstLower : (1 / 3 : ℝ) ≤ uAdjFirst 0 := by
    have hNonneg := (symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupAdjFirst).1
    have hA := hHalfEdge yAdjFirst hyAdjFirstMem
    have hB := hHalfAdjSecond yAdjFirst hyAdjFirstMem
    have hC := hHalfTipOne yAdjFirst hyAdjFirstMem
    simp only [Fin.sum_univ_four, Fin.isValue, hcEq,
      hRayAdjFirst.1, hRayAdjFirst.2.1, hRayAdjFirst.2.2] at hWidAdjFirst
    norm_num at hWidAdjFirst
    nlinarith only [hNonneg, hA, hB, hC, hWidAdjFirst]
  have hAdjSecondLower : (1 / 3 : ℝ) ≤ uAdjSecond 0 := by
    have hNonneg := (symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupAdjSecond).1
    have hA := hHalfEdge yAdjSecond hyAdjSecondMem
    have hB := hHalfAdjFirst yAdjSecond hyAdjSecondMem
    have hC := hHalfTipOne yAdjSecond hyAdjSecondMem
    simp only [Fin.sum_univ_four, Fin.isValue, hcEq,
      hRayAdjSecond.1, hRayAdjSecond.2.1, hRayAdjSecond.2.2] at hWidAdjSecond
    norm_num at hWidAdjSecond
    nlinarith only [hNonneg, hA, hB, hC, hWidAdjSecond]
  -- Evaluate the `4 × 4` determinant: `|det| = 64 * uCorner 0 * uEdge 0 * uAdjFirst 0 * uAdjSecond 0 ≥ 256 / 189 > 1`.
  have hDetMax : |(Matrix.of ![uCorner, uEdge, uAdjFirst, uAdjSecond]).det| ≤ 1 := by
    refine hMaxDet ![uCorner, uEdge, uAdjFirst, uAdjSecond] fun idx => ?_
    fin_cases idx <;> assumption
  have hDetEval : (Matrix.of ![uCorner, uEdge, uAdjFirst, uAdjSecond]).det =
      -64 * (uCorner 0 * uEdge 0 * uAdjFirst 0 * uAdjSecond 0) := by
    rw [det_four_rows_eq]; dsimp [detThreeCols]
    rw [hRayCorner.1, hRayCorner.2.1, hRayCorner.2.2,
      hRayEdge.1, hRayEdge.2.1, hRayEdge.2.2,
      hRayAdjFirst.1, hRayAdjFirst.2.1, hRayAdjFirst.2.2,
      hRayAdjSecond.1, hRayAdjSecond.2.1, hRayAdjSecond.2.2]
    ring
  rw [hDetEval] at hDetMax
  have hPairFirst : (4 / 21 : ℝ) ≤ uCorner 0 * uEdge 0 := by
    nlinarith only [hCornerLower, hEdgeLower]
  have hPairSecond : (1 / 9 : ℝ) ≤ uAdjFirst 0 * uAdjSecond 0 := by
    nlinarith only [hAdjFirstLower, hAdjSecondLower]
  have hProdGe : (4 / 189 : ℝ) ≤ uCorner 0 * uEdge 0 * uAdjFirst 0 * uAdjSecond 0 := by
    have hSub : (4 / 189 : ℝ) ≤ (uCorner 0 * uEdge 0) * (uAdjFirst 0 * uAdjSecond 0) := by
      nlinarith only [hPairFirst, hPairSecond]
    linarith only [hSub]
  have hDetLo := (abs_le.mp hDetMax).1
  linarith only [hProdGe, hDetLo]

/-- **Polar Determinant Obstruction at `t = 1/3` (`27 / 16 > 1`)**:
No symmetric contact matrix at `t = 1/3` admits a Subcase-2b polar certificate. -/
theorem not_hasSubcaseTwoBPolarCertificate_third_symmetric
    {c : Fin 4 → (Fin 4 → ℝ)}
    (hcSym : ∀ j k : Fin 4, k ≠ j → c j k = (1 / 3 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  rintro ⟨hcTop, _, _, PointPool, PolarPool, _, hChords, _, hMaxDet, _, _, hBlocks⟩
  obtain ⟨_, hDirSeventeen, hDirFortyOne, hDirFortyNine, hDirFiftyFour, hDirSixtyEight,
    hDirSeventyFour⟩ := symmetric_contactQuarterDir_selected hcTop hcSym
  have hcEq := symmetric_contact_coord hcTop hcSym
  obtain ⟨uEdge, huEdgeMem, yEdge, hyEdgeMem, hSupEdge, hDirEdge, hWidEdge⟩ :=
    hBlocks 0 ⟨41, by decide⟩
  obtain ⟨uAdjFirst, huAdjFirstMem, yAdjFirst, hyAdjFirstMem, hSupAdjFirst, hDirAdjFirst,
    hWidAdjFirst⟩ := hBlocks 0 ⟨68, by decide⟩
  obtain ⟨uAdjSecond, huAdjSecondMem, yAdjSecond, hyAdjSecondMem, hSupAdjSecond, hDirAdjSecond,
    hWidAdjSecond⟩ := hBlocks 0 ⟨74, by decide⟩
  obtain ⟨uTipOne, huTipOneMem, yTipOne, hyTipOneMem, hSupTipOne, hDirTipOne, hWidTipOne⟩ :=
    hBlocks 1 ⟨17, by decide⟩
  obtain ⟨uDiagZero, _, _, _, hSupDiagZero, hDirDiagZero, hWidDiagZero⟩ :=
    hBlocks 0 ⟨54, by decide⟩
  obtain ⟨uDiagOne, _, _, _, hSupDiagOne, hDirDiagOne, hWidDiagOne⟩ :=
    hBlocks 1 ⟨49, by decide⟩
  have hRayEdge : uEdge 1 = uEdge 0 ∧ uEdge 2 = uEdge 0 ∧ uEdge 3 = -2 * uEdge 0 := by
    have hV := symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupEdge
    rw [hDirFortyOne, Fin.sum_univ_four] at hDirEdge
    dsimp at hDirEdge; norm_num at hV hDirEdge
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ := hV
    exact ⟨by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirEdge],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirEdge],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirEdge]⟩
  have hRayAdjFirst :
      uAdjFirst 1 = -2 * uAdjFirst 0 ∧ uAdjFirst 2 = uAdjFirst 0 ∧ uAdjFirst 3 = uAdjFirst 0 := by
    have hV := symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupAdjFirst
    rw [hDirSixtyEight, Fin.sum_univ_four] at hDirAdjFirst
    dsimp at hDirAdjFirst; norm_num at hV hDirAdjFirst
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ := hV
    exact ⟨by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirAdjFirst],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirAdjFirst],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirAdjFirst]⟩
  have hRayAdjSecond :
      uAdjSecond 1 = uAdjSecond 0 ∧ uAdjSecond 2 = -2 * uAdjSecond 0 ∧
        uAdjSecond 3 = uAdjSecond 0 := by
    have hV := symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupAdjSecond
    rw [hDirSeventyFour, Fin.sum_univ_four] at hDirAdjSecond
    dsimp at hDirAdjSecond; norm_num at hV hDirAdjSecond
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ := hV
    exact ⟨by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirAdjSecond],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirAdjSecond],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirAdjSecond]⟩
  have hRayTipOne :
      uTipOne 0 = -2 * uTipOne 1 ∧ uTipOne 2 = uTipOne 1 ∧ uTipOne 3 = uTipOne 1 := by
    have hV := symmetric_tipOne_chord_inequalities hcTop hcSym hChords hSupTipOne
    rw [hDirSeventeen, Fin.sum_univ_four] at hDirTipOne
    dsimp at hDirTipOne; norm_num at hV hDirTipOne
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ := hV
    exact ⟨by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirTipOne],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirTipOne],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirTipOne]⟩
  have hRayDiagZero :
      uDiagZero 1 = -2 * uDiagZero 0 ∧ uDiagZero 2 = uDiagZero 0 ∧
        uDiagZero 3 = -2 * uDiagZero 0 := by
    have hV := symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupDiagZero
    rw [hDirFiftyFour, Fin.sum_univ_four] at hDirDiagZero
    dsimp at hDirDiagZero; norm_num at hV hDirDiagZero
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ := hV
    exact ⟨by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirDiagZero],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirDiagZero],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirDiagZero]⟩
  have hRayDiagOne :
      uDiagOne 0 = -2 * uDiagOne 1 ∧ uDiagOne 2 = -2 * uDiagOne 1 ∧ uDiagOne 3 = uDiagOne 1 := by
    have hV := symmetric_tipOne_chord_inequalities hcTop hcSym hChords hSupDiagOne
    rw [hDirFortyNine, Fin.sum_univ_four] at hDirDiagOne
    dsimp at hDirDiagOne; norm_num at hV hDirDiagOne
    obtain ⟨hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo⟩ := hV
    exact ⟨by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirDiagOne],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirDiagOne],
           by linarith only [hLead, hAHi, hALo, hBHi, hBLo, hCHi, hCLo, hDirDiagOne]⟩
  -- Deduce the 6 halfspace bounds across `PointPool`.
  have hHalfEdge : ∀ y ∈ PointPool, y 0 + y 1 + y 2 - 2 * y 3 ≤ 1 := by
    have hNonneg := (symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupEdge).1
    have hPos : 0 < uEdge 0 := by
      refine lt_of_le_of_ne hNonneg fun hZero => ?_
      simp only [Fin.sum_univ_four, Fin.isValue, hRayEdge.1, hRayEdge.2.1, hRayEdge.2.2,
        ← hZero] at hWidEdge
      norm_num at hWidEdge
    intro y hy
    have hSup := hSupEdge y hy
    simp only [Fin.sum_univ_four, Fin.isValue, hcEq,
      hRayEdge.1, hRayEdge.2.1, hRayEdge.2.2] at hSup
    norm_num at hSup; nlinarith only [hPos, hSup]
  have hHalfAdjFirst : ∀ y ∈ PointPool, y 0 - 2 * y 1 + y 2 + y 3 ≤ 1 := by
    have hNonneg := (symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupAdjFirst).1
    have hPos : 0 < uAdjFirst 0 := by
      refine lt_of_le_of_ne hNonneg fun hZero => ?_
      simp only [Fin.sum_univ_four, Fin.isValue, hRayAdjFirst.1, hRayAdjFirst.2.1,
        hRayAdjFirst.2.2, ← hZero] at hWidAdjFirst
      norm_num at hWidAdjFirst
    intro y hy
    have hSup := hSupAdjFirst y hy
    simp only [Fin.sum_univ_four, Fin.isValue, hcEq,
      hRayAdjFirst.1, hRayAdjFirst.2.1, hRayAdjFirst.2.2] at hSup
    norm_num at hSup; nlinarith only [hPos, hSup]
  have hHalfAdjSecond : ∀ y ∈ PointPool, y 0 + y 1 - 2 * y 2 + y 3 ≤ 1 := by
    have hNonneg := (symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupAdjSecond).1
    have hPos : 0 < uAdjSecond 0 := by
      refine lt_of_le_of_ne hNonneg fun hZero => ?_
      simp only [Fin.sum_univ_four, Fin.isValue, hRayAdjSecond.1, hRayAdjSecond.2.1,
        hRayAdjSecond.2.2, ← hZero] at hWidAdjSecond
      norm_num at hWidAdjSecond
    intro y hy
    have hSup := hSupAdjSecond y hy
    simp only [Fin.sum_univ_four, Fin.isValue, hcEq,
      hRayAdjSecond.1, hRayAdjSecond.2.1, hRayAdjSecond.2.2] at hSup
    norm_num at hSup; nlinarith only [hPos, hSup]
  have hHalfTipOne : ∀ y ∈ PointPool, -2 * y 0 + y 1 + y 2 + y 3 ≤ 1 := by
    have hNonneg := (symmetric_tipOne_chord_inequalities hcTop hcSym hChords hSupTipOne).1
    have hPos : 0 < uTipOne 1 := by
      refine lt_of_le_of_ne hNonneg fun hZero => ?_
      simp only [Fin.sum_univ_four, Fin.isValue, hRayTipOne.1, hRayTipOne.2.1,
        hRayTipOne.2.2, ← hZero] at hWidTipOne
      norm_num at hWidTipOne
    intro y hy
    have hSup := hSupTipOne y hy
    simp only [Fin.sum_univ_four, Fin.isValue, hcEq,
      hRayTipOne.1, hRayTipOne.2.1, hRayTipOne.2.2] at hSup
    norm_num at hSup; nlinarith only [hPos, hSup]
  have hHalfDiagZero : ∀ y ∈ PointPool, y 0 - 2 * y 1 + y 2 - 2 * y 3 ≤ 0 := by
    have hNonneg := (symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupDiagZero).1
    have hPos : 0 < uDiagZero 0 := by
      refine lt_of_le_of_ne hNonneg fun hZero => ?_
      simp only [Fin.sum_univ_four, Fin.isValue, hRayDiagZero.1, hRayDiagZero.2.1,
        hRayDiagZero.2.2, ← hZero] at hWidDiagZero
      norm_num at hWidDiagZero
    intro y hy
    have hSup := hSupDiagZero y hy
    simp only [Fin.sum_univ_four, Fin.isValue, hcEq,
      hRayDiagZero.1, hRayDiagZero.2.1, hRayDiagZero.2.2] at hSup
    norm_num at hSup; nlinarith only [hPos, hSup]
  have hHalfDiagOne : ∀ y ∈ PointPool, -2 * y 0 + y 1 - 2 * y 2 + y 3 ≤ 0 := by
    have hNonneg := (symmetric_tipOne_chord_inequalities hcTop hcSym hChords hSupDiagOne).1
    have hPos : 0 < uDiagOne 1 := by
      refine lt_of_le_of_ne hNonneg fun hZero => ?_
      simp only [Fin.sum_univ_four, Fin.isValue, hRayDiagOne.1, hRayDiagOne.2.1,
        hRayDiagOne.2.2, ← hZero] at hWidDiagOne
      norm_num at hWidDiagOne
    intro y hy
    have hSup := hSupDiagOne y hy
    simp only [Fin.sum_univ_four, Fin.isValue, hcEq,
      hRayDiagOne.1, hRayDiagOne.2.1, hRayDiagOne.2.2] at hSup
    norm_num at hSup; nlinarith only [hPos, hSup]
  -- Pairwise halfspace sums give `width ≤ 2` (`1 / 2 ≤ lead coord`) on all four `[1, 1, 1, -2]` rays.
  have hEdgeLower : (1 / 2 : ℝ) ≤ uEdge 0 := by
    have hNonneg := (symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupEdge).1
    have hA := hHalfDiagOne yEdge hyEdgeMem
    have hB := hHalfAdjFirst yEdge hyEdgeMem
    simp only [Fin.sum_univ_four, Fin.isValue, hcEq,
      hRayEdge.1, hRayEdge.2.1, hRayEdge.2.2] at hWidEdge
    norm_num at hWidEdge; nlinarith only [hNonneg, hA, hB, hWidEdge]
  have hAdjFirstLower : (1 / 2 : ℝ) ≤ uAdjFirst 0 := by
    have hNonneg := (symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupAdjFirst).1
    have hA := hHalfDiagOne yAdjFirst hyAdjFirstMem
    have hB := hHalfEdge yAdjFirst hyAdjFirstMem
    simp only [Fin.sum_univ_four, Fin.isValue, hcEq,
      hRayAdjFirst.1, hRayAdjFirst.2.1, hRayAdjFirst.2.2] at hWidAdjFirst
    norm_num at hWidAdjFirst; nlinarith only [hNonneg, hA, hB, hWidAdjFirst]
  have hAdjSecondLower : (1 / 2 : ℝ) ≤ uAdjSecond 0 := by
    have hNonneg := (symmetric_tipZero_chord_inequalities hcTop hcSym hChords hSupAdjSecond).1
    have hA := hHalfDiagZero yAdjSecond hyAdjSecondMem
    have hB := hHalfTipOne yAdjSecond hyAdjSecondMem
    simp only [Fin.sum_univ_four, Fin.isValue, hcEq,
      hRayAdjSecond.1, hRayAdjSecond.2.1, hRayAdjSecond.2.2] at hWidAdjSecond
    norm_num at hWidAdjSecond; nlinarith only [hNonneg, hA, hB, hWidAdjSecond]
  have hTipOneLower : (1 / 2 : ℝ) ≤ uTipOne 1 := by
    have hNonneg := (symmetric_tipOne_chord_inequalities hcTop hcSym hChords hSupTipOne).1
    have hA := hHalfDiagZero yTipOne hyTipOneMem
    have hB := hHalfAdjSecond yTipOne hyTipOneMem
    simp only [Fin.sum_univ_four, Fin.isValue, hcEq,
      hRayTipOne.1, hRayTipOne.2.1, hRayTipOne.2.2] at hWidTipOne
    norm_num at hWidTipOne; nlinarith only [hNonneg, hA, hB, hWidTipOne]
  -- Evaluate the `4 × 4` determinant: `|det| = 27 * α_1 * α_2 * α_3 * α_4 ≥ 27 / 16 > 1`.
  have hDetMax : |(Matrix.of ![uTipOne, uAdjFirst, uAdjSecond, uEdge]).det| ≤ 1 := by
    refine hMaxDet ![uTipOne, uAdjFirst, uAdjSecond, uEdge] fun idx => ?_
    fin_cases idx <;> assumption
  have hDetEval : (Matrix.of ![uTipOne, uAdjFirst, uAdjSecond, uEdge]).det =
      -27 * (uTipOne 1 * uAdjFirst 0 * uAdjSecond 0 * uEdge 0) := by
    rw [det_four_rows_eq]; dsimp [detThreeCols]
    rw [hRayTipOne.1, hRayTipOne.2.1, hRayTipOne.2.2,
      hRayAdjFirst.1, hRayAdjFirst.2.1, hRayAdjFirst.2.2,
      hRayAdjSecond.1, hRayAdjSecond.2.1, hRayAdjSecond.2.2,
      hRayEdge.1, hRayEdge.2.1, hRayEdge.2.2]
    ring
  rw [hDetEval] at hDetMax
  have hPairFirst : (1 / 4 : ℝ) ≤ uTipOne 1 * uAdjFirst 0 := by
    nlinarith only [hTipOneLower, hAdjFirstLower]
  have hPairSecond : (1 / 4 : ℝ) ≤ uAdjSecond 0 * uEdge 0 := by
    nlinarith only [hAdjSecondLower, hEdgeLower]
  have hProdGe : (1 / 16 : ℝ) ≤ uTipOne 1 * uAdjFirst 0 * uAdjSecond 0 * uEdge 0 := by
    have hSub : (1 / 16 : ℝ) ≤ (uTipOne 1 * uAdjFirst 0) * (uAdjSecond 0 * uEdge 0) := by
      nlinarith only [hPairFirst, hPairSecond]
    linarith only [hSub]
  have hDetLo := (abs_le.mp hDetMax).1
  linarith only [hProdGe, hDetLo]

/-- Helper assembling a `HasSubcaseTwoBPolarCertificate c` whenever a Case-2 body evades both
Subcase-2a shared illumination and Free-Tip nominal quarter-box illumination. -/
private theorem polarCertificate_of_evasion {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a c : Fin 4 → (Fin 4 → ℝ)}
    (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hNoShared : ∀ i j : Fin 4, i ≠ j → ∃ w ∈ DiffPolar K, 1 ≤ ∑ k : Fin 4, w k * (c i k - c j k))
    (hNoFree : ∀ (i : Fin 4) (m : Fin 88), ¬ Illuminates K (nominalQuarterBoxDir a m) (c i)) :
    HasSubcaseTwoBPolarCertificate c := by
  have haEq : ∀ k : Fin 4, a k = c k - stdBasis k :=
    chord_basepoint_eq_contact_sub_stdBasis hcube ha hcUniq
  have hcSubMem : ∀ k : Fin 4, c k - stdBasis k ∈ K := by
    intro k; rw [← haEq k]; exact (ha k).1
  refine ⟨hcTop, hcRel, fun i j hij => ?_,
    K, DiffPolar K, hcube, fun k => ⟨hcMem k, hcSubMem k⟩,
    fun w hw x hx y hy => hw x hx y hy, hMaxDet,
    fun k => stdBasis_mem_diffPolar_of_unitCube hcube k,
    fun i j hij => ?_, fun i m => ?_⟩
  · by_contra hLt
    have hNotShared : ¬ ∃ d : Fin 4 → ℝ, d ≠ 0 ∧
        Illuminates K d (c i) ∧ Illuminates K d (c j) := by
      rw [shared_tip_direction_iff_polar_lt_one hcomp hconv hint (hcMem i) (hcMem j)]
      intro hAllLt
      obtain ⟨w, hwMem, hwGe⟩ := hNoShared i j hij
      linarith [hAllLt w hwMem]
    exact hNotShared (shared_tip_direction_of_manhattan_lt_one hcomp hconv hint ha
      (hcMem i) (hcMem j) (not_le.mp hLt))
  · obtain ⟨w, hwMem, hwGe⟩ := hNoShared i j hij
    have hwLe : (∑ k : Fin 4, w k * (c i k - c j k)) ≤ 1 :=
      (abs_le.mp (hwMem (c i) (hcMem i) (c j) (hcMem j))).2
    exact ⟨w, hwMem, le_antisymm hwLe hwGe⟩
  · have hNotIllum : ¬ Illuminates K (contactQuarterDir c m) (c i) := by
      rw [← nominalQuarterBoxDir_eq_contactQuarterDir haEq m]
      exact hNoFree i m
    exact exists_blocking_diffPolar_of_not_illuminates hcomp hconv hint (hcMem i) hNotIllum

/-- **Complete Unconditional `H_4 ≤ 91` for All Symmetric-Contact Case-2 Bodies**:
Every Case-2 normalized maximum-determinant body `K ⊆ [0, 1]^4` whose four exceptional upper
contacts have symmetric off-diagonal entries (`∀ j k, k ≠ j → c j k = t`, across ALL `t ∈ (0, 1)`)
is covered by `91` smaller positive homothets. -/
theorem coveredBySmallerHomothets_ninety_one_of_symmetric_contacts {K : Set (Fin 4 → ℝ)}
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
    (hcSym : ∀ j k : Fin 4, k ≠ j → c j k = t) :
    CoveredBySmallerHomothets K 91 := by
  classical
  have htBounds : 0 < t ∧ t < 1 := by
    have hRel := hcRel 0 1 (by decide)
    rwa [hcSym 0 1 (by decide)] at hRel
  have haEq : ∀ k : Fin 4, a k = c k - stdBasis k :=
    chord_basepoint_eq_contact_sub_stdBasis hcube ha hcUniq
  have hcSubMem : ∀ k : Fin 4, c k - stdBasis k ∈ K := by
    intro k; rw [← haEq k]; exact (ha k).1
  rcases lt_trichotomy t (1 / 4 : ℝ) with htLtQuarter | rfl | htGtQuarter
  · -- Regime 1: `t ∈ (0, 1/4)` -> Outer-corner contact theorem.
    exact coveredBySmallerHomothets_ninety_one_of_outer_corner_contact
      hcomp hconv hint hcube ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
      (i := 0) (fun k hkZero => Or.inl (by rw [hcSym 0 k hkZero]; exact htLtQuarter))
  · -- Regime 2: `t = 1/4` -> `256 / 189 > 1` polar determinant obstruction.
    by_cases hShared : ∃ iPair : Fin 4, ∃ jPair : Fin 4, iPair ≠ jPair ∧
        ∀ w ∈ DiffPolar K, (∑ k : Fin 4, w k * (c iPair k - c jPair k)) < 1
    · obtain ⟨iPair, jPair, hnePair, hPolarLt⟩ := hShared
      exact coveredBySmallerHomothets_ninety_one_of_shared_tip
        hcomp hconv hint hcube ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone hnePair hPolarLt
    · by_cases hFree : ∃ iFree : Fin 4, ∃ mFree : Fin 88,
          Illuminates K (nominalQuarterBoxDir a mFree) (c iFree)
      · obtain ⟨iFree, mFree, hFreeIllum⟩ := hFree
        exact coveredBySmallerHomothets_ninety_one_of_free_tip
          hcomp hconv hint hcube ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone hFreeIllum
      · push Not at hShared hFree
        exact False.elim (not_hasSubcaseTwoBPolarCertificate_quarter_symmetric hcSym
          (polarCertificate_of_evasion hcomp hconv hint hcube hMaxDet ha hcMem hcTop hcRel hcUniq
            hShared hFree))
  · rcases lt_trichotomy t (1 / 3 : ℝ) with htLtThird | rfl | htGtThird
    · -- Regime 3: `t ∈ (1/4, 1/3)` -> Adjacent-face box `m = 68` illuminates `c 0`.
      have hIllum : Illuminates K (nominalQuarterBoxDir a ⟨68, by decide⟩) (c 0) := by
        rw [nominalQuarterBoxDir_eq_contactQuarterDir haEq]
        exact illuminates_symmetric_quarter_to_third hconv hcMem hcSubMem hcTop hcSym
          htGtQuarter htLtThird
      exact coveredBySmallerHomothets_ninety_one_of_free_tip
        hcomp hconv hint hcube ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone hIllum
    · -- Regime 4: `t = 1/3` -> `27 / 16 > 1` polar determinant obstruction.
      by_cases hShared : ∃ iPair : Fin 4, ∃ jPair : Fin 4, iPair ≠ jPair ∧
          ∀ w ∈ DiffPolar K, (∑ k : Fin 4, w k * (c iPair k - c jPair k)) < 1
      · obtain ⟨iPair, jPair, hnePair, hPolarLt⟩ := hShared
        exact coveredBySmallerHomothets_ninety_one_of_shared_tip
          hcomp hconv hint hcube ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone hnePair hPolarLt
      · by_cases hFree : ∃ iFree : Fin 4, ∃ mFree : Fin 88,
            Illuminates K (nominalQuarterBoxDir a mFree) (c iFree)
        · obtain ⟨iFree, mFree, hFreeIllum⟩ := hFree
          exact coveredBySmallerHomothets_ninety_one_of_free_tip
            hcomp hconv hint hcube ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone hFreeIllum
        · push Not at hShared hFree
          exact False.elim (not_hasSubcaseTwoBPolarCertificate_third_symmetric hcSym
            (polarCertificate_of_evasion hcomp hconv hint hcube hMaxDet ha hcMem hcTop hcRel hcUniq
              hShared hFree))
    · rcases lt_trichotomy t (1 / 2 : ℝ) with htLtHalf | rfl | htGtHalf
      · -- Regime 5: `t ∈ (1/3, 1/2)` -> Diagonal-face box `m = 54` illuminates `c 0`.
        have hIllum : Illuminates K (nominalQuarterBoxDir a ⟨54, by decide⟩) (c 0) := by
          rw [nominalQuarterBoxDir_eq_contactQuarterDir haEq]
          exact illuminates_symmetric_third_to_half hconv hcMem hcSubMem hcTop hcSym
            htGtThird htLtHalf
        exact coveredBySmallerHomothets_ninety_one_of_free_tip
          hcomp hconv hint hcube ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone hIllum
      · -- Regime 6: `t = 1/2` -> 12-dimensional open midpoint-hypercube theorem (`6/5 > 1`).
        exact coveredBySmallerHomothets_ninety_one_near_midpoint
          hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
          (fun j k hkj => by rw [hcSym j k hkj]; norm_num)
      · -- Regime 7: `t ∈ (1/2, 1)` -> Subcase 2a (`‖c 0 - c 1‖₁ = 2(1 - t) < 1`).
        have hManhattanLt : (∑ k : Fin 4, |c 0 k - c 1 k|) < 1 := by
          have hcEq := symmetric_contact_coord hcTop hcSym
          rw [Fin.sum_univ_four]
          simp only [Fin.isValue, hcEq]
          norm_num
          rw [abs_of_pos (by linarith [htBounds.2]), abs_of_neg (by linarith [htBounds.2])]
          linarith
        have hSharedEx := shared_tip_direction_of_manhattan_lt_one
          hcomp hconv hint ha (hcMem 0) (hcMem 1) hManhattanLt
        have hPolarLt := (shared_tip_direction_iff_polar_lt_one
          hcomp hconv hint (hcMem 0) (hcMem 1)).mp hSharedEx
        exact coveredBySmallerHomothets_ninety_one_of_shared_tip
          hcomp hconv hint hcube ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
          (by decide : (0 : Fin 4) ≠ 1) hPolarLt

end TruthMines.HadwigerCoveringFourDim
