import TruthMines.HadwigerCoveringFourDim.MaxDetWidthFrame
import TruthMines.HadwigerCoveringFourDim.StrictTwoSkeletonCover

/-!
# Partial Orthotope Retreat, Unconditional `H_4 ≤ 92`, and Case-2 Reductions to `H_4 ≤ 91`

This module combines the extreme maximum-determinant width frame (`MaxDetWidthFrame`),
2-skeleton-to-orthotope facet filling (`SkeletonFacetFilling`), the 64-fold symmetric 88-box
quarter-grid cover (`SymmetricQuarterBoxCover`), and the 89-box strict dyadic cover
(`StrictTwoSkeletonCover`) to establish:

1. **Polar Duality for Shared Tip Illumination (`shared_tip_direction_iff_polar_lt_one`)**:
   Two points `cFirst, cSecond ∈ K` of a compact convex body `K ⊆ ℝ^4` with nonempty interior
   share a common illuminating direction `d ≠ 0` if and only if
   `∀ w ∈ DiffPolar K, ∑ k, w k * (cFirst k - cSecond k) < 1` (in particular whenever
   `K ⊆ [0, 1]^4` has four axis-parallel unit chords and `∑ k, |cFirst k - cSecond k| < 1`).
2. **Selective Partial-Retreat Engine (`exists_partial_retreat_decomposition`)**:
   Retreating *only* the subset `E ⊆ Fin 4` of exceptional upper facets `{x_j = 1}` by
   sufficiently small `δ > 0` keeps every unretreated facet contact set inside `Q_r` while
   producing at least two distinct interior points of `K` on every retreated facet
   `Q_r ∩ {z_j = 1 - δ}`. Consequently, any 2-skeleton illuminating family on `Q_r` illuminates
   all of `K ∩ Q_r`, while `K \ Q_r` decomposes into narrow conical caps around the `|E|`
   exceptional contacts.
3. **Clean-Room Unconditional Four-Dimensional Hadwiger Bound (`coveredBySmallerHomothets_ninety_two`)**:
   Every compact convex body `K ⊆ ℝ^4` with nonempty interior is covered by `92` smaller positive
   homothets (`H_4 ≤ 92`).
4. **Unconditional `≤ 3`-Exceptional-Facet `91` Bound & Case-2 Reductions**:
   - `coveredBySmallerHomothets_ninety_one_of_le_three_exceptional`: `≤ 3` exceptional upper
     facets (`89 + 0, 89 + 1, 89 + 2, 88 + 3 ≤ 91`).
   - `coveredBySmallerHomothets_ninety_one_of_shared_tip`: Case-2 Subcase 2a (`88 + 1 + 2 = 91`
     whenever any pair of exceptional contacts satisfies polar pairing `< 1` or `ℓ₁` distance `< 1`).
   - `coveredBySmallerHomothets_ninety_one_of_free_tip`: Case-2 Free-Tip (`88 + 3 = 91` whenever
     any nominal 88-box direction illuminates one of the four exceptional contacts).
   - `coveredBySmallerHomothets_ninety_one_master_reduction`: reduces `H_4 ≤ 91` for arbitrary
     compact convex bodies in `ℝ^4` directly to Subcase-2b Free-Tip Evasion.
-/

namespace TruthMines.HadwigerCoveringFourDim

open Set

/-! ## Section 1: Openness of Illumination, Direction Padding, and Interior Coordinates -/

/-- Padding an illuminating family of size `n` (`1 ≤ n ≤ m`) to size `m`. -/
theorem illuminatedBy_mono {d n m : ℕ} {K : Set (Fin d → ℝ)}
    (hnPos : 0 < n) (hnm : n ≤ m)
    {u : Fin n → (Fin d → ℝ)} (hu : IlluminatedBy K u) :
    ∃ v : Fin m → (Fin d → ℝ), IlluminatedBy K v := by
  let v : Fin m → (Fin d → ℝ) := fun idx =>
    if hlt : idx.val < n then u ⟨idx.val, hlt⟩ else u ⟨0, hnPos⟩
  refine ⟨v, fun idx => ?_, fun x hx => ?_⟩
  · dsimp [v]
    split_ifs with hlt
    · exact hu.1 ⟨idx.val, hlt⟩
    · exact hu.1 ⟨0, hnPos⟩
  · obtain ⟨j, hj⟩ := hu.2 x hx
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hnm⟩, ?_⟩
    have hEq : v ⟨j.val, lt_of_lt_of_le j.isLt hnm⟩ = u j := by
      simp [v, j.isLt]
    rwa [hEq]

/-- Joint openness of illumination in both the target point and the illuminating direction. -/
theorem exists_perturbed_ball_illuminated {K : Set (Fin 4 → ℝ)} {d c : Fin 4 → ℝ}
    (hIllum : Illuminates K d c) :
    ∃ (radPoint radDir : ℝ), 0 < radPoint ∧ 0 < radDir ∧
      ∀ {x dPert : Fin 4 → ℝ}, ‖x - c‖ < radPoint → ‖dPert - d‖ < radDir →
        Illuminates K dPert x := by
  obtain ⟨t, htPos, hmemInt⟩ := hIllum
  obtain ⟨η, hηPos, hBall⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hmemInt)
  refine ⟨η / 2, η / (2 * t), half_pos hηPos, div_pos hηPos (mul_pos two_pos htPos), ?_⟩
  intro x dPert hx hdPert
  refine ⟨t, htPos, hBall ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hDecomp : (x + t • dPert) - (c + t • d) = (x - c) + t • (dPert - d) := by
    ext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hDecomp]
  have htd : t * ‖dPert - d‖ < η / 2 := by
    have hMul : ‖dPert - d‖ * (2 * t) < η := (lt_div_iff₀ (mul_pos two_pos htPos)).mp hdPert
    linarith
  calc ‖(x - c) + t • (dPert - d)‖
      ≤ ‖x - c‖ + ‖t • (dPert - d)‖ := norm_add_le _ _
    _ = ‖x - c‖ + t * ‖dPert - d‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos htPos]
    _ < η / 2 + η / 2 := add_lt_add hx htd
    _ = η := add_halves η

/-- Fixed-direction openness of illumination around an illuminated point `c`. -/
theorem exists_ball_illuminated_of_illuminates {K : Set (Fin 4 → ℝ)} {d c : Fin 4 → ℝ}
    (hIllum : Illuminates K d c) :
    ∃ radPoint : ℝ, 0 < radPoint ∧ ∀ {x : Fin 4 → ℝ}, ‖x - c‖ < radPoint → Illuminates K d x := by
  obtain ⟨radPoint, radDir, hPointPos, hDirPos, hPert⟩ := exists_perturbed_ball_illuminated hIllum
  refine ⟨radPoint, hPointPos, fun hx => hPert hx ?_⟩
  simpa using hDirPos

/-- Any interior point `o ∈ interior K` of `K ⊆ [0, 1]^4` has coordinates strictly in `(0, 1)`. -/
theorem interior_coord_strict_of_unitCube {K : Set (Fin 4 → ℝ)}
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    {o : Fin 4 → ℝ} (ho : o ∈ interior K) (k : Fin 4) :
    0 < o k ∧ o k < 1 := by
  obtain ⟨ρ, hρPos, hBall⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ho)
  let step : ℝ := ρ / 2
  have hStepPos : 0 < step := half_pos hρPos
  have hStepLt : step < ρ := half_lt_self hρPos
  have hNormBasis : ‖step • stdBasis k‖ ≤ step := by
    refine pi_norm_le_iff_of_nonneg (le_of_lt hStepPos) |>.mpr fun j => ?_
    dsimp [stdBasis]
    split_ifs
    · simp [abs_of_pos hStepPos]
    · simp [le_of_lt hStepPos]
  have hMinusMem : o - step • stdBasis k ∈ K := by
    apply interior_subset (hBall ?_)
    rw [Metric.mem_ball, dist_eq_norm]
    have hSub : (o - step • stdBasis k) - o = -(step • stdBasis k) := by abel
    rw [hSub, norm_neg]
    exact lt_of_le_of_lt hNormBasis hStepLt
  have hPlusMem : o + step • stdBasis k ∈ K := by
    apply interior_subset (hBall ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_le_of_lt hNormBasis hStepLt
  have hLo := (hcube _ hMinusMem k).1
  have hHi := (hcube _ hPlusMem k).2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, stdBasis, ↓reduceIte, smul_eq_mul,
    mul_one] at hLo hHi
  exact ⟨by linarith, by linarith⟩

/-- Any inward vector `o - c` from `c ∉ interior K` to `o ∈ interior K` is nonzero and illuminates
an open ball around `c`. -/
theorem inward_dir_ne_zero_and_illuminates {K : Set (Fin 4 → ℝ)}
    {o c : Fin 4 → ℝ} (ho : o ∈ interior K) (hcNotInt : c ∉ interior K) :
    o - c ≠ 0 ∧ Illuminates K (o - c) c := by
  have hne : o - c ≠ 0 := by
    intro hZero
    have hEq : o = c := sub_eq_zero.mp hZero
    rw [hEq] at ho
    exact hcNotInt ho
  refine ⟨hne, 1, one_pos, ?_⟩
  have hSum : c + (1 : ℝ) • (o - c) = o := by
    rw [one_smul]
    abel
  rwa [hSum]

/-! ## Section 2: Scaled 89-Box Strict Two-Skeleton Cover -/

/-- Coordinatewise scaling of the `89` strict dyadic boxes covers `InTwoSkeleton r` for any
positive orthotope `∏_k [0, r_k]` (`r_k > 0`). -/
theorem scaled_strictTwoSkeletonBox_covers_twoSkeleton {r x : Fin 4 → ℝ}
    (hr : ∀ k, 0 < r k) (hx : InTwoSkeleton r x) :
    ∃ m : Fin 89, (strictTwoSkeletonBox m).ContainsScaled r x := by
  let y : Fin 4 → ℝ := fun k => x k / r k
  have hy : InUnitTwoSkeleton y := by
    obtain ⟨hbox, i, j, hij, hi, hj⟩ := hx
    refine ⟨fun k => ⟨div_nonneg (hbox k).1 (le_of_lt (hr k)),
      (div_le_one (hr k)).mpr (hbox k).2⟩, i, j, hij, ?_, ?_⟩
    · rcases hi with hZero | hr_i
      · exact Or.inl (by simp [y, hZero])
      · exact Or.inr (by simp [y, hr_i, div_self (ne_of_gt (hr i))])
    · rcases hj with hZero | hr_j
      · exact Or.inl (by simp [y, hZero])
      · exact Or.inr (by simp [y, hr_j, div_self (ne_of_gt (hr j))])
  obtain ⟨m, hm⟩ := strictTwoSkeletonBox_covers_unitTwoSkeleton hy
  refine ⟨m, fun k => ?_⟩
  have hk := hm k
  dsimp [y] at hk
  have hLo : ((strictTwoSkeletonBox m k).1 : ℝ) * r k ≤ x k := (le_div_iff₀ (hr k)).mp hk.1
  have hHi : x k ≤ ((strictTwoSkeletonBox m k).2 : ℝ) * r k := (div_le_iff₀ (hr k)).mp hk.2
  exact ⟨by linarith, by linarith⟩

/-! ## Section 3: Exact Polar Duality for Shared Tip Illumination (Subcase 2a) -/

/-- Elementary closest-point separation on `K - K`: any vector `q ∉ K - K` is strictly separated
from `K - K` by a difference-body polar vector `w ∈ DiffPolar K` with `∑ k, w k * q k > 1`. -/
theorem exists_diffPolar_gt_one_of_not_mem_sub {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {q : Fin 4 → ℝ} (hq : ∀ x ∈ K, ∀ y ∈ K, x - y ≠ q) :
    ∃ w ∈ DiffPolar K, 1 < ∑ k : Fin 4, w k * q k := by
  let D : Set (Fin 4 → ℝ) := (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.1 - p.2) '' (K ×ˢ K)
  have hD_comp : IsCompact D :=
    (hcomp.prod hcomp).image (continuous_fst.sub continuous_snd)
  obtain ⟨xBase, hxBase⟩ := hne
  have hZeroD : (0 : Fin 4 → ℝ) ∈ D := ⟨(xBase, xBase), ⟨hxBase, hxBase⟩, sub_self xBase⟩
  have hD_symm : ∀ z ∈ D, -z ∈ D := by
    rintro z ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨(y, x), ⟨hy, hx⟩, by simp⟩
  have hD_conv : Convex ℝ D := by
    rintro zFirst ⟨⟨xFirst, yFirst⟩, ⟨hxFirst, hyFirst⟩, rfl⟩
      zSecond ⟨⟨xSecond, ySecond⟩, ⟨hxSecond, hySecond⟩, rfl⟩
      wFirst wSecond hwFirst hwSecond hsum
    refine ⟨(wFirst • xFirst + wSecond • xSecond, wFirst • yFirst + wSecond • ySecond),
      ⟨hconv hxFirst hxSecond hwFirst hwSecond hsum,
       hconv hyFirst hySecond hwFirst hwSecond hsum⟩, ?_⟩
    ext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hqNotD : q ∉ D := by
    rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩
    exact hq x hx y hy hxy
  let distSq : (Fin 4 → ℝ) → ℝ := fun z => ∑ k : Fin 4, (z k - q k) ^ 2
  have hdist_cont : Continuous distSq :=
    continuous_finsetSum Finset.univ fun k _ =>
      ((continuous_apply k).sub continuous_const).pow 2
  obtain ⟨zStar, hzStarD, hzStar_min⟩ :=
    hD_comp.exists_isMinOn ⟨0, hZeroD⟩ hdist_cont.continuousOn
  let v : Fin 4 → ℝ := q - zStar
  let δSq : ℝ := ∑ k : Fin 4, v k ^ 2
  have hδSq_pos : 0 < δSq := by
    by_contra hle
    have hNonpos : δSq ≤ 0 := not_lt.mp hle
    have hNonneg : 0 ≤ δSq := Finset.sum_nonneg fun k _ => sq_nonneg (v k)
    have hZero : δSq = 0 := le_antisymm hNonpos hNonneg
    have hv_zero : ∀ k : Fin 4, v k = 0 := by
      have hSumFour : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 0 := by
        simpa [δSq, Fin.sum_univ_four] using hZero
      intro k
      have hk : v k ^ 2 ≤ 0 := by
        fin_cases k <;> dsimp <;>
          linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
      exact sq_eq_zero_iff.mp (le_antisymm hk (sq_nonneg _))
    apply hqNotD
    have hEq : q = zStar := by
      ext k
      have hk := hv_zero k
      dsimp [v] at hk
      linarith
    rwa [hEq]
  have hvar : ∀ z ∈ D, (∑ k : Fin 4, v k * (z k - zStar k)) ≤ 0 := by
    intro z hzD
    by_contra hpos_not
    have hpos : 0 < ∑ k : Fin 4, v k * (z k - zStar k) := not_le.mp hpos_not
    let A : ℝ := ∑ k : Fin 4, v k * (z k - zStar k)
    let B : ℝ := ∑ k : Fin 4, (z k - zStar k) ^ 2
    have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun k _ => sq_nonneg _
    let t : ℝ := min 1 (A / (B + 1))
    have ht_pos : 0 < t := lt_min one_pos (div_pos hpos (by linarith))
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_bound : t * (B + 1) ≤ A :=
      (le_div_iff₀ (by linarith)).mp (min_le_right 1 (A / (B + 1)))
    let zt : Fin 4 → ℝ := (1 - t) • zStar + t • z
    have hzt_mem : zt ∈ D := hD_conv hzStarD hzD (sub_nonneg.mpr ht_le_one) (le_of_lt ht_pos)
      (sub_add_cancel 1 t)
    have hmin_le : distSq zStar ≤ distSq zt := isMinOn_iff.mp hzStar_min zt hzt_mem
    have hquad : distSq zt - distSq zStar = -2 * t * A + t ^ 2 * B := by
      dsimp [distSq, zt, A, B, v]
      simp only [Fin.sum_univ_four]
      ring
    have htB : t * B < A := by
      calc t * B < t * (B + 1) := by nlinarith
        _ ≤ A := ht_bound
    nlinarith
  let sStar : ℝ := ∑ k : Fin 4, v k * zStar k
  have hsStar_ge_zero : 0 ≤ sStar := by
    have hZeroVar := hvar 0 hZeroD
    have hNeg : (∑ k : Fin 4, v k * ((0 : Fin 4 → ℝ) k - zStar k)) = -sStar := by
      dsimp [sStar]
      simp only [Fin.sum_univ_four]
      ring
    linarith
  have hvq_eq : (∑ k : Fin 4, v k * q k) = sStar + δSq := by
    dsimp [sStar, δSq, v]
    simp only [Fin.sum_univ_four]
    ring
  let M : ℝ := sStar + δSq / 2
  have hM_pos : 0 < M := by dsimp [M]; linarith
  let w : Fin 4 → ℝ := fun k => v k / M
  have hw_polar : w ∈ DiffPolar K := by
    intro x hx y hy
    have hzD : x - y ∈ D := ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    have hnzD : -(x - y) ∈ D := hD_symm (x - y) hzD
    have hPosVar := hvar (x - y) hzD
    have hNegVar := hvar (-(x - y)) hnzD
    have hupper : (∑ k : Fin 4, v k * (x k - y k)) ≤ sStar := by
      have hId : (∑ k : Fin 4, v k * ((x - y) k - zStar k)) =
          (∑ k : Fin 4, v k * (x k - y k)) - sStar := by
        dsimp [sStar]; simp only [Fin.sum_univ_four]; ring
      linarith
    have hlower : -sStar ≤ (∑ k : Fin 4, v k * (x k - y k)) := by
      have hId : (∑ k : Fin 4, v k * ((-(x - y)) k - zStar k)) =
          -(∑ k : Fin 4, v k * (x k - y k)) - sStar := by
        dsimp [sStar]; simp only [Fin.sum_univ_four]; ring
      linarith
    have hdiv : (∑ k : Fin 4, w k * (x k - y k)) =
        (∑ k : Fin 4, v k * (x k - y k)) / M := by
      dsimp [w]; simp only [Fin.sum_univ_four]; ring
    rw [hdiv, abs_div, abs_of_pos hM_pos, div_le_one hM_pos, abs_le]
    exact ⟨by dsimp [M]; linarith, by dsimp [M]; linarith⟩
  refine ⟨w, hw_polar, ?_⟩
  have hdiv : (∑ k : Fin 4, w k * q k) = (∑ k : Fin 4, v k * q k) / M := by
    dsimp [w]; simp only [Fin.sum_univ_four]; ring
  rw [hdiv, one_lt_div hM_pos, hvq_eq]
  dsimp [M]
  linarith

/-- **Exact Polar Characterization of Shared Tip Illumination**:
Two points `cFirst, cSecond ∈ K` of a compact convex body `K ⊆ ℝ^4` with nonempty interior share a
common nonzero illuminating direction `d ≠ 0` if and only if every difference-body polar vector
`w ∈ DiffPolar K` satisfies `∑ k, w k * (cFirst k - cSecond k) < 1`. -/
theorem shared_tip_direction_iff_polar_lt_one {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    {cFirst cSecond : Fin 4 → ℝ} (hcFirst : cFirst ∈ K) (hcSecond : cSecond ∈ K) :
    (∃ d : Fin 4 → ℝ, d ≠ 0 ∧ Illuminates K d cFirst ∧ Illuminates K d cSecond) ↔
      (∀ w ∈ DiffPolar K, (∑ k : Fin 4, w k * (cFirst k - cSecond k)) < 1) := by
  constructor
  · rintro ⟨d, _, ⟨tFirst, htFirst, hIntFirst⟩, ⟨tSecond, htSecond, hIntSecond⟩⟩ w hw
    let tMin : ℝ := min tFirst tSecond
    have htMinPos : 0 < tMin := lt_min htFirst htSecond
    have hoFirst : cFirst + tMin • d ∈ interior K :=
      illuminates_step_le hconv hcFirst htMinPos (min_le_left _ _) hIntFirst
    have hoSecond : cSecond + tMin • d ∈ interior K :=
      illuminates_step_le hconv hcSecond htMinPos (min_le_right _ _) hIntSecond
    by_cases hwZero : w = 0
    · subst hwZero
      norm_num
    · have hwSqPos : 0 < ∑ k : Fin 4, w k ^ 2 := by
        by_contra hle
        have hNonpos : (∑ k : Fin 4, w k ^ 2) ≤ 0 := not_lt.mp hle
        have hNonneg : 0 ≤ ∑ k : Fin 4, w k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
        have hZero : (∑ k : Fin 4, w k ^ 2) = 0 := le_antisymm hNonpos hNonneg
        apply hwZero
        ext k
        have hSumFour : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 0 := by
          simpa [Fin.sum_univ_four] using hZero
        have hk : w k ^ 2 ≤ 0 := by
          fin_cases k <;> dsimp <;>
            linarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
        exact sq_eq_zero_iff.mp (le_antisymm hk (sq_nonneg _))
      obtain ⟨ρ, hρPos, hBall⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hoFirst)
      have hwNormPos : 0 < ‖w‖ := norm_pos_iff.mpr hwZero
      let step : ℝ := ρ / (2 * ‖w‖)
      have hStepPos : 0 < step := div_pos hρPos (mul_pos two_pos hwNormPos)
      have hoFirstPert : (cFirst + tMin • d) + step • w ∈ K := by
        apply interior_subset (hBall ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hStepPos]
        have hHalf : step * ‖w‖ = ρ / 2 := by
          dsimp [step]
          field_simp [ne_of_gt hwNormPos]
        linarith
      have hPolarBound := hw _ hoFirstPert _ (interior_subset hoSecond)
      have hUpper : (∑ k : Fin 4, w k * (((cFirst + tMin • d + step • w) k) -
          (cSecond + tMin • d) k)) ≤ 1 := (abs_le.mp hPolarBound).2
      have hExpand : (∑ k : Fin 4, w k * (((cFirst + tMin • d + step • w) k) -
          (cSecond + tMin • d) k)) =
          (∑ k : Fin 4, w k * (cFirst k - cSecond k)) + step * (∑ k : Fin 4, w k ^ 2) := by
        simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hProdPos : 0 < step * (∑ k : Fin 4, w k ^ 2) := mul_pos hStepPos hwSqPos
      linarith
  · intro hlt
    have hPolarComp : IsCompact (DiffPolar K) := diffPolar_isCompact hint
    have hZeroPolar : (0 : Fin 4 → ℝ) ∈ DiffPolar K := by
      intro x _ y _
      simp
    let pairFn : (Fin 4 → ℝ) → ℝ := fun w => ∑ k : Fin 4, w k * (cFirst k - cSecond k)
    have hPairCont : Continuous pairFn :=
      continuous_finsetSum Finset.univ fun k _ => (continuous_apply k).mul continuous_const
    obtain ⟨wMax, hwMaxPolar, hwMax⟩ :=
      hPolarComp.exists_isMaxOn ⟨0, hZeroPolar⟩ hPairCont.continuousOn
    let M : ℝ := pairFn wMax
    have hM_lt_one : M < 1 := hlt wMax hwMaxPolar
    have hM_nonneg : 0 ≤ M := by
      have hZeroLe : pairFn 0 ≤ M := isMaxOn_iff.mp hwMax 0 hZeroPolar
      have hZeroVal : pairFn 0 = 0 := by simp [pairFn]
      linarith
    let lam : ℝ := 2 / (1 + M)
    have hDenPos : 0 < 1 + M := by linarith
    have hLamGtOne : 1 < lam := by
      dsimp [lam]
      rw [one_lt_div hDenPos]
      linarith
    have hLamPos : 0 < lam := lt_trans zero_lt_one hLamGtOne
    have hScaledMem : ∃ xStar ∈ K, ∃ yStar ∈ K, xStar - yStar = lam • (cFirst - cSecond) := by
      by_contra hNotMem
      push Not at hNotMem
      obtain ⟨wSep, hwSepPolar, hwSepGt⟩ := exists_diffPolar_gt_one_of_not_mem_sub
        hcomp hconv (hint.mono interior_subset) hNotMem
      have hLeM : pairFn wSep ≤ M := isMaxOn_iff.mp hwMax wSep hwSepPolar
      have hScalePair : (∑ k : Fin 4, wSep k * (lam • (cFirst - cSecond)) k) =
          lam * pairFn wSep := by
        dsimp [pairFn]
        simp only [Fin.sum_univ_four]
        ring
      have hLamM : lam * M < 1 := by
        dsimp [lam]
        have hEq : 2 / (1 + M) * M = (2 * M) / (1 + M) := by ring
        rw [hEq, div_lt_one hDenPos]
        linarith
      have hLamSepLe : lam * pairFn wSep ≤ lam * M :=
        mul_le_mul_of_nonneg_left hLeM (le_of_lt hLamPos)
      linarith
    obtain ⟨xStar, hxStarK, yStar, hyStarK, hxyEq⟩ := hScaledMem
    obtain ⟨o, ho⟩ := hint
    let θ : ℝ := 1 - 1 / lam
    have hInvLtOne : 1 / lam < 1 := (div_lt_one hLamPos).mpr hLamGtOne
    have hInvPos : 0 < 1 / lam := div_pos one_pos hLamPos
    have hθPos : 0 < θ := sub_pos.mpr hInvLtOne
    have hθLtOne : θ < 1 := by dsimp [θ]; linarith
    let oFirst : Fin 4 → ℝ := (1 - θ) • xStar + θ • o
    let oSecond : Fin 4 → ℝ := (1 - θ) • yStar + θ • o
    have hoFirstInt : oFirst ∈ interior K :=
      combo_mem_interior_of_mem_left hconv hxStarK ho hθPos (le_of_lt hθLtOne)
    have hoSecondInt : oSecond ∈ interior K :=
      combo_mem_interior_of_mem_left hconv hyStarK ho hθPos (le_of_lt hθLtOne)
    have hoDiff : oFirst - oSecond = cFirst - cSecond := by
      ext k
      have hk := congrFun hxyEq k
      simp only [oFirst, oSecond, θ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hk ⊢
      have hLamNe : lam ≠ 0 := ne_of_gt hLamPos
      have hCancel : (1 - (1 - 1 / lam)) * (xStar k - yStar k) =
          (1 / lam) * (lam * (cFirst k - cSecond k)) := by
        rw [hk]
        ring
      have hRhs : (1 / lam) * (lam * (cFirst k - cSecond k)) = cFirst k - cSecond k := by
        field_simp [hLamNe]
      linarith
    let dCand : Fin 4 → ℝ := oFirst - cFirst
    have hdCandEq : oSecond - cSecond = dCand := by
      ext k
      have hk := congrFun hoDiff k
      dsimp [dCand] at hk ⊢
      linarith
    by_cases hdZero : dCand = 0
    · have hcFirstInt : cFirst ∈ interior K := by
        have hEq : oFirst = cFirst := sub_eq_zero.mp hdZero
        rwa [← hEq]
      have hcSecondInt : cSecond ∈ interior K := by
        have hEq : oSecond = cSecond := sub_eq_zero.mp (hdCandEq.trans hdZero)
        rwa [← hEq]
      obtain ⟨ρFirst, hρFirstPos, hBallFirst⟩ :=
        Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hcFirstInt)
      obtain ⟨ρSecond, hρSecondPos, hBallSecond⟩ :=
        Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hcSecondInt)
      let step : ℝ := min ρFirst ρSecond / 2
      have hStepPos : 0 < step := half_pos (lt_min hρFirstPos hρSecondPos)
      have hNorm : ‖step • stdBasis 0‖ ≤ step := by
        refine pi_norm_le_iff_of_nonneg (le_of_lt hStepPos) |>.mpr fun j => ?_
        dsimp [stdBasis]
        split_ifs
        · simp [abs_of_pos hStepPos]
        · simp [le_of_lt hStepPos]
      refine ⟨stdBasis 0, stdBasis_ne_zero 0, ⟨step, hStepPos, hBallFirst ?_⟩,
        ⟨step, hStepPos, hBallSecond ?_⟩⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact lt_of_le_of_lt hNorm (lt_of_lt_of_le (half_lt_self (lt_min hρFirstPos hρSecondPos))
          (min_le_left _ _))
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact lt_of_le_of_lt hNorm (lt_of_lt_of_le (half_lt_self (lt_min hρFirstPos hρSecondPos))
          (min_le_right _ _))
    · refine ⟨dCand, hdZero, ⟨1, one_pos, ?_⟩, ⟨1, one_pos, ?_⟩⟩
      · have hEq : cFirst + (1 : ℝ) • dCand = oFirst := by
          dsimp [dCand]; rw [one_smul]; abel
        rwa [hEq]
      · have hEq : cSecond + (1 : ℝ) • dCand = oSecond := by
          rw [← hdCandEq, one_smul]; abel
        rwa [hEq]

/-- Corollary in any unit-chord frame `K ⊆ [0, 1]^4`: if `∑ k, |cFirst k - cSecond k| < 1`,
then `cFirst` and `cSecond` automatically share a common illuminating direction! -/
theorem shared_tip_direction_of_manhattan_lt_one {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    {cFirst cSecond : Fin 4 → ℝ} (hcFirst : cFirst ∈ K) (hcSecond : cSecond ∈ K)
    (hManhattan : (∑ k : Fin 4, |cFirst k - cSecond k|) < 1) :
    ∃ d : Fin 4 → ℝ, d ≠ 0 ∧ Illuminates K d cFirst ∧ Illuminates K d cSecond := by
  rw [shared_tip_direction_iff_polar_lt_one hcomp hconv hint hcFirst hcSecond]
  intro w hw
  have hwCoord : ∀ k : Fin 4, |w k| ≤ 1 := by
    intro k
    have hBound := hw (a k + stdBasis k) (ha k).2 (a k) (ha k).1
    have hSimp : (∑ j : Fin 4, w j * ((a k + stdBasis k) j - a k j)) = w k := by
      have hTerm : ∀ j : Fin 4, w j * ((a k + stdBasis k) j - a k j) =
          if j = k then w j else 0 := by
        intro j
        simp only [Pi.add_apply, stdBasis]
        split_ifs <;> ring
      simp_rw [hTerm]
      simp [Finset.sum_ite_eq']
    rwa [hSimp] at hBound
  have hSumLe : (∑ k : Fin 4, w k * (cFirst k - cSecond k)) ≤
      ∑ k : Fin 4, |cFirst k - cSecond k| := by
    refine Finset.sum_le_sum fun k _ => ?_
    calc w k * (cFirst k - cSecond k)
        ≤ |w k * (cFirst k - cSecond k)| := le_abs_self _
      _ = |w k| * |cFirst k - cSecond k| := abs_mul _ _
      _ ≤ 1 * |cFirst k - cSecond k| :=
          mul_le_mul_of_nonneg_right (hwCoord k) (abs_nonneg _)
      _ = |cFirst k - cSecond k| := one_mul _
  exact lt_of_le_of_lt hSumLe hManhattan

/-! ## Section 4: Selective Partial-Retreat Engine -/

/-- Orthotope upper bounds obtained by retreating only the coordinate facets in `E` from `1` to
`1 - δ` while keeping unretreated coordinates at `1`. -/
def retreatBounds (E : Finset (Fin 4)) (δ : ℝ) : Fin 4 → ℝ :=
  fun k => if k ∈ E then 1 - δ else 1

private theorem exists_pos_forall_fin_four {P : Fin 4 → ℝ → Prop}
    (hMono : ∀ i {δ δ' : ℝ}, δ ≤ δ' → P i δ' → P i δ)
    (hEx : ∀ i : Fin 4, ∃ δ : ℝ, 0 < δ ∧ P i δ) :
    ∃ δStar : ℝ, 0 < δStar ∧ ∀ i : Fin 4, P i δStar := by
  choose f hfPos hfP using hEx
  refine ⟨min (min (f 0) (f 1)) (min (f 2) (f 3)),
    lt_min (lt_min (hfPos 0) (hfPos 1)) (lt_min (hfPos 2) (hfPos 3)), fun i => ?_⟩
  fin_cases i
  · exact hMono 0 ((min_le_left _ _).trans (min_le_left _ _)) (hfP 0)
  · exact hMono 1 ((min_le_left _ _).trans (min_le_right _ _)) (hfP 1)
  · exact hMono 2 ((min_le_right _ _).trans (min_le_left _ _)) (hfP 2)
  · exact hMono 3 ((min_le_right _ _).trans (min_le_right _ _)) (hfP 3)

private theorem unit_chord_endpoints_coord {K : Set (Fin 4 → ℝ)}
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (i : Fin 4) :
    a i i = 0 ∧ (a i + stdBasis i) i = 1 := by
  have hLo := (hcube (a i) (ha i).1 i).1
  have hHi := (hcube (a i + stdBasis i) (ha i).2 i).2
  simp only [Pi.add_apply, stdBasis, ↓reduceIte] at hHi ⊢
  exact ⟨by linarith, by linarith⟩

/-- **Selective Partial-Retreat Decomposition Theorem**:
Suppose `K ⊆ [0, 1]^4` is compact and convex with `o ∈ interior K`, unit chords `[a_k, a_k + e_k]`,
non-exceptional lower facets `{x_k = 0}`, and a set `E ⊆ Fin 4` of exceptional upper facets
`{x_j = 1}` (so every upper facet `i ∉ E` is non-exceptional, and every `j ∈ E` has unique
relative-interior contact `c j` with conical constant `ε j > 0`).

Then there exists `δMax ∈ (0, 1)` such that for every `δ ∈ (0, δMax)`, letting
`r = retreatBounds E δ`:
1. `0 < r k ∧ r k ≤ 1` for all `k : Fin 4`,
2. any direction family `u : Fin n → (Fin 4 → ℝ)` that illuminates `InTwoSkeleton r` illuminates
   every point of `Q_r = ∏_k [0, r_k]`, and
3. every point `x ∈ K` not in `Q_r` lies in one of the `|E|` retreated conical caps:
   `∃ j ∈ E, 1 - δ < x j ∧ ‖x - c j‖ < δ / ε j`. -/
theorem exists_partial_retreat_decomposition {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    {o : Fin 4 → ℝ} (ho : o ∈ interior K)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    (E : Finset (Fin 4))
    (hUpperNonExc : ∀ i : Fin 4, i ∉ E → ¬ IsExceptionalFacet K (fun _ => 1) i 1)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ}
    (hcMem : ∀ j ∈ E, c j ∈ K)
    (hcTop : ∀ j ∈ E, c j j = 1)
    (hcRel : ∀ j ∈ E, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j ∈ E, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j ∈ E, 0 < ε j)
    (hεCone : ∀ j ∈ E, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|) :
    ∃ δMax : ℝ, 0 < δMax ∧ δMax < 1 ∧
      ∀ {δ : ℝ}, 0 < δ → δ < δMax →
        let r := retreatBounds E δ
        (∀ k : Fin 4, 0 < r k ∧ r k ≤ 1) ∧
        (∀ {n : ℕ} {u : Fin n → (Fin 4 → ℝ)},
          (∀ w, InTwoSkeleton r w → ∃ idx : Fin n, Illuminates K (u idx) w) →
          ∀ x, (∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ r k) →
            ∃ idx : Fin n, Illuminates K (u idx) x) ∧
        (∀ x ∈ K, ¬ (∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ r k) →
          ∃ j ∈ E, 1 - δ < x j ∧ ‖x - c j‖ < δ / ε j) := by
  -- Step 1: Lower facets `{y_i = 0}` are compact and disjoint from `{y_j = 1}` for all `j ∈ E`.
  have hLowGap : ∃ δLow : ℝ, 0 < δLow ∧
      ∀ i : Fin 4, ∀ j ∈ E, ∀ y ∈ K, y i = 0 → y j ≤ 1 - δLow := by
    refine exists_pos_forall_fin_four
      (fun i _ _ hle hP j hj y hyK hyi => by linarith [hP j hj y hyK hyi]) fun i => ?_
    refine exists_pos_forall_fin_four
      (fun j _ _ hle hP hj y hyK hyi => by linarith [hP hj y hyK hyi]) fun j => ?_
    by_cases hj : j ∈ E
    · let FLow : Set (Fin 4 → ℝ) := K ∩ {y | y i = 0}
      have hFLowComp : IsCompact FLow :=
        hcomp.inter_right (isClosed_eq (continuous_apply i) continuous_const)
      have haZero : a i ∈ FLow := ⟨(ha i).1, (unit_chord_endpoints_coord hcube ha i).1⟩
      obtain ⟨yMax, hyMaxMem, hyMax⟩ :=
        hFLowComp.exists_isMaxOn ⟨a i, haZero⟩ (continuous_apply j).continuousOn
      have hyMaxLt : yMax j < 1 := by
        have hLeOne : yMax j ≤ 1 := (hcube yMax hyMaxMem.1 j).2
        refine lt_of_le_of_ne hLeOne ?_
        intro hEqOne
        have hEqC : yMax = c j := hcUniq j hj yMax hyMaxMem.1 hEqOne
        have hyiZero : yMax i = 0 := hyMaxMem.2
        rw [hEqC] at hyiZero
        by_cases hij : i = j
        · subst hij
          linarith [hcTop i hj]
        · linarith [(hcRel j hj i hij).1]
      refine ⟨1 - yMax j, sub_pos.mpr hyMaxLt, fun _ y hyK hyi => ?_⟩
      have hLe : y j ≤ yMax j := isMaxOn_iff.mp hyMax y ⟨hyK, hyi⟩
      linarith
    · exact ⟨1, one_pos, fun hjAbs => (hj hjAbs).elim⟩
  -- Step 2: Non-retreated upper facets `{y_i = 1}` (`i ∉ E`) are disjoint from `{y_j = 1}` (`j ∈ E`).
  have hUpGap : ∃ δUp : ℝ, 0 < δUp ∧
      ∀ i : Fin 4, i ∉ E → ∀ j ∈ E, ∀ y ∈ K, y i = 1 → y j ≤ 1 - δUp := by
    refine exists_pos_forall_fin_four
      (fun i _ _ hle hP hiNot j hj y hyK hyi => by linarith [hP hiNot j hj y hyK hyi]) fun i => ?_
    by_cases hi : i ∈ E
    · exact ⟨1, one_pos, fun hiNot => (hiNot hi).elim⟩
    · obtain ⟨δRow, hδRowPos, hδRow⟩ := @exists_pos_forall_fin_four
        (fun j δ => j ∈ E → ∀ y ∈ K, y i = 1 → y j ≤ 1 - δ)
        (fun j _ _ hle hP hj y hyK hyi => by linarith [hP hj y hyK hyi]) fun j => by
        by_cases hj : j ∈ E
        · let FUp : Set (Fin 4 → ℝ) := K ∩ {y | y i = 1}
          have hFUpComp : IsCompact FUp :=
            hcomp.inter_right (isClosed_eq (continuous_apply i) continuous_const)
          have haOne : a i + stdBasis i ∈ FUp :=
            ⟨(ha i).2, (unit_chord_endpoints_coord hcube ha i).2⟩
          obtain ⟨yMax, hyMaxMem, hyMax⟩ :=
            hFUpComp.exists_isMaxOn ⟨a i + stdBasis i, haOne⟩ (continuous_apply j).continuousOn
          have hyMaxLt : yMax j < 1 := by
            have hLeOne : yMax j ≤ 1 := (hcube yMax hyMaxMem.1 j).2
            refine lt_of_le_of_ne hLeOne ?_
            intro hEqOne
            have hEqC : yMax = c j := hcUniq j hj yMax hyMaxMem.1 hEqOne
            have hyiOne : yMax i = 1 := hyMaxMem.2
            rw [hEqC] at hyiOne
            have hij : i ≠ j := fun hEq => hi (hEq ▸ hj)
            linarith [(hcRel j hj i hij).2]
          refine ⟨1 - yMax j, sub_pos.mpr hyMaxLt, fun _ y hyK hyi => ?_⟩
          have hLe : y j ≤ yMax j := isMaxOn_iff.mp hyMax y ⟨hyK, hyi⟩
          linarith
        · exact ⟨1, one_pos, fun hjAbs => (hj hjAbs).elim⟩
      exact ⟨δRow, hδRowPos, fun _ j hj y hyK hyi => hδRow j hj y hyK hyi⟩
  -- Step 3: Strict interior margin `1 - o k` and `1 - c j k` (`k ≠ j`, `j ∈ E`).
  have hoStrict : ∀ k : Fin 4, 0 < o k ∧ o k < 1 :=
    interior_coord_strict_of_unitCube hcube ho
  have hMidGap : ∃ δMid : ℝ, 0 < δMid ∧
      (∀ k : Fin 4, δMid < 1 - o k) ∧
      (∀ j ∈ E, ∀ k : Fin 4, k ≠ j → δMid < 1 - c j k) := by
    have hO : ∃ δO : ℝ, 0 < δO ∧ ∀ k : Fin 4, δO < 1 - o k :=
      exists_pos_forall_fin_four (fun _ _ _ hle hlt => lt_of_le_of_lt hle hlt) fun k =>
        ⟨(1 - o k) / 2, half_pos (sub_pos.mpr (hoStrict k).2),
         half_lt_self (sub_pos.mpr (hoStrict k).2)⟩
    have hC : ∃ δC : ℝ, 0 < δC ∧ ∀ j : Fin 4, j ∈ E → ∀ k : Fin 4, k ≠ j → δC < 1 - c j k := by
      refine exists_pos_forall_fin_four
        (fun _ _ _ hle hP hj k hkj => lt_of_le_of_lt hle (hP hj k hkj)) fun j => ?_
      by_cases hj : j ∈ E
      · obtain ⟨δRow, hδRowPos, hδRow⟩ := @exists_pos_forall_fin_four
          (fun k δ => k ≠ j → δ < 1 - c j k)
          (fun _ _ _ hle hP hkj => lt_of_le_of_lt hle (hP hkj)) fun k => by
          by_cases hkj : k = j
          · exact ⟨1, one_pos, fun hne => (hne hkj).elim⟩
          · have hcLt : 0 < 1 - c j k := sub_pos.mpr (hcRel j hj k hkj).2
            exact ⟨(1 - c j k) / 2, half_pos hcLt, fun _ => half_lt_self hcLt⟩
        exact ⟨δRow, hδRowPos, fun _ k hkj => hδRow k hkj⟩
      · exact ⟨1, one_pos, fun hjAbs => (hj hjAbs).elim⟩
    obtain ⟨δO, hδOPos, hδO⟩ := hO
    obtain ⟨δC, hδCPos, hδC⟩ := hC
    refine ⟨min δO δC, lt_min hδOPos hδCPos,
      fun k => lt_of_le_of_lt (min_le_left _ _) (hδO k),
      fun j hj k hkj => lt_of_le_of_lt (min_le_right _ _) (hδC j hj k hkj)⟩
  obtain ⟨δLow, hδLowPos, hδLow⟩ := hLowGap
  obtain ⟨δUp, hδUpPos, hδUp⟩ := hUpGap
  obtain ⟨δMid, hδMidPos, hδMidO, hδMidC⟩ := hMidGap
  let δMax : ℝ := min (1 / 2 : ℝ) (min δLow (min δUp δMid))
  have hδMaxPos : 0 < δMax :=
    lt_min (by norm_num) (lt_min hδLowPos (lt_min hδUpPos hδMidPos))
  have hδMaxLtOne : δMax < 1 :=
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨δMax, hδMaxPos, hδMaxLtOne, ?_⟩
  intro δ hδPos hδLtMax
  have hδLeLow : δ ≤ δLow :=
    le_of_lt (lt_of_lt_of_le hδLtMax ((min_le_right _ _).trans (min_le_left _ _)))
  have hδLeUp : δ ≤ δUp :=
    le_of_lt (lt_of_lt_of_le hδLtMax
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hδLtMid : δ < δMid :=
    lt_of_lt_of_le hδLtMax
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδLtOne : δ < 1 := lt_trans hδLtMax hδMaxLtOne
  let r : Fin 4 → ℝ := retreatBounds E δ
  have hrBounds : ∀ k : Fin 4, 0 < r k ∧ r k ≤ 1 := by
    intro k
    dsimp [r, retreatBounds]
    split_ifs <;> constructor <;> linarith
  refine ⟨hrBounds, ?_, ?_⟩
  · -- Orthotope filling on `Q_r` from any 2-skeleton cover.
    intro n u hsk x hxQ
    have hLowInQ : ∀ i : Fin 4, ∀ y ∈ K, y i = 0 → ∀ k : Fin 4, 0 ≤ y k ∧ y k ≤ r k := by
      intro i y hyK hyi k
      refine ⟨(hcube y hyK k).1, ?_⟩
      dsimp [r, retreatBounds]
      split_ifs with hkE
      · have hBound := hδLow i k hkE y hyK hyi
        linarith
      · exact (hcube y hyK k).2
    have hUpInQ : ∀ i : Fin 4, i ∉ E → ∀ y ∈ K, y i = 1 → ∀ k : Fin 4, 0 ≤ y k ∧ y k ≤ r k := by
      intro i hiNot y hyK hyi k
      refine ⟨(hcube y hyK k).1, ?_⟩
      dsimp [r, retreatBounds]
      split_ifs with hkE
      · have hBound := hδUp i hiNot k hkE y hyK hyi
        linarith
      · exact (hcube y hyK k).2
    have hrLeOne : ∀ k : Fin 4, r k ≤ (fun _ : Fin 4 => (1 : ℝ)) k :=
      fun k => (hrBounds k).2
    have hBoundary : ∀ y, (∀ k : Fin 4, 0 ≤ y k ∧ y k ≤ r k) →
        (∃ i : Fin 4, y i = 0 ∨ y i = r i) → ∃ idx : Fin n, Illuminates K (u idx) y := by
      rintro y hyQ ⟨i, hyiZero | hyiTop⟩
      · -- Lower facet `{z_i = 0}`: non-exceptional and `K ∩ {z_i = 0} ⊆ Q_r`.
        have haZero := (unit_chord_endpoints_coord hcube ha i).1
        exact facet_illuminated_of_twoSkeleton_cover hconv hsk (Or.inl rfl)
          (ha i).1 (hLowInQ i (a i) (ha i).1 haZero) haZero
          (Or.inr ⟨hLowInQ i, not_isExceptionalFacet_of_le hrLeOne (hLower i)⟩)
          hyQ hyiZero
      · -- Upper facet `{z_i = r_i}`: either `i ∈ E` (retreated, 2 interior points) or `i ∉ E`.
        by_cases hiE : i ∈ E
        · have hri : r i = 1 - δ := by simp [r, retreatBounds, hiE]
          have hδLtOi : δ < 1 - o i := lt_trans hδLtMid (hδMidO i)
          have hDenPos : 0 < 1 - o i := sub_pos.mpr (hoStrict i).2
          let θ : ℝ := δ / (1 - o i)
          have hθPos : 0 < θ := div_pos hδPos hDenPos
          have hθLtOne : θ < 1 := (div_lt_one hDenPos).mpr hδLtOi
          let pStar : Fin 4 → ℝ := (1 - θ) • c i + θ • o
          have hpStarInt : pStar ∈ interior K :=
            combo_mem_interior_of_mem_left hconv (hcMem i hiE) ho hθPos (le_of_lt hθLtOne)
          have hpStarK : pStar ∈ K := interior_subset hpStarInt
          have hpStarI : pStar i = r i := by
            have hci : c i i = 1 := hcTop i hiE
            dsimp [pStar, θ]
            rw [hci, hri]
            have hDenNe : 1 - o i ≠ 0 := ne_of_gt hDenPos
            field_simp [hDenNe]
            ring
          have hpStarRel : ∀ k : Fin 4, k ≠ i → 0 < pStar k ∧ pStar k < r k := by
            intro k hki
            have hcBounds := hcRel i hiE k hki
            have hoBounds := hoStrict k
            have hPos : 0 < pStar k := by
              dsimp [pStar]
              nlinarith
            have hcGap : c i k < 1 - δMid := by linarith [hδMidC i hiE k hki]
            have hoGap : o k < 1 - δMid := by linarith [hδMidO k]
            have hLtRetreat : pStar k < 1 - δ := by
              dsimp [pStar]
              have hComb : (1 - θ) * c i k + θ * o k <
                  (1 - θ) * (1 - δMid) + θ * (1 - δMid) := by nlinarith
              linarith
            have hRetreatLe : 1 - δ ≤ r k := by
              dsimp [r, retreatBounds]
              split_ifs <;> linarith
            exact ⟨hPos, lt_of_lt_of_le hLtRetreat hRetreatLe⟩
          have hpStarQ : ∀ k : Fin 4, 0 ≤ pStar k ∧ pStar k ≤ r k := by
            intro k
            by_cases hki : k = i
            · subst hki
              rw [hpStarI]
              exact ⟨le_of_lt (hrBounds k).1, le_rfl⟩
            · exact ⟨le_of_lt (hpStarRel k hki).1, le_of_lt (hpStarRel k hki).2⟩
          -- Perturb `pStar ∈ interior K` along a transverse coordinate `kAlt ≠ i` to get `pSecond`.
          let kAlt : Fin 4 := if i = 0 then 1 else 0
          have hkAltNe : kAlt ≠ i := by
            fin_cases i <;> decide
          obtain ⟨ρ, hρPos, hBall⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hpStarInt)
          have hSlackPos : 0 < r kAlt - pStar kAlt := sub_pos.mpr (hpStarRel kAlt hkAltNe).2
          let step : ℝ := min (ρ / 2) ((r kAlt - pStar kAlt) / 2)
          have hStepPos : 0 < step := lt_min (half_pos hρPos) (half_pos hSlackPos)
          let pSecond : Fin 4 → ℝ := pStar + step • stdBasis kAlt
          have hNormStep : ‖step • stdBasis kAlt‖ ≤ step := by
            refine pi_norm_le_iff_of_nonneg (le_of_lt hStepPos) |>.mpr fun j => ?_
            dsimp [stdBasis]
            split_ifs
            · simp [abs_of_pos hStepPos]
            · simp [le_of_lt hStepPos]
          have hpSecondK : pSecond ∈ K := by
            apply interior_subset (hBall ?_)
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
            exact lt_of_le_of_lt hNormStep
              (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρPos))
          have hpSecondQ : ∀ k : Fin 4, 0 ≤ pSecond k ∧ pSecond k ≤ r k := by
            intro k
            by_cases hkEq : k = kAlt
            · rw [hkEq]
              have hStepLe : step ≤ (r kAlt - pStar kAlt) / 2 := min_le_right _ _
              simp only [pSecond, Pi.add_apply, Pi.smul_apply, stdBasis, ↓reduceIte,
                smul_eq_mul, mul_one]
              exact ⟨by linarith [(hpStarQ kAlt).1], by linarith⟩
            · simp only [pSecond, Pi.add_apply, Pi.smul_apply, stdBasis, hkEq, ↓reduceIte,
                smul_eq_mul, mul_zero, add_zero]
              exact hpStarQ k
          have hpSecondI : pSecond i = r i := by
            have hikAlt : i ≠ kAlt := hkAltNe.symm
            simp only [pSecond, Pi.add_apply, Pi.smul_apply, stdBasis, hikAlt, ↓reduceIte,
              smul_eq_mul, mul_zero, add_zero]
            exact hpStarI
          have hpSecondNe : pSecond ≠ pStar := by
            intro hEq
            have hkVal : pSecond kAlt = pStar kAlt := congrFun hEq kAlt
            simp only [pSecond, Pi.add_apply, Pi.smul_apply, stdBasis, ↓reduceIte,
              smul_eq_mul, mul_one] at hkVal
            linarith
          exact facet_illuminated_of_twoSkeleton_cover hconv hsk (Or.inr rfl)
            hpStarK hpStarQ hpStarI
            (Or.inl ⟨pSecond, hpSecondK, hpSecondQ, hpSecondI, hpSecondNe⟩)
            hyQ hyiTop
        · -- Unretreated upper facet `i ∉ E`: `r i = 1`, non-exceptional, and `K ∩ {z_i = 1} ⊆ Q_r`.
          have hri : r i = 1 := by simp [r, retreatBounds, hiE]
          have haOne : (a i + stdBasis i) i = r i := by
            rw [hri]
            exact (unit_chord_endpoints_coord hcube ha i).2
          have hInQ : ∀ z ∈ K, z i = r i → ∀ k : Fin 4, 0 ≤ z k ∧ z k ≤ r k := by
            intro z hzK hzi
            rw [hri] at hzi
            exact hUpInQ i hiE z hzK hzi
          have hNotExc : ¬ IsExceptionalFacet K r i (r i) := by
            rw [hri]
            exact not_isExceptionalFacet_of_le hrLeOne (hUpperNonExc i hiE)
          exact facet_illuminated_of_twoSkeleton_cover hconv hsk (Or.inr rfl)
            (ha i).2 (hInQ _ (ha i).2 haOne) haOne
            (Or.inr ⟨hInQ, hNotExc⟩)
            hyQ hyiTop
    have haZeroCoord := (unit_chord_endpoints_coord hcube ha 0).1
    exact orthotope_illuminated_of_boundary_cover hconv hBoundary
      (ha 0).1 (hLowInQ 0 (a 0) (ha 0).1 haZeroCoord) haZeroCoord hxQ
  · -- Points of `K` outside `Q_r` fall into one of the `|E|` retreated conical caps.
    intro x hxK hNotInQ
    push Not at hNotInQ
    obtain ⟨j, hxjGt⟩ := hNotInQ
    have hxjGtR : r j < x j := hxjGt (hcube x hxK j).1
    have hjE : j ∈ E := by
      by_contra hjNotE
      have hrj : r j = 1 := by simp [r, retreatBounds, hjNotE]
      rw [hrj] at hxjGtR
      linarith [(hcube x hxK j).2]
    have hrj : r j = 1 - δ := by simp [r, retreatBounds, hjE]
    rw [hrj] at hxjGtR
    refine ⟨j, hjE, hxjGtR, ?_⟩
    have hCone := hεCone j hjE x hxK
    have hxjLeOne : x j ≤ 1 := (hcube x hxK j).2
    have hAbs : |x j - 1| = 1 - x j := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [hAbs] at hCone
    have hStrict : ε j * ‖x - c j‖ < δ := by linarith
    exact (lt_div_iff₀ (hεPos j hjE)).mpr (by linarith)

/-! ## Section 5: Finite Indexing Helpers, Box Directions, and Unconditional `H_4 ≤ 92` -/

/-- Concatenation of `nBox` box directions and `nCap` cap directions into `Fin (nBox + nCap)`. -/
def combineDirections {nBox nCap : ℕ}
    (uBox : Fin nBox → (Fin 4 → ℝ)) (uCap : Fin nCap → (Fin 4 → ℝ))
    (idx : Fin (nBox + nCap)) : Fin 4 → ℝ :=
  if hlt : idx.val < nBox then uBox ⟨idx.val, hlt⟩
  else uCap ⟨idx.val - nBox, by omega⟩

private theorem combineDirections_ne_zero {nBox nCap : ℕ}
    {uBox : Fin nBox → (Fin 4 → ℝ)} {uCap : Fin nCap → (Fin 4 → ℝ)}
    (huBox : ∀ m, uBox m ≠ 0) (huCap : ∀ s, uCap s ≠ 0)
    (idx : Fin (nBox + nCap)) : combineDirections uBox uCap idx ≠ 0 := by
  dsimp [combineDirections]
  split_ifs
  · exact huBox _
  · exact huCap _

private theorem combineDirections_apply_box {nBox nCap : ℕ}
    (uBox : Fin nBox → (Fin 4 → ℝ)) (uCap : Fin nCap → (Fin 4 → ℝ))
    (m : Fin nBox) :
    combineDirections uBox uCap ⟨m.val, by omega⟩ = uBox m := by
  simp [combineDirections, m.isLt]

private theorem combineDirections_apply_cap {nBox nCap : ℕ}
    (uBox : Fin nBox → (Fin 4 → ℝ)) (uCap : Fin nCap → (Fin 4 → ℝ))
    (s : Fin nCap) :
    combineDirections uBox uCap ⟨nBox + s.val, by omega⟩ = uCap s := by
  dsimp [combineDirections]
  split_ifs with hlt
  · omega
  · congr 1
    ext
    dsimp
    omega

private theorem exists_two_cover_of_card_le_two :
    ∀ E : Finset (Fin 4), E.card ≤ 2 →
      ∃ g : Fin 2 → Fin 4, ∀ j ∈ E, ∃ s : Fin 2, g s = j := by
  decide +kernel

private theorem exists_three_cover_of_erase :
    ∀ jKeep : Fin 4,
      ∃ g : Fin 3 → Fin 4, (∀ s : Fin 3, g s ≠ jKeep) ∧
        ∀ j : Fin 4, j ≠ jKeep → ∃ s : Fin 3, g s = j := by
  decide +kernel

private theorem exists_two_cover_of_erase_pair :
    ∀ (iPair jPair : Fin 4), iPair ≠ jPair →
      ∃ g : Fin 2 → Fin 4,
        ∀ k : Fin 4, k ≠ iPair → k ≠ jPair → ∃ s : Fin 2, g s = k := by
  decide +kernel

/-- An exceptional contact `c` on `{x_j = 1}` of `K ⊆ [0, 1]^4` never lies in `interior K`. -/
private theorem top_contact_not_mem_interior {K : Set (Fin 4 → ℝ)}
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    {c : Fin 4 → ℝ} {j : Fin 4} (hcTop : c j = 1) :
    c ∉ interior K := by
  intro hcInt
  have hLt := (interior_coord_strict_of_unitCube hcube hcInt j).2
  linarith

/-- Scaled box-illumination lemma for `strictTwoSkeletonBox` (`89` boxes) on any orthotope `Q_r`
with `0 < r k ≤ 1`: the `89` chord-box directions are nonzero and illuminate `InTwoSkeleton r`. -/
private theorem strictBoxCover_illuminates_twoSkeleton {K : Set (Fin 4 → ℝ)} (hconv : Convex ℝ K)
    {o : Fin 4 → ℝ} (ho : o ∈ interior K)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    {r : Fin 4 → ℝ} (hrBounds : ∀ k : Fin 4, 0 < r k ∧ r k ≤ 1) :
    let uBox : Fin 89 → (Fin 4 → ℝ) := fun m =>
      chordBoxDir o a
        (fun k => ((strictTwoSkeletonBox m k).1 : ℝ) * r k)
        (fun k => ((strictTwoSkeletonBox m k).2 : ℝ) * r k)
    (∀ m : Fin 89, uBox m ≠ 0) ∧
      (∀ w, InTwoSkeleton r w → ∃ m : Fin 89, Illuminates K (uBox m) w) := by
  refine ⟨fun m => chordBoxDir_ne_zero _ _ _ _, fun w hw => ?_⟩
  obtain ⟨m, hm⟩ := scaled_strictTwoSkeletonBox_covers_twoSkeleton (fun k => (hrBounds k).1) hw
  refine ⟨m, chordBoxDir_illuminates_box hconv ho (fun k => (ha k).1) (fun k => (ha k).2)
    (fun k => ?_) ?_ (fun k => ⟨by linarith [(hm k).1], by linarith [(hm k).2]⟩)⟩
  · have hVal := (strictTwoSkeletonBox_valid m k).2.1
    have hReal : ((strictTwoSkeletonBox m k).1 : ℝ) ≤ (strictTwoSkeletonBox m k).2 := by
      exact_mod_cast hVal
    exact mul_le_mul_of_nonneg_right hReal (le_of_lt (hrBounds k).1)
  · have hLeSide : (∑ k : Fin 4, (((strictTwoSkeletonBox m k).2 : ℝ) * r k -
        ((strictTwoSkeletonBox m k).1 : ℝ) * r k)) ≤
        ((strictTwoSkeletonBox m).sideSum : ℝ) := by
      have hCast : ((strictTwoSkeletonBox m).sideSum : ℝ) =
          ∑ k : Fin 4, (((strictTwoSkeletonBox m k).2 : ℝ) - (strictTwoSkeletonBox m k).1) := by
        dsimp [QBox.sideSum, QBox.width]
        push_cast
        rfl
      rw [hCast]
      refine Finset.sum_le_sum fun k _ => ?_
      have hVal := (strictTwoSkeletonBox_valid m k).2.1
      have hDiffNonneg : 0 ≤ ((strictTwoSkeletonBox m k).2 : ℝ) -
          (strictTwoSkeletonBox m k).1 := by
        have hReal : ((strictTwoSkeletonBox m k).1 : ℝ) ≤ (strictTwoSkeletonBox m k).2 := by
          exact_mod_cast hVal
        linarith
      calc (((strictTwoSkeletonBox m k).2 : ℝ) * r k -
              ((strictTwoSkeletonBox m k).1 : ℝ) * r k)
          = (((strictTwoSkeletonBox m k).2 : ℝ) - (strictTwoSkeletonBox m k).1) * r k := by ring
        _ ≤ (((strictTwoSkeletonBox m k).2 : ℝ) - (strictTwoSkeletonBox m k).1) * 1 :=
            mul_le_mul_of_nonneg_left (hrBounds k).2 hDiffNonneg
        _ = ((strictTwoSkeletonBox m k).2 : ℝ) - (strictTwoSkeletonBox m k).1 := mul_one _
    have hSideLt : ((strictTwoSkeletonBox m).sideSum : ℝ) < 1 := by
      exact_mod_cast strictTwoSkeletonBox_sideSum_lt_one m
    exact lt_of_le_of_lt hLeSide hSideLt

/-- Scaled box-illumination lemma for `symmetricQuarterBox` (`88` boxes) under 3-axis retreat
`r = retreatBounds (Finset.univ.erase jKeep) δ` (`0 < δ < 1`). -/
private theorem symmetricQuarterBox_threeAxis_illuminates_twoSkeleton {K : Set (Fin 4 → ℝ)}
    (hconv : Convex ℝ K) {o : Fin 4 → ℝ} (ho : o ∈ interior K)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (jKeep : Fin 4) {δ : ℝ} (hδPos : 0 < δ) (hδLtOne : δ < 1) :
    let r := retreatBounds (Finset.univ.erase jKeep) δ
    let uBox : Fin 88 → (Fin 4 → ℝ) := fun m =>
      chordBoxDir o a
        (fun k => ((symmetricQuarterBox m k).1 : ℝ) * r k)
        (fun k => ((symmetricQuarterBox m k).2 : ℝ) * r k)
    (∀ m : Fin 88, uBox m ≠ 0) ∧
      (∀ w, InTwoSkeleton r w → ∃ m : Fin 88, Illuminates K (uBox m) w) := by
  intro r uBox
  have hrPos : ∀ k : Fin 4, 0 < r k := by
    intro k
    dsimp [r, retreatBounds]
    split_ifs <;> linarith
  refine ⟨fun m => chordBoxDir_ne_zero _ _ _ _, fun w hw => ?_⟩
  obtain ⟨m, hm⟩ := scaled_symmetricQuarterBox_covers_twoSkeleton hrPos hw
  refine ⟨m, chordBoxDir_illuminates_box hconv ho (fun k => (ha k).1) (fun k => (ha k).2)
    (fun k => ?_) ?_ (fun k => ⟨by linarith [(hm k).1], by linarith [(hm k).2]⟩)⟩
  · have hVal := (symmetricQuarterBox_valid m k).2.1
    have hReal : ((symmetricQuarterBox m k).1 : ℝ) ≤ (symmetricQuarterBox m k).2 := by
      exact_mod_cast hVal
    exact mul_le_mul_of_nonneg_right hReal (le_of_lt (hrPos k))
  · have hSideOne : (∑ k : Fin 4, ((symmetricQuarterBox m).width k : ℝ)) = 1 := by
      have hQ := symmetricQuarterBox_sideSum m
      dsimp [QBox.sideSum] at hQ
      exact_mod_cast hQ
    have hThreeGe : (1 / 4 : ℝ) ≤
        ∑ k ∈ Finset.univ.erase jKeep, ((symmetricQuarterBox m).width k : ℝ) := by
      have hQ : ((1 / 4 : ℚ) : ℝ) ≤
          ((∑ k ∈ Finset.univ.erase jKeep, (symmetricQuarterBox m).width k : ℚ) : ℝ) := by
        exact_mod_cast symmetricQuarterBox_threeAxis_width_ge_quarter m jKeep
      simpa using hQ
    have hSplit : (∑ k : Fin 4, (((symmetricQuarterBox m k).2 : ℝ) * r k -
        ((symmetricQuarterBox m k).1 : ℝ) * r k)) =
        (∑ k : Fin 4, ((symmetricQuarterBox m).width k : ℝ)) -
        δ * (∑ k ∈ Finset.univ.erase jKeep, ((symmetricQuarterBox m).width k : ℝ)) := by
      have hTerm : ∀ k : Fin 4,
          (((symmetricQuarterBox m k).2 : ℝ) * r k -
            ((symmetricQuarterBox m k).1 : ℝ) * r k) =
          ((symmetricQuarterBox m).width k : ℝ) -
            (if k ∈ Finset.univ.erase jKeep then δ * ((symmetricQuarterBox m).width k : ℝ) else 0) := by
        intro k
        dsimp [r, retreatBounds, QBox.width]
        push_cast
        split_ifs <;> ring
      simp_rw [hTerm]
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
      have hFilt : Finset.univ.filter (fun k : Fin 4 => k ∈ Finset.univ.erase jKeep) =
          Finset.univ.erase jKeep := by
        ext k
        simp
      rw [hFilt, ← Finset.mul_sum]
    rw [hSplit, hSideOne]
    nlinarith

/-- Scaled box-illumination lemma for `symmetricQuarterBox` (`88` boxes) under full 4-axis retreat
`r = retreatBounds Finset.univ δ = fun _ => 1 - δ` (`0 < δ < 1`). -/
private theorem symmetricQuarterBox_fourAxis_illuminates_twoSkeleton {K : Set (Fin 4 → ℝ)}
    (hconv : Convex ℝ K) {o : Fin 4 → ℝ} (ho : o ∈ interior K)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    {δ : ℝ} (hδPos : 0 < δ) (hδLtOne : δ < 1) :
    let r := retreatBounds Finset.univ δ
    let uBox : Fin 88 → (Fin 4 → ℝ) := fun m =>
      chordBoxDir o a
        (fun k => ((symmetricQuarterBox m k).1 : ℝ) * r k)
        (fun k => ((symmetricQuarterBox m k).2 : ℝ) * r k)
    (∀ m : Fin 88, uBox m ≠ 0) ∧
      (∀ w, InTwoSkeleton r w → ∃ m : Fin 88, Illuminates K (uBox m) w) := by
  intro r uBox
  have hrEq : ∀ k : Fin 4, r k = 1 - δ := fun k => by simp [r, retreatBounds]
  have hrPos : ∀ k : Fin 4, 0 < r k := fun k => by rw [hrEq k]; linarith
  refine ⟨fun m => chordBoxDir_ne_zero _ _ _ _, fun w hw => ?_⟩
  obtain ⟨m, hm⟩ := scaled_symmetricQuarterBox_covers_twoSkeleton hrPos hw
  refine ⟨m, chordBoxDir_illuminates_box hconv ho (fun k => (ha k).1) (fun k => (ha k).2)
    (fun k => ?_) ?_ (fun k => ⟨by linarith [(hm k).1], by linarith [(hm k).2]⟩)⟩
  · have hVal := (symmetricQuarterBox_valid m k).2.1
    have hReal : ((symmetricQuarterBox m k).1 : ℝ) ≤ (symmetricQuarterBox m k).2 := by
      exact_mod_cast hVal
    exact mul_le_mul_of_nonneg_right hReal (le_of_lt (hrPos k))
  · have hSideOne : (∑ k : Fin 4, ((symmetricQuarterBox m).width k : ℝ)) = 1 := by
      have hQ := symmetricQuarterBox_sideSum m
      dsimp [QBox.sideSum] at hQ
      exact_mod_cast hQ
    have hEqSum : (∑ k : Fin 4, (((symmetricQuarterBox m k).2 : ℝ) * r k -
        ((symmetricQuarterBox m k).1 : ℝ) * r k)) = 1 - δ := by
      have hTerm : ∀ k : Fin 4,
          (((symmetricQuarterBox m k).2 : ℝ) * r k -
            ((symmetricQuarterBox m k).1 : ℝ) * r k) =
          (1 - δ) * ((symmetricQuarterBox m).width k : ℝ) := by
        intro k
        rw [hrEq k]
        dsimp [QBox.width]
        push_cast
        ring
      simp_rw [hTerm, ← Finset.mul_sum, hSideOne]
      ring
    rw [hEqSum]
    linarith

/-- Choosing a positive retreat `δ ∈ (0, δMax)` small enough that `δ / ε j < rad j` for every
`j ∈ E`. -/
private theorem exists_delta_below_cap_radii (E : Finset (Fin 4))
    {δMax : ℝ} (hδMaxPos : 0 < δMax)
    {ε rad : Fin 4 → ℝ} (hεPos : ∀ j ∈ E, 0 < ε j) (hRadPos : ∀ j ∈ E, 0 < rad j) :
    ∃ δ : ℝ, 0 < δ ∧ δ < δMax ∧ ∀ j ∈ E, δ / ε j < rad j := by
  have hCap : ∃ δCap : ℝ, 0 < δCap ∧ ∀ j : Fin 4, j ∈ E → δCap ≤ (ε j * rad j) / 2 := by
    refine exists_pos_forall_fin_four
      (fun _ _ _ hle hP hj => le_trans hle (hP hj)) fun j => ?_
    by_cases hj : j ∈ E
    · exact ⟨(ε j * rad j) / 2, half_pos (mul_pos (hεPos j hj) (hRadPos j hj)), fun _ => le_rfl⟩
    · exact ⟨1, one_pos, fun hjAbs => (hj hjAbs).elim⟩
  obtain ⟨δCap, hδCapPos, hδCap⟩ := hCap
  let δ : ℝ := min (δMax / 2) δCap
  have hδPos : 0 < δ := lt_min (half_pos hδMaxPos) hδCapPos
  have hδLtMax : δ < δMax := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδMaxPos)
  refine ⟨δ, hδPos, hδLtMax, fun j hj => ?_⟩
  have hBound : δ ≤ (ε j * rad j) / 2 := le_trans (min_le_right _ _) (hδCap j hj)
  have hProdPos : 0 < ε j * rad j := mul_pos (hεPos j hj) (hRadPos j hj)
  have hStrict : δ < rad j * ε j := by linarith
  exact (div_lt_iff₀ (hεPos j hj)).mpr hStrict

/-- Extracting total contact and conical-constant maps `(c, ε)` for the exceptional upper-facet set
`E = {j : Fin 4 | IsExceptionalFacet K (fun _ => 1) j 1}`. -/
private theorem extract_exceptional_upper_contacts (K : Set (Fin 4 → ℝ)) :
    ∃ (E : Finset (Fin 4)) (c : Fin 4 → (Fin 4 → ℝ)) (ε : Fin 4 → ℝ),
      (∀ j : Fin 4, j ∈ E ↔ IsExceptionalFacet K (fun _ => 1) j 1) ∧
      (∀ j ∈ E, c j ∈ K) ∧
      (∀ j ∈ E, c j j = 1) ∧
      (∀ j ∈ E, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1) ∧
      (∀ j ∈ E, ∀ y ∈ K, y j = 1 → y = c j) ∧
      (∀ j ∈ E, 0 < ε j) ∧
      (∀ j ∈ E, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|) := by
  classical
  let E : Finset (Fin 4) := Finset.univ.filter (fun j : Fin 4 => IsExceptionalFacet K (fun _ => 1) j 1)
  have hMemE : ∀ j : Fin 4, j ∈ E ↔ IsExceptionalFacet K (fun _ => 1) j 1 := by
    intro j
    simp [E]
  have hChoice : ∀ j : Fin 4, ∃ (cj : Fin 4 → ℝ) (εj : ℝ),
      j ∈ E → cj ∈ K ∧ cj j = 1 ∧ (∀ k : Fin 4, k ≠ j → 0 < cj k ∧ cj k < 1) ∧
        (∀ y ∈ K, y j = 1 → y = cj) ∧ 0 < εj ∧ (∀ y ∈ K, εj * ‖y - cj‖ ≤ |y j - 1|) := by
    intro j
    by_cases hj : j ∈ E
    · obtain ⟨cj, hcjK, hcjTop, hcjRel, hcjUniq, εj, hεjPos, hεjCone⟩ := (hMemE j).mp hj
      exact ⟨cj, εj, fun _ => ⟨hcjK, hcjTop, hcjRel, hcjUniq, hεjPos, fun y hy => by simpa [hcjTop] using hεjCone y hy⟩⟩
    · exact ⟨0, 1, fun hjAbs => (hj hjAbs).elim⟩
  choose c ε hSpec using hChoice
  exact ⟨E, c, ε, hMemE,
    fun j hj => (hSpec j hj).1,
    fun j hj => (hSpec j hj).2.1,
    fun j hj => (hSpec j hj).2.2.1,
    fun j hj => (hSpec j hj).2.2.2.1,
    fun j hj => (hSpec j hj).2.2.2.2.1,
    fun j hj => (hSpec j hj).2.2.2.2.2⟩

/-! ## Section 6: Main Covering and Case-2 Reduction Theorems (`H_4 ≤ 92` and `91` Reductions) -/

/-- **Unconditional Case-1 Illumination Theorem (`≤ 3` Exceptional Upper Facets ⇒ `91` Directions)**:
Every normalized compact convex body `K ⊆ [0, 1]^4` with nonempty interior, four axis-parallel
unit chords, non-exceptional lower facets, and at least one non-exceptional upper facet
(`∃ jKeep : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) jKeep 1`) is illuminated by `91` nonzero
directions (and therefore covered by `91` smaller positive homothets). -/
theorem illuminatedBy_ninety_one_of_le_three_exceptional {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {jKeep : Fin 4} (hjKeep : ¬ IsExceptionalFacet K (fun _ => 1) jKeep 1) :
    ∃ u : Fin 91 → (Fin 4 → ℝ), IlluminatedBy K u := by
  classical
  obtain ⟨o, ho⟩ := hint
  obtain ⟨E, c, ε, hMemE, hcMem, hcTop, hcRel, hcUniq, hεPos, hεCone⟩ :=
    extract_exceptional_upper_contacts K
  have hUpperNonExc : ∀ i : Fin 4, i ∉ E → ¬ IsExceptionalFacet K (fun _ => 1) i 1 :=
    fun i hiNot => fun hExc => hiNot ((hMemE i).mpr hExc)
  have hjKeepNotE : jKeep ∉ E := fun hIn => hjKeep ((hMemE jKeep).mp hIn)
  have hESub : E ⊆ Finset.univ.erase jKeep := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun hEq => hjKeepNotE (hEq ▸ hj), Finset.mem_univ j⟩
  have hCardLeThree : E.card ≤ 3 := by
    have hEraseCard : (Finset.univ.erase jKeep).card = 3 := by fin_cases jKeep <;> decide
    simpa [hEraseCard] using Finset.card_le_card hESub
  -- Inward cap directions `o - c j` illuminate open balls `B(c j, rad j)` for every `j ∈ E`.
  have hInward : ∀ j : Fin 4, ∃ rad : ℝ, 0 < rad ∧
      (j ∈ E → o - c j ≠ 0 ∧ ∀ {x : Fin 4 → ℝ}, ‖x - c j‖ < rad → Illuminates K (o - c j) x) := by
    intro j
    by_cases hj : j ∈ E
    · have hNotInt := top_contact_not_mem_interior hcube (hcTop j hj)
      obtain ⟨hne, hIllum⟩ := inward_dir_ne_zero_and_illuminates ho hNotInt
      obtain ⟨rad, hRadPos, hBall⟩ := exists_ball_illuminated_of_illuminates hIllum
      exact ⟨rad, hRadPos, fun _ => ⟨hne, hBall⟩⟩
    · exact ⟨1, one_pos, fun hjAbs => (hj hjAbs).elim⟩
  choose rad hRadPos hRadSpec using hInward
  obtain ⟨δMax, hδMaxPos, _, hDecomp⟩ := exists_partial_retreat_decomposition
    hcomp hconv hcube ho ha hLower E hUpperNonExc hcMem hcTop hcRel hcUniq hεPos hεCone
  obtain ⟨δ, hδPos, hδLtMax, hδCap⟩ :=
    exists_delta_below_cap_radii E hδMaxPos hεPos (fun j hj => hRadPos j)
  obtain ⟨hrBounds, hFillQ, hCaps⟩ := hDecomp hδPos hδLtMax
  by_cases hCardLeTwo : E.card ≤ 2
  · -- Subcase `|E| ≤ 2`: `89` strict dyadic boxes + `2` cap slots = `91` directions.
    obtain ⟨g, hgCover⟩ := exists_two_cover_of_card_le_two E hCardLeTwo
    let r := retreatBounds E δ
    let uBox : Fin 89 → (Fin 4 → ℝ) := fun m =>
      chordBoxDir o a
        (fun k => ((strictTwoSkeletonBox m k).1 : ℝ) * r k)
        (fun k => ((strictTwoSkeletonBox m k).2 : ℝ) * r k)
    let uCap : Fin 2 → (Fin 4 → ℝ) := fun s =>
      if g s ∈ E then o - c (g s) else stdBasis 0
    have hBoxSpec := strictBoxCover_illuminates_twoSkeleton hconv ho ha hrBounds
    have huCapNe : ∀ s : Fin 2, uCap s ≠ 0 := by
      intro s
      dsimp [uCap]
      split_ifs with hgs
      · exact (hRadSpec (g s) hgs).1
      · exact stdBasis_ne_zero 0
    let uComb : Fin (89 + 2) → (Fin 4 → ℝ) := combineDirections uBox uCap
    refine ⟨uComb ∘ Fin.cast (by decide : 91 = 89 + 2),
      fun idx => combineDirections_ne_zero hBoxSpec.1 huCapNe _, fun x hxFr => ?_⟩
    have hxK : x ∈ K := hcomp.isClosed.frontier_subset hxFr
    by_cases hxInQ : ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ r k
    · obtain ⟨m, hm⟩ := hFillQ hBoxSpec.2 x hxInQ
      refine ⟨⟨m.val, by omega⟩, ?_⟩
      simpa [uComb, Function.comp_apply, Fin.cast, combineDirections_apply_box] using hm
    · obtain ⟨j, hjE, _, hDist⟩ := hCaps x hxK hxInQ
      obtain ⟨s, hgsEq⟩ := hgCover j hjE
      refine ⟨⟨89 + s.val, by omega⟩, ?_⟩
      have huCapVal : uCap s = o - c j := by
        simp [uCap, hgsEq, hjE]
      have hIllumX : Illuminates K (o - c j) x :=
        (hRadSpec j hjE).2 (lt_trans hDist (hδCap j hjE))
      have hCombEq : (uComb ∘ Fin.cast (by decide : 91 = 89 + 2)) ⟨89 + s.val, by omega⟩ =
          uCap s := by
        simpa [uComb, Function.comp_apply, Fin.cast] using combineDirections_apply_cap uBox uCap s
      rwa [hCombEq, huCapVal]
  · -- Subcase `|E| = 3`: `E = Finset.univ.erase jKeep`; `88` quarter boxes + `3` caps = `91`.
    have hCardThree : E.card = 3 := by omega
    have hEraseCard : (Finset.univ.erase jKeep).card ≤ E.card := by
      have hc : (Finset.univ.erase jKeep).card = 3 := by fin_cases jKeep <;> decide
      omega
    have hEEq : E = Finset.univ.erase jKeep := Finset.eq_of_subset_of_card_le hESub hEraseCard
    obtain ⟨g, hgNe, hgCover⟩ := exists_three_cover_of_erase jKeep
    have hδLtOne : δ < 1 := by
      have hgZeroE : g 0 ∈ E := by
        rw [hEEq]
        exact Finset.mem_erase.mpr ⟨hgNe 0, Finset.mem_univ _⟩
      have hrPosZero := (hrBounds (g 0)).1
      simp only [retreatBounds, hgZeroE, ↓reduceIte] at hrPosZero
      linarith
    let r := retreatBounds E δ
    let uBox : Fin 88 → (Fin 4 → ℝ) := fun m =>
      chordBoxDir o a
        (fun k => ((symmetricQuarterBox m k).1 : ℝ) * r k)
        (fun k => ((symmetricQuarterBox m k).2 : ℝ) * r k)
    let uCap : Fin 3 → (Fin 4 → ℝ) := fun s => o - c (g s)
    have hBoxSpec : (∀ m : Fin 88, uBox m ≠ 0) ∧
        (∀ w, InTwoSkeleton r w → ∃ m : Fin 88, Illuminates K (uBox m) w) := by
      dsimp [uBox, r]
      rw [hEEq]
      exact symmetricQuarterBox_threeAxis_illuminates_twoSkeleton hconv ho ha jKeep hδPos hδLtOne
    have hgInE : ∀ s : Fin 3, g s ∈ E := fun s => by
      rw [hEEq]
      exact Finset.mem_erase.mpr ⟨hgNe s, Finset.mem_univ _⟩
    have huCapNe : ∀ s : Fin 3, uCap s ≠ 0 := fun s => (hRadSpec (g s) (hgInE s)).1
    let uComb : Fin (88 + 3) → (Fin 4 → ℝ) := combineDirections uBox uCap
    refine ⟨uComb ∘ Fin.cast (by decide : 91 = 88 + 3),
      fun idx => combineDirections_ne_zero hBoxSpec.1 huCapNe _, fun x hxFr => ?_⟩
    have hxK : x ∈ K := hcomp.isClosed.frontier_subset hxFr
    by_cases hxInQ : ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ r k
    · obtain ⟨m, hm⟩ := hFillQ hBoxSpec.2 x hxInQ
      refine ⟨⟨m.val, by omega⟩, ?_⟩
      simpa [uComb, Function.comp_apply, Fin.cast, combineDirections_apply_box] using hm
    · obtain ⟨j, hjE, _, hDist⟩ := hCaps x hxK hxInQ
      have hjNe : j ≠ jKeep := fun hEq => hjKeepNotE (hEq ▸ hjE)
      obtain ⟨s, hgsEq⟩ := hgCover j hjNe
      refine ⟨⟨88 + s.val, by omega⟩, ?_⟩
      have hCombEq : (uComb ∘ Fin.cast (by decide : 91 = 88 + 3)) ⟨88 + s.val, by omega⟩ =
          o - c j := by
        have hApp := combineDirections_apply_cap uBox uCap s
        simpa [uComb, uCap, hgsEq, Function.comp_apply, Fin.cast] using hApp
      rw [hCombEq]
      exact (hRadSpec j hjE).2 (lt_trans hDist (hδCap j hjE))

/-- Covering corollary of `illuminatedBy_ninety_one_of_le_three_exceptional`. -/
theorem coveredBySmallerHomothets_ninety_one_of_le_three_exceptional {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {jKeep : Fin 4} (hjKeep : ¬ IsExceptionalFacet K (fun _ => 1) jKeep 1) :
    CoveredBySmallerHomothets K 91 := by
  obtain ⟨u, hu⟩ := illuminatedBy_ninety_one_of_le_three_exceptional
    hcomp hconv hint hcube ha hLower hjKeep
  exact coveredBySmallerHomothets_of_illuminatedBy (by decide) hcomp hconv hint hu

/-- **Clean-Room Unconditional Four-Dimensional Hadwiger Covering Bound (`H_4 ≤ 92`)**:
Every compact convex body `KInit ⊆ ℝ^4` with nonempty interior can be covered by `92` smaller
positive homothets of itself. -/
theorem coveredBySmallerHomothets_ninety_two {KInit : Set (Fin 4 → ℝ)}
    (hcompInit : IsCompact KInit) (hconvInit : Convex ℝ KInit)
    (hintInit : (interior KInit).Nonempty) :
    CoveredBySmallerHomothets KInit 92 := by
  obtain ⟨T, hcomp, hconv, hint, hcube, ⟨a, ha⟩, _, hLower⟩ :=
    exists_normalized_maxDet_body hcompInit hconvInit hintInit
  let K := T '' KInit
  suffices hIllumK : ∃ u : Fin 92 → (Fin 4 → ℝ), IlluminatedBy K u by
    obtain ⟨u, hu⟩ := hIllumK
    have huInit := illuminatedBy_of_affineEquiv T hu
    exact coveredBySmallerHomothets_of_illuminatedBy (by decide) hcompInit hconvInit hintInit huInit
  by_cases hHasNonExc : ∃ jKeep : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) jKeep 1
  · obtain ⟨jKeep, hjKeep⟩ := hHasNonExc
    obtain ⟨uNinetyOne, huNinetyOne⟩ := illuminatedBy_ninety_one_of_le_three_exceptional
      hcomp hconv hint hcube ha hLower hjKeep
    exact illuminatedBy_mono (by decide) (by decide) huNinetyOne
  · push Not at hHasNonExc
    obtain ⟨o, ho⟩ := hint
    obtain ⟨E, c, ε, hMemE, hcMem, hcTop, hcRel, hcUniq, hεPos, hεCone⟩ :=
      extract_exceptional_upper_contacts K
    have hEEq : E = Finset.univ := by
      ext j
      simp only [Finset.mem_univ, iff_true]
      exact (hMemE j).mpr (hHasNonExc j)
    have hUpperNonExc : ∀ i : Fin 4, i ∉ E → ¬ IsExceptionalFacet K (fun _ => 1) i 1 :=
      fun i hiNot => (hiNot (hEEq ▸ Finset.mem_univ i)).elim
    have hInward : ∀ j : Fin 4, ∃ rad : ℝ, 0 < rad ∧
        o - c j ≠ 0 ∧ ∀ {x : Fin 4 → ℝ}, ‖x - c j‖ < rad → Illuminates K (o - c j) x := by
      intro j
      have hjE : j ∈ E := hEEq ▸ Finset.mem_univ j
      have hNotInt := top_contact_not_mem_interior hcube (hcTop j hjE)
      obtain ⟨hne, hIllum⟩ := inward_dir_ne_zero_and_illuminates ho hNotInt
      obtain ⟨rad, hRadPos, hBall⟩ := exists_ball_illuminated_of_illuminates hIllum
      exact ⟨rad, hRadPos, hne, hBall⟩
    choose rad hRadPos hRadNe hRadBall using hInward
    obtain ⟨δMax, hδMaxPos, hδMaxLtOne, hDecomp⟩ := exists_partial_retreat_decomposition
      hcomp hconv hcube ho ha hLower E hUpperNonExc hcMem hcTop hcRel hcUniq hεPos hεCone
    obtain ⟨δ, hδPos, hδLtMax, hδCap⟩ :=
      exists_delta_below_cap_radii E hδMaxPos hεPos (fun j _ => hRadPos j)
    obtain ⟨_, hFillQ, hCaps⟩ := hDecomp hδPos hδLtMax
    let r := retreatBounds E δ
    let uBox : Fin 88 → (Fin 4 → ℝ) := fun m =>
      chordBoxDir o a
        (fun k => ((symmetricQuarterBox m k).1 : ℝ) * r k)
        (fun k => ((symmetricQuarterBox m k).2 : ℝ) * r k)
    let uCap : Fin 4 → (Fin 4 → ℝ) := fun j => o - c j
    have hBoxSpec : (∀ m : Fin 88, uBox m ≠ 0) ∧
        (∀ w, InTwoSkeleton r w → ∃ m : Fin 88, Illuminates K (uBox m) w) := by
      dsimp [uBox, r]
      rw [hEEq]
      exact symmetricQuarterBox_fourAxis_illuminates_twoSkeleton hconv ho ha hδPos
        (lt_trans hδLtMax hδMaxLtOne)
    let uComb : Fin (88 + 4) → (Fin 4 → ℝ) := combineDirections uBox uCap
    refine ⟨uComb ∘ Fin.cast (by decide : 92 = 88 + 4),
      fun idx => combineDirections_ne_zero hBoxSpec.1 hRadNe _, fun x hxFr => ?_⟩
    have hxK : x ∈ K := hcomp.isClosed.frontier_subset hxFr
    by_cases hxInQ : ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ r k
    · obtain ⟨m, hm⟩ := hFillQ hBoxSpec.2 x hxInQ
      refine ⟨⟨m.val, by omega⟩, ?_⟩
      simpa [uComb, Function.comp_apply, Fin.cast, combineDirections_apply_box] using hm
    · obtain ⟨j, hjE, _, hDist⟩ := hCaps x hxK hxInQ
      refine ⟨⟨88 + j.val, by omega⟩, ?_⟩
      have hCombEq : (uComb ∘ Fin.cast (by decide : 92 = 88 + 4)) ⟨88 + j.val, by omega⟩ =
          o - c j := by
        simpa [uComb, uCap, Function.comp_apply, Fin.cast] using
          combineDirections_apply_cap uBox uCap j
      rw [hCombEq]
      exact hRadBall j (lt_trans hDist (hδCap j hjE))

/-- **Case-2 Subcase 2a Illumination Theorem (`88 + 1 + 2 = 91` via Shared Tip Illumination)**:
Suppose `K ⊆ [0, 1]^4` has four exceptional upper facets with unique contacts `c : Fin 4 → (Fin 4 → ℝ)`
and conical constants `ε : Fin 4 → ℝ`, and suppose some pair `iPair ≠ jPair` satisfies
`∀ w ∈ DiffPolar K, ∑ k, w k * (c iPair k - c jPair k) < 1` (which holds automatically whenever
`∑ k, |c iPair k - c jPair k| < 1`). Then `K` is illuminated by `91` nonzero directions. -/
theorem illuminatedBy_ninety_one_of_shared_tip {K : Set (Fin 4 → ℝ)}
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
    {iPair jPair : Fin 4} (hnePair : iPair ≠ jPair)
    (hPolarLt : ∀ w ∈ DiffPolar K, (∑ k : Fin 4, w k * (c iPair k - c jPair k)) < 1) :
    ∃ u : Fin 91 → (Fin 4 → ℝ), IlluminatedBy K u := by
  obtain ⟨o, ho⟩ := hint
  obtain ⟨dShared, hdSharedNe, hIllumFirst, hIllumSecond⟩ :=
    (shared_tip_direction_iff_polar_lt_one hcomp hconv ⟨o, ho⟩
      (hcMem iPair) (hcMem jPair)).mpr hPolarLt
  obtain ⟨radFirst, hRadFirstPos, hBallFirst⟩ :=
    exists_ball_illuminated_of_illuminates hIllumFirst
  obtain ⟨radSecond, hRadSecondPos, hBallSecond⟩ :=
    exists_ball_illuminated_of_illuminates hIllumSecond
  have hInward : ∀ j : Fin 4, ∃ rad : ℝ, 0 < rad ∧
      o - c j ≠ 0 ∧ ∀ {x : Fin 4 → ℝ}, ‖x - c j‖ < rad → Illuminates K (o - c j) x := by
    intro j
    have hNotInt := top_contact_not_mem_interior hcube (hcTop j)
    obtain ⟨hne, hIllum⟩ := inward_dir_ne_zero_and_illuminates ho hNotInt
    obtain ⟨rad, hRadPos, hBall⟩ := exists_ball_illuminated_of_illuminates hIllum
    exact ⟨rad, hRadPos, hne, hBall⟩
  choose radIn hRadInPos hRadInNe hRadInBall using hInward
  let radEff : Fin 4 → ℝ := fun j =>
    if j = iPair then radFirst else if j = jPair then radSecond else radIn j
  have hRadEffPos : ∀ j : Fin 4, 0 < radEff j := by
    intro j
    dsimp [radEff]
    split_ifs
    · exact hRadFirstPos
    · exact hRadSecondPos
    · exact hRadInPos j
  obtain ⟨δMax, hδMaxPos, hδMaxLtOne, hDecomp⟩ := exists_partial_retreat_decomposition
    hcomp hconv hcube ho ha hLower Finset.univ
    (fun i hiNot => (hiNot (Finset.mem_univ i)).elim)
    (fun j _ => hcMem j) (fun j _ => hcTop j) (fun j _ => hcRel j)
    (fun j _ => hcUniq j) (fun j _ => hεPos j) (fun j _ => hεCone j)
  obtain ⟨δ, hδPos, hδLtMax, hδCap⟩ :=
    exists_delta_below_cap_radii Finset.univ hδMaxPos (fun j _ => hεPos j)
      (fun j _ => hRadEffPos j)
  obtain ⟨_, hFillQ, hCaps⟩ := hDecomp hδPos hδLtMax
  obtain ⟨g, hgRest⟩ := exists_two_cover_of_erase_pair iPair jPair hnePair
  let r := retreatBounds Finset.univ δ
  let uBox : Fin 88 → (Fin 4 → ℝ) := fun m =>
    chordBoxDir o a
      (fun k => ((symmetricQuarterBox m k).1 : ℝ) * r k)
      (fun k => ((symmetricQuarterBox m k).2 : ℝ) * r k)
  let uCap : Fin 3 → (Fin 4 → ℝ) := fun s =>
    if s.val = 0 then dShared else if s.val = 1 then o - c (g 0) else o - c (g 1)
  have hBoxSpec := symmetricQuarterBox_fourAxis_illuminates_twoSkeleton hconv ho ha hδPos
    (lt_trans hδLtMax hδMaxLtOne)
  have huCapNe : ∀ s : Fin 3, uCap s ≠ 0 := by
    intro s
    fin_cases s
    · exact hdSharedNe
    · exact hRadInNe (g 0)
    · exact hRadInNe (g 1)
  let uComb : Fin (88 + 3) → (Fin 4 → ℝ) := combineDirections uBox uCap
  refine ⟨uComb ∘ Fin.cast (by decide : 91 = 88 + 3),
    fun idx => combineDirections_ne_zero hBoxSpec.1 huCapNe _, fun x hxFr => ?_⟩
  have hxK : x ∈ K := hcomp.isClosed.frontier_subset hxFr
  by_cases hxInQ : ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ r k
  · obtain ⟨m, hm⟩ := hFillQ hBoxSpec.2 x hxInQ
    refine ⟨⟨m.val, by omega⟩, ?_⟩
    simpa [uComb, Function.comp_apply, Fin.cast, combineDirections_apply_box] using hm
  · obtain ⟨j, _, _, hDist⟩ := hCaps x hxK hxInQ
    have hDistEff : ‖x - c j‖ < radEff j :=
      lt_trans hDist (hδCap j (Finset.mem_univ j))
    by_cases hjFirst : j = iPair
    · subst hjFirst
      have hDistFirst : ‖x - c j‖ < radFirst := by simpa [radEff] using hDistEff
      refine ⟨⟨88 + 0, by omega⟩, ?_⟩
      have hCombEq : (uComb ∘ Fin.cast (by decide : 91 = 88 + 3)) ⟨88 + 0, by omega⟩ =
          dShared := by
        simpa [uComb, uCap, Function.comp_apply, Fin.cast] using
          combineDirections_apply_cap uBox uCap (0 : Fin 3)
      rw [hCombEq]
      exact hBallFirst hDistFirst
    · by_cases hjSecond : j = jPair
      · subst hjSecond
        have hDistSecond : ‖x - c j‖ < radSecond := by
          simpa [radEff, hjFirst] using hDistEff
        refine ⟨⟨88 + 0, by omega⟩, ?_⟩
        have hCombEq : (uComb ∘ Fin.cast (by decide : 91 = 88 + 3)) ⟨88 + 0, by omega⟩ =
            dShared := by
          simpa [uComb, uCap, Function.comp_apply, Fin.cast] using
            combineDirections_apply_cap uBox uCap (0 : Fin 3)
        rw [hCombEq]
        exact hBallSecond hDistSecond
      · have hDistIn : ‖x - c j‖ < radIn j := by
          simpa [radEff, hjFirst, hjSecond] using hDistEff
        obtain ⟨sRest, hgsEq⟩ := hgRest j hjFirst hjSecond
        fin_cases sRest
        · refine ⟨⟨88 + 1, by omega⟩, ?_⟩
          have hCombEq : (uComb ∘ Fin.cast (by decide : 91 = 88 + 3)) ⟨88 + 1, by omega⟩ =
              o - c j := by
            have hApp := combineDirections_apply_cap uBox uCap (1 : Fin 3)
            have hgsZero : g 0 = j := hgsEq
            simpa [uComb, uCap, hgsZero, Function.comp_apply, Fin.cast] using hApp
          rw [hCombEq]
          exact hRadInBall j hDistIn
        · refine ⟨⟨88 + 2, by omega⟩, ?_⟩
          have hCombEq : (uComb ∘ Fin.cast (by decide : 91 = 88 + 3)) ⟨88 + 2, by omega⟩ =
              o - c j := by
            have hApp := combineDirections_apply_cap uBox uCap (2 : Fin 3)
            have hgsOne : g 1 = j := hgsEq
            simpa [uComb, uCap, hgsOne, Function.comp_apply, Fin.cast] using hApp
          rw [hCombEq]
          exact hRadInBall j hDistIn

/-- Covering corollary of `illuminatedBy_ninety_one_of_shared_tip`. -/
theorem coveredBySmallerHomothets_ninety_one_of_shared_tip {K : Set (Fin 4 → ℝ)}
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
    {iPair jPair : Fin 4} (hnePair : iPair ≠ jPair)
    (hPolarLt : ∀ w ∈ DiffPolar K, (∑ k : Fin 4, w k * (c iPair k - c jPair k)) < 1) :
    CoveredBySmallerHomothets K 91 := by
  obtain ⟨u, hu⟩ := illuminatedBy_ninety_one_of_shared_tip
    hcomp hconv hint hcube ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone hnePair hPolarLt
  exact coveredBySmallerHomothets_of_illuminatedBy (by decide) hcomp hconv hint hu

/-- Nominal (`δ = 0`) illuminating direction associated to the `m`-th quarter-grid box
(`m : Fin 88`) and unit-chord basepoints `a : Fin 4 → (Fin 4 → ℝ)`. -/
noncomputable def nominalQuarterBoxDir (a : Fin 4 → (Fin 4 → ℝ)) (m : Fin 88) : Fin 4 → ℝ :=
  fun j =>
    (∑ k : Fin 4, ((symmetricQuarterBox m).width k : ℝ) *
      (a k j + (1 / 2 : ℝ) * stdBasis k j)) -
    ((symmetricQuarterBox m).center j : ℝ)

/-- Exact affine-linear perturbation formula for `chordBoxDir` along a uniform 4-axis retreat
`r = fun _ => 1 - δ` whenever `‖δ • (o - nominalQuarterBoxDir a m)‖ < ‖nominalQuarterBoxDir a m‖`. -/
private theorem chordBoxDir_fourAxis_perturbation (o : Fin 4 → ℝ)
    (a : Fin 4 → (Fin 4 → ℝ)) (m : Fin 88) {δ : ℝ}
    (hSmall : ‖δ • (o - nominalQuarterBoxDir a m)‖ < ‖nominalQuarterBoxDir a m‖) :
    let r := retreatBounds Finset.univ δ
    chordBoxDir o a
      (fun k => ((symmetricQuarterBox m k).1 : ℝ) * r k)
      (fun k => ((symmetricQuarterBox m k).2 : ℝ) * r k) =
      nominalQuarterBoxDir a m + δ • (o - nominalQuarterBoxDir a m) := by
  intro r
  have hrEq : ∀ k : Fin 4, r k = 1 - δ := fun k => by simp [r, retreatBounds]
  have hSideOne : (∑ k : Fin 4, ((symmetricQuarterBox m).width k : ℝ)) = 1 := by
    have hQ := symmetricQuarterBox_sideSum m
    dsimp [QBox.sideSum] at hQ
    exact_mod_cast hQ
  let lo : Fin 4 → ℝ := fun k => ((symmetricQuarterBox m k).1 : ℝ) * r k
  let hi : Fin 4 → ℝ := fun k => ((symmetricQuarterBox m k).2 : ℝ) * r k
  let w : Fin 4 → ℝ := fun k => hi k - lo k
  let η : ℝ := 1 - ∑ k : Fin 4, w k
  let pIn : Fin 4 → ℝ := fun j =>
    η * o j + ∑ k : Fin 4, w k * (a k j + (1 / 2 : ℝ) * stdBasis k j)
  let pBox : Fin 4 → ℝ := fun j => (lo j + hi j) / 2
  have hDiffEq : pIn - pBox =
      nominalQuarterBoxDir a m + δ • (o - nominalQuarterBoxDir a m) := by
    have hwEq : ∀ k : Fin 4, w k = (1 - δ) * ((symmetricQuarterBox m).width k : ℝ) := by
      intro k
      dsimp [w, hi, lo, QBox.width]
      rw [hrEq k]
      push_cast
      ring
    have hηEq : η = δ := by
      dsimp [η]
      simp_rw [hwEq, ← Finset.mul_sum, hSideOne]
      ring
    ext j
    have hpBoxEq : pBox j = (1 - δ) * ((symmetricQuarterBox m).center j : ℝ) := by
      dsimp [pBox, lo, hi, QBox.center]
      rw [hrEq j]
      push_cast
      ring
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    dsimp [pIn, nominalQuarterBoxDir]
    rw [hηEq, hpBoxEq]
    simp_rw [hwEq]
    simp only [Fin.sum_univ_four]
    ring
  have hNotZero : pIn - pBox ≠ 0 := by
    intro hZero
    rw [hDiffEq] at hZero
    have hNeg : δ • (o - nominalQuarterBoxDir a m) = -nominalQuarterBoxDir a m := by
      ext k
      have hk := congrFun hZero k
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hk ⊢
      linarith
    rw [hNeg, norm_neg] at hSmall
    exact lt_irrefl _ hSmall
  change (if pIn - pBox = 0 then stdBasis 0 else pIn - pBox) = _
  split_ifs with hZ
  · exact (hNotZero hZ).elim
  · exact hDiffEq

/-- **Case-2 Free-Tip Illumination Theorem (`88 + 3 = 91` via Nominal Quarter-Box Illumination)**:
Suppose `K ⊆ [0, 1]^4` has four exceptional upper facets with unique contacts
`c : Fin 4 → (Fin 4 → ℝ)` and conical constants `ε : Fin 4 → ℝ`, and suppose at least one contact
`c iFree` is illuminated at `δ = 0` by one of the `88` nominal quarter-box directions
`nominalQuarterBoxDir a mFree`. Then `K` is illuminated by `91` nonzero directions. -/
theorem illuminatedBy_ninety_one_of_free_tip {K : Set (Fin 4 → ℝ)}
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
    {iFree : Fin 4} {mFree : Fin 88}
    (hFreeIllum : Illuminates K (nominalQuarterBoxDir a mFree) (c iFree)) :
    ∃ u : Fin 91 → (Fin 4 → ℝ), IlluminatedBy K u := by
  obtain ⟨o, ho⟩ := hint
  let dFree : Fin 4 → ℝ := nominalQuarterBoxDir a mFree
  have hdFreeNe : dFree ≠ 0 := by
    intro hZero
    obtain ⟨t, _, hMemInt⟩ := hFreeIllum
    have hcInt : c iFree ∈ interior K := by
      change c iFree + t • dFree ∈ interior K at hMemInt
      simpa [hZero] using hMemInt
    exact top_contact_not_mem_interior hcube (hcTop iFree) hcInt
  have hdFreeNormPos : 0 < ‖dFree‖ := norm_pos_iff.mpr hdFreeNe
  obtain ⟨radFreePt, radFreeDir, hRadPtPos, hRadDirPos, hFreePert⟩ :=
    exists_perturbed_ball_illuminated hFreeIllum
  have hInward : ∀ j : Fin 4, ∃ rad : ℝ, 0 < rad ∧
      o - c j ≠ 0 ∧ ∀ {x : Fin 4 → ℝ}, ‖x - c j‖ < rad → Illuminates K (o - c j) x := by
    intro j
    have hNotInt := top_contact_not_mem_interior hcube (hcTop j)
    obtain ⟨hne, hIllum⟩ := inward_dir_ne_zero_and_illuminates ho hNotInt
    obtain ⟨rad, hRadPos, hBall⟩ := exists_ball_illuminated_of_illuminates hIllum
    exact ⟨rad, hRadPos, hne, hBall⟩
  choose radIn hRadInPos hRadInNe hRadInBall using hInward
  let radEff : Fin 4 → ℝ := fun j => if j = iFree then radFreePt else radIn j
  have hRadEffPos : ∀ j : Fin 4, 0 < radEff j := by
    intro j
    dsimp [radEff]
    split_ifs
    · exact hRadPtPos
    · exact hRadInPos j
  obtain ⟨δMax, hδMaxPos, hδMaxLtOne, hDecomp⟩ := exists_partial_retreat_decomposition
    hcomp hconv hcube ho ha hLower Finset.univ
    (fun i hiNot => (hiNot (Finset.mem_univ i)).elim)
    (fun j _ => hcMem j) (fun j _ => hcTop j) (fun j _ => hcRel j)
    (fun j _ => hcUniq j) (fun j _ => hεPos j) (fun j _ => hεCone j)
  let δDirLim : ℝ := min ‖dFree‖ radFreeDir / (‖o - dFree‖ + 1)
  have hDenPos : 0 < ‖o - dFree‖ + 1 := by positivity
  have hδDirLimPos : 0 < δDirLim := div_pos (lt_min hdFreeNormPos hRadDirPos) hDenPos
  obtain ⟨δ, hδPos, hδLtLim, hδCap⟩ :=
    exists_delta_below_cap_radii Finset.univ (lt_min hδMaxPos hδDirLimPos)
      (fun j _ => hεPos j) (fun j _ => hRadEffPos j)
  have hδLtMax : δ < δMax := lt_of_lt_of_le hδLtLim (min_le_left _ _)
  have hδLtDir : δ < δDirLim := lt_of_lt_of_le hδLtLim (min_le_right _ _)
  have hDriftBound : ‖δ • (o - dFree)‖ < min ‖dFree‖ radFreeDir := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδPos]
    have hMul : δ * (‖o - dFree‖ + 1) < min ‖dFree‖ radFreeDir :=
      (lt_div_iff₀ hDenPos).mp hδLtDir
    nlinarith [norm_nonneg (o - dFree)]
  obtain ⟨_, hFillQ, hCaps⟩ := hDecomp hδPos hδLtMax
  obtain ⟨g, _, hgRest⟩ := exists_three_cover_of_erase iFree
  let r := retreatBounds Finset.univ δ
  let uBox : Fin 88 → (Fin 4 → ℝ) := fun m =>
    chordBoxDir o a
      (fun k => ((symmetricQuarterBox m k).1 : ℝ) * r k)
      (fun k => ((symmetricQuarterBox m k).2 : ℝ) * r k)
  let uCap : Fin 3 → (Fin 4 → ℝ) := fun s => o - c (g s)
  have hBoxSpec := symmetricQuarterBox_fourAxis_illuminates_twoSkeleton hconv ho ha hδPos
    (lt_trans hδLtMax hδMaxLtOne)
  have huCapNe : ∀ s : Fin 3, uCap s ≠ 0 := fun s => hRadInNe (g s)
  let uComb : Fin (88 + 3) → (Fin 4 → ℝ) := combineDirections uBox uCap
  refine ⟨uComb ∘ Fin.cast (by decide : 91 = 88 + 3),
    fun idx => combineDirections_ne_zero hBoxSpec.1 huCapNe _, fun x hxFr => ?_⟩
  have hxK : x ∈ K := hcomp.isClosed.frontier_subset hxFr
  by_cases hxInQ : ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ r k
  · obtain ⟨m, hm⟩ := hFillQ hBoxSpec.2 x hxInQ
    refine ⟨⟨m.val, by omega⟩, ?_⟩
    simpa [uComb, Function.comp_apply, Fin.cast, combineDirections_apply_box] using hm
  · obtain ⟨j, _, _, hDist⟩ := hCaps x hxK hxInQ
    have hDistEff : ‖x - c j‖ < radEff j :=
      lt_trans hDist (hδCap j (Finset.mem_univ j))
    by_cases hjFree : j = iFree
    · subst hjFree
      have hDistFree : ‖x - c j‖ < radFreePt := by simpa [radEff] using hDistEff
      refine ⟨⟨mFree.val, by omega⟩, ?_⟩
      have hCombEq : (uComb ∘ Fin.cast (by decide : 91 = 88 + 3)) ⟨mFree.val, by omega⟩ =
          uBox mFree := by
        simpa [uComb, Function.comp_apply, Fin.cast] using
          combineDirections_apply_box uBox uCap mFree
      rw [hCombEq]
      have huBoxEq : uBox mFree = dFree + δ • (o - dFree) :=
        chordBoxDir_fourAxis_perturbation o a mFree
          (lt_of_lt_of_le hDriftBound (min_le_left _ _))
      have hDirClose : ‖uBox mFree - dFree‖ < radFreeDir := by
        rw [huBoxEq, add_sub_cancel_left]
        exact lt_of_lt_of_le hDriftBound (min_le_right _ _)
      exact hFreePert hDistFree hDirClose
    · have hDistIn : ‖x - c j‖ < radIn j := by simpa [radEff, hjFree] using hDistEff
      obtain ⟨s, hgsEq⟩ := hgRest j hjFree
      refine ⟨⟨88 + s.val, by omega⟩, ?_⟩
      have hCombEq : (uComb ∘ Fin.cast (by decide : 91 = 88 + 3)) ⟨88 + s.val, by omega⟩ =
          o - c j := by
        have hApp := combineDirections_apply_cap uBox uCap s
        simpa [uComb, uCap, hgsEq, Function.comp_apply, Fin.cast] using hApp
      rw [hCombEq]
      exact hRadInBall j hDistIn

/-- Covering corollary of `illuminatedBy_ninety_one_of_free_tip`. -/
theorem coveredBySmallerHomothets_ninety_one_of_free_tip {K : Set (Fin 4 → ℝ)}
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
    {iFree : Fin 4} {mFree : Fin 88}
    (hFreeIllum : Illuminates K (nominalQuarterBoxDir a mFree) (c iFree)) :
    CoveredBySmallerHomothets K 91 := by
  obtain ⟨u, hu⟩ := illuminatedBy_ninety_one_of_free_tip
    hcomp hconv hint hcube ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone hFreeIllum
  exact coveredBySmallerHomothets_of_illuminatedBy (by decide) hcomp hconv hint hu

/-- **Complete Master Reduction Theorem for `H_4 ≤ 91`**:
For every compact convex body `KInit ⊆ ℝ^4` with nonempty interior, EITHER `KInit` is covered by
`91` smaller positive homothets (`CoveredBySmallerHomothets KInit 91`), OR there exists an
invertible affine image `K = T '' KInit ⊆ [0, 1]^4` in an extreme maximum-determinant width frame
(`∀ w : Fin 4 → DiffPolar K, |det w| ≤ 1`) with four unit chords `[a_k, a_k + e_k] ⊆ K` and four
unique relative-interior conical upper contacts `c_0, c_1, c_2, c_3 ∈ K` satisfying **Subcase-2b
Free-Tip Evasion**:
1. For all six pairs `i ≠ j`, `∃ w ∈ DiffPolar K, ∑ k, w k * (c i k - c j k) = 1` (and
   `1 ≤ ∑ k, |c i k - c j k|`), AND
2. For all `i : Fin 4` and all `m : Fin 88`, `¬ Illuminates K (nominalQuarterBoxDir a m) (c i)`. -/
theorem coveredBySmallerHomothets_ninety_one_master_reduction {KInit : Set (Fin 4 → ℝ)}
    (hcompInit : IsCompact KInit) (hconvInit : Convex ℝ KInit)
    (hintInit : (interior KInit).Nonempty) :
    CoveredBySmallerHomothets KInit 91 ∨
      ∃ (T : (Fin 4 → ℝ) ≃ᵃ[ℝ] (Fin 4 → ℝ)),
        let K := T '' KInit
        IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
        (∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1) ∧
        (∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1) ∧
        (∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0) ∧
        ∃ (a c : Fin 4 → (Fin 4 → ℝ)) (ε : Fin 4 → ℝ),
          (∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K) ∧
          (∀ j : Fin 4, c j ∈ K ∧ c j j = 1 ∧
            (∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1) ∧
            (∀ y ∈ K, y j = 1 → y = c j) ∧
            0 < ε j ∧ (∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)) ∧
          (∀ i j : Fin 4, i ≠ j →
            (∃ w ∈ DiffPolar K, (∑ k : Fin 4, w k * (c i k - c j k)) = 1) ∧
            1 ≤ ∑ k : Fin 4, |c i k - c j k|) ∧
          (∀ (i : Fin 4) (m : Fin 88),
            ¬ Illuminates K (nominalQuarterBoxDir a m) (c i)) := by
  classical
  obtain ⟨T, hcomp, hconv, hint, hcube, ⟨a, ha⟩, hMaxDet, hLower⟩ :=
    exists_normalized_maxDet_body hcompInit hconvInit hintInit
  let K := T '' KInit
  have liftIllum : (∃ u : Fin 91 → (Fin 4 → ℝ), IlluminatedBy K u) →
      CoveredBySmallerHomothets KInit 91 := by
    rintro ⟨u, hu⟩
    exact coveredBySmallerHomothets_of_illuminatedBy (by decide) hcompInit hconvInit hintInit
      (illuminatedBy_of_affineEquiv T hu)
  by_cases hCaseOne : ∃ jKeep : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) jKeep 1
  · obtain ⟨jKeep, hjKeep⟩ := hCaseOne
    exact Or.inl (liftIllum (illuminatedBy_ninety_one_of_le_three_exceptional
      hcomp hconv hint hcube ha hLower hjKeep))
  · push Not at hCaseOne
    obtain ⟨E, c, ε, hMemE, hcMem, hcTop, hcRel, hcUniq, hεPos, hεCone⟩ :=
      extract_exceptional_upper_contacts K
    have hAllE : ∀ j : Fin 4, j ∈ E := fun j => (hMemE j).mpr (hCaseOne j)
    by_cases hSharedPair : ∃ iPair : Fin 4, ∃ jPair : Fin 4, iPair ≠ jPair ∧
        ∀ w ∈ DiffPolar K, (∑ k : Fin 4, w k * (c iPair k - c jPair k)) < 1
    · obtain ⟨iPair, jPair, hnePair, hPolarLt⟩ := hSharedPair
      exact Or.inl (liftIllum (illuminatedBy_ninety_one_of_shared_tip
        hcomp hconv hint hcube ha hLower
        (fun j => hcMem j (hAllE j)) (fun j => hcTop j (hAllE j))
        (fun j => hcRel j (hAllE j)) (fun j => hcUniq j (hAllE j))
        (fun j => hεPos j (hAllE j)) (fun j => hεCone j (hAllE j))
        hnePair hPolarLt))
    · by_cases hFreeTip : ∃ iFree : Fin 4, ∃ mFree : Fin 88,
          Illuminates K (nominalQuarterBoxDir a mFree) (c iFree)
      · obtain ⟨iFree, mFree, hFreeIllum⟩ := hFreeTip
        exact Or.inl (liftIllum (illuminatedBy_ninety_one_of_free_tip
          hcomp hconv hint hcube ha hLower
          (fun j => hcMem j (hAllE j)) (fun j => hcTop j (hAllE j))
          (fun j => hcRel j (hAllE j)) (fun j => hcUniq j (hAllE j))
          (fun j => hεPos j (hAllE j)) (fun j => hεCone j (hAllE j))
          hFreeIllum))
      · push Not at hSharedPair hFreeTip
        refine Or.inr ⟨T, hcomp, hconv, hint, hcube, hMaxDet, hLower, a, c, ε, ha,
          fun j => ⟨hcMem j (hAllE j), hcTop j (hAllE j), hcRel j (hAllE j),
            hcUniq j (hAllE j), hεPos j (hAllE j), hεCone j (hAllE j)⟩,
          fun i j hij => ?_, hFreeTip⟩
        obtain ⟨w, hwPolar, hwGeOne⟩ := hSharedPair i j hij
        have hwLeOne : (∑ k : Fin 4, w k * (c i k - c j k)) ≤ 1 :=
          (abs_le.mp (hwPolar (c i) (hcMem i (hAllE i)) (c j) (hcMem j (hAllE j)))).2
        have hwEqOne : (∑ k : Fin 4, w k * (c i k - c j k)) = 1 :=
          le_antisymm hwLeOne hwGeOne
        have hManhattanGeOne : 1 ≤ ∑ k : Fin 4, |c i k - c j k| := by
          by_contra hlt
          have hNotShared : ¬ ∃ d : Fin 4 → ℝ, d ≠ 0 ∧
              Illuminates K d (c i) ∧ Illuminates K d (c j) := by
            rw [shared_tip_direction_iff_polar_lt_one hcomp hconv hint
              (hcMem i (hAllE i)) (hcMem j (hAllE j))]
            intro hAllLt
            linarith [hAllLt w hwPolar]
          exact hNotShared (shared_tip_direction_of_manhattan_lt_one hcomp hconv hint ha
            (hcMem i (hAllE i)) (hcMem j (hAllE j)) (not_le.mp hlt))
        exact ⟨⟨w, hwPolar, hwEqOne⟩, hManhattanGeOne⟩

end TruthMines.HadwigerCoveringFourDim
