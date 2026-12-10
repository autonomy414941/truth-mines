import TruthMines.UnitEquilateralTriangleDensity.Defs
import Mathlib.Analysis.Real.Sqrt

/-!
# Horizontal-Strip Avoidance Theorem (`h = √3 / 2`)

Proves the vertical-gap polynomial identity `4 (α² + α β + β²) = 3` for the sorted vertical
coordinates of any planar unit equilateral triangle and deduces that the periodic union of
half-open horizontal strips `⋃ k : ℤ, ℝ × [2 k h, (2 k + 1) h)` of width `h = √3 / 2`
(Erdős–Graham–Montgomery–Rothschild–Spencer–Straus, 1973) avoids all unit equilateral triangles.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

/-- Altitude `h = √3 / 2` of a unit equilateral triangle. -/
noncomputable def stripWidth : ℝ := Real.sqrt 3 / 2

/-- Periodic family of half-open horizontal strips of height `√3 / 2` and period `√3`. -/
def horizontalStrips : Set Plane :=
  {p : Plane | ∃ k : ℤ,
    (2 * (k : ℝ)) * stripWidth ≤ p 1 ∧ p 1 < (2 * (k : ℝ) + 1) * stripWidth}

theorem stripWidth_sq : stripWidth ^ 2 = 3 / 4 := by
  unfold stripWidth
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem stripWidth_pos : 0 < stripWidth := by
  unfold stripWidth
  positivity

private lemma dist_sq_plane_coords (p q : Plane) :
    dist p q ^ 2 = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  have h0 : dist (p 0) (q 0) ^ 2 = (q 0 - p 0) ^ 2 := by rw [Real.dist_eq, sq_abs]; ring
  have h1 : dist (p 1) (q 1) ^ 2 = (q 1 - p 1) ^ 2 := by rw [Real.dist_eq, sq_abs]; ring
  linarith

private lemma dist_eq_one_coord_sq {p q : Plane} (h : dist p q = 1) :
    (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 = 1 := by
  have hsq : dist p q ^ 2 = 1 := by rw [h]; norm_num
  linarith [dist_sq_plane_coords p q]

/-- Exact vertical-gap identity for any planar unit equilateral triangle: writing `α = y₁ - x₁`
and `β = z₁ - y₁`, the vertical differences satisfy `4 * (α ^ 2 + α * β + β ^ 2) = 3`. -/
theorem vertical_gap_quadratic_eq_three {x y z : Plane}
    (htri : IsUnitEquilateralTriangle x y z) :
    4 * ((y 1 - x 1) ^ 2 + (y 1 - x 1) * (z 1 - y 1) + (z 1 - y 1) ^ 2) = 3 := by
  have hxy := dist_eq_one_coord_sq htri.1
  have hyz := dist_eq_one_coord_sq htri.2.1
  have hzx := dist_eq_one_coord_sq htri.2.2
  set dx : ℝ := y 0 - x 0
  set dy : ℝ := z 0 - y 0
  set α : ℝ := y 1 - x 1
  set β : ℝ := z 1 - y 1
  have hsum0 : x 0 - z 0 = -(dx + dy) := by simp [dx, dy]
  have hsum1 : x 1 - z 1 = -(α + β) := by simp [α, β]
  rw [hsum0, hsum1] at hzx
  have hcross : 2 * dx * dy = -(1 + 2 * α * β) := by linarith
  have hprod : (2 * dx * dy) ^ 2 = 4 * dx ^ 2 * dy ^ 2 := by ring
  have hdx2 : dx ^ 2 = 1 - α ^ 2 := by linarith
  have hdy2 : dy ^ 2 = 1 - β ^ 2 := by linarith
  nlinarith

private lemma sorted_not_all_in_strips {x y z : Plane}
    (hxy1 : x 1 ≤ y 1) (hyz1 : y 1 ≤ z 1)
    (hx : x ∈ horizontalStrips) (hy : y ∈ horizontalStrips) (hz : z ∈ horizontalStrips) :
    ¬ IsUnitEquilateralTriangle x y z := by
  intro htri
  rcases hx with ⟨kx, hkx_lo, hkx_hi⟩
  rcases hy with ⟨ky, hky_lo, hky_hi⟩
  rcases hz with ⟨kz, hkz_lo, hkz_hi⟩
  have hquad := vertical_gap_quadratic_eq_three htri
  set α : ℝ := y 1 - x 1
  set β : ℝ := z 1 - y 1
  have hα0 : 0 ≤ α := sub_nonneg.mpr hxy1
  have hβ0 : 0 ≤ β := sub_nonneg.mpr hyz1
  have hw_pos : 0 < stripWidth := stripWidth_pos
  have hw_sq : stripWidth ^ 2 = 3 / 4 := stripWidth_sq
  have hα_le : α ≤ stripWidth := by nlinarith
  have hβ_le : β ≤ stripWidth := by nlinarith
  have hsum_ge : stripWidth ≤ α + β := by nlinarith
  have hkx_le_ky : kx ≤ ky := by
    by_contra hlt
    push Not at hlt
    have hk_real : (ky : ℝ) + 1 ≤ (kx : ℝ) := by exact_mod_cast hlt
    nlinarith
  have hky_le_kz : ky ≤ kz := by
    by_contra hlt
    push Not at hlt
    have hk_real : (kz : ℝ) + 1 ≤ (ky : ℝ) := by exact_mod_cast hlt
    nlinarith
  rcases lt_or_eq_of_le hkx_le_ky with hlt_xy | heq_xy
  · have hk_real : (kx : ℝ) + 1 ≤ (ky : ℝ) := by exact_mod_cast hlt_xy
    nlinarith
  · subst heq_xy
    rcases lt_or_eq_of_le hky_le_kz with hlt_yz | heq_yz
    · have hk_real : (kx : ℝ) + 1 ≤ (kz : ℝ) := by exact_mod_cast hlt_yz
      nlinarith
    · subst heq_yz
      nlinarith

/-- The periodic horizontal strips of width `√3 / 2` contain no unit equilateral triangle. -/
theorem avoidsUnitEquilateralTriangle_horizontalStrips :
    AvoidsUnitEquilateralTriangle horizontalStrips := by
  intro x y z hx hy hz htri
  rcases le_total (x 1) (y 1) with hxy | hyx
  · rcases le_total (y 1) (z 1) with hyz | hzy
    · exact sorted_not_all_in_strips hxy hyz hx hy hz htri
    · rcases le_total (x 1) (z 1) with hxz | hzx
      · exact sorted_not_all_in_strips hxz hzy hx hz hy (isUnitEquilateralTriangle_swap_right htri)
      · exact sorted_not_all_in_strips hzx hxy hz hx hy
          (isUnitEquilateralTriangle_swap_left (isUnitEquilateralTriangle_swap_right htri))
  · rcases le_total (x 1) (z 1) with hxz | hzx
    · exact sorted_not_all_in_strips hyx hxz hy hx hz (isUnitEquilateralTriangle_swap_left htri)
    · rcases le_total (y 1) (z 1) with hyz | hzy
      · exact sorted_not_all_in_strips hyz hzx hy hz hx
          (isUnitEquilateralTriangle_swap_right (isUnitEquilateralTriangle_swap_left htri))
      · exact sorted_not_all_in_strips hzy hyx hz hy hx
          (isUnitEquilateralTriangle_swap_left (isUnitEquilateralTriangle_swap_right
            (isUnitEquilateralTriangle_swap_left htri)))


open MeasureTheory

theorem horizontalStrips_eq_iUnion :
    horizontalStrips = ⋃ k : ℤ,
      {p : Plane | p 0 ∈ Set.univ ∧
        p 1 ∈ Set.Ico ((2 * (k : ℝ)) * stripWidth) ((2 * (k : ℝ) + 1) * stripWidth)} := by
  ext p
  simp [horizontalStrips]

theorem measurableSet_horizontalStrips : MeasurableSet horizontalStrips := by
  rw [horizontalStrips_eq_iUnion]
  exact MeasurableSet.iUnion fun _ => measurableSet_planeBox MeasurableSet.univ measurableSet_Ico

private def stripRect (L : ℝ) (k : ℕ) : Set Plane :=
  {p : Plane | p 0 ∈ Set.Icc 0 L ∧
    p 1 ∈ Set.Ico ((2 * (k : ℝ)) * stripWidth) ((2 * (k : ℝ) + 1) * stripWidth)}

private lemma measurableSet_stripRect (L : ℝ) (k : ℕ) : MeasurableSet (stripRect L k) :=
  measurableSet_planeBox measurableSet_Icc measurableSet_Ico

private lemma volume_stripRect {L : ℝ} (hL : 0 ≤ L) (k : ℕ) :
    volume (stripRect L k) = ENNReal.ofReal (L * stripWidth) := by
  unfold stripRect
  rw [volume_planeBox measurableSet_Icc measurableSet_Ico, Real.volume_Icc, Real.volume_Ico,
    sub_zero]
  have hsub : (2 * (k : ℝ) + 1) * stripWidth - 2 * (k : ℝ) * stripWidth = stripWidth := by ring
  rw [hsub, ← ENNReal.ofReal_mul hL]

private lemma horizontalStrips_inter_squareAt_zero (m : ℕ) :
    let L := (2 * (m : ℝ)) * stripWidth
    (⋃ k ∈ Finset.range m, stripRect L k) ⊆ horizontalStrips ∩ squareAt 0 L := by
  intro L p hp
  simp only [Set.mem_iUnion, Finset.mem_range] at hp
  rcases hp with ⟨k, hkm, hp0, hp1⟩
  have hw : 0 < stripWidth := stripWidth_pos
  have hkm_real : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm
  refine ⟨⟨(k : ℤ), ?_⟩, ?_⟩
  · simpa using hp1
  · intro i
    fin_cases i
    · change (0 : ℝ) ≤ p 0 ∧ p 0 ≤ 0 + L
      rw [zero_add]
      exact hp0
    · change (0 : ℝ) ≤ p 1 ∧ p 1 ≤ 0 + L
      rw [zero_add]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      exact ⟨by nlinarith [hp1.1], by nlinarith [hp1.2]⟩

private lemma pairwiseDisjoint_stripRect (L : ℝ) :
    Pairwise (fun i j : ℕ => Disjoint (stripRect L i) (stripRect L j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro p hpi hpj
  have hw : 0 < stripWidth := stripWidth_pos
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
    nlinarith [hpi.2.2, hpj.2.1]
  · exact hij rfl
  · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
    nlinarith [hpj.2.2, hpi.2.1]

theorem half_le_squareDensityAt_period (m : ℕ) (hm : 1 ≤ m) :
    (1 / 2 : ℝ) ≤ squareDensityAt horizontalStrips 0 ((2 * (m : ℝ)) * stripWidth) := by
  set L : ℝ := (2 * (m : ℝ)) * stripWidth
  have hw : 0 < stripWidth := stripWidth_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hL_pos : 0 < L := by positivity
  have hsub := horizontalStrips_inter_squareAt_zero m
  have hvol_union : volume (⋃ k ∈ Finset.range m, stripRect L k) =
      ENNReal.ofReal (L ^ 2 / 2) := by
    rw [measure_biUnion_finset
      (fun i _ j _ hij => pairwiseDisjoint_stripRect L hij)
      (fun k _ => measurableSet_stripRect L k)]
    simp_rw [volume_stripRect (le_of_lt hL_pos)]
    rw [Finset.sum_const, Finset.card_range,
      ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    congr 1
    dsimp [L]
    ring
  have hle : ENNReal.ofReal (L ^ 2 / 2) ≤ volume (horizontalStrips ∩ squareAt 0 L) := by
    rw [← hvol_union]
    exact measure_mono hsub
  have hfin : volume (horizontalStrips ∩ squareAt 0 L) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := L ^ 2)) ?_
    rw [← volume_squareAt 0 (le_of_lt hL_pos)]
    exact measure_mono Set.inter_subset_right
  have hto : L ^ 2 / 2 ≤ (volume (horizontalStrips ∩ squareAt 0 L)).toReal := by
    have h1 := ENNReal.toReal_mono hfin hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  unfold squareDensityAt
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL_pos
  rw [le_div_iff₀ hL2]
  linarith

/-- The periodic horizontal strips of width `√3 / 2` have upper Banach density at least `1 / 2`. -/
theorem half_le_upperBanachDensity_horizontalStrips :
    (1 / 2 : ℝ) ≤ upperBanachDensity horizontalStrips := by
  unfold upperBanachDensity
  refine Filter.le_limsup_of_frequently_le ?_
    ⟨1, Filter.eventually_map.mpr
      (Filter.Eventually.of_forall (iSup_squareDensityAt_le_one horizontalStrips))⟩
  rw [Filter.frequently_atTop]
  intro R
  have hw : 0 < stripWidth := stripWidth_pos
  obtain ⟨m, hmR⟩ := exists_nat_gt (max 1 (R / (2 * stripWidth)))
  have hm1 : 1 ≤ m := by
    have h1 : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hmR
    exact_mod_cast le_of_lt h1
  refine ⟨(2 * (m : ℝ)) * stripWidth, ?_, ?_⟩
  · have h2 : R / (2 * stripWidth) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hmR
    have h3 : R < (m : ℝ) * (2 * stripWidth) := (div_lt_iff₀ (by positivity)).mp h2
    linarith
  · refine le_trans (half_le_squareDensityAt_period m hm1) ?_
    exact le_ciSup ⟨1, Set.forall_mem_range.mpr (squareDensityAt_le_one horizontalStrips · _)⟩ 0

/-- **Erdős–Graham–Montgomery–Rothschild–Spencer–Straus (1973) Lower Bound:**
`1 / 2 ≤ unitEquilateralSupremeDensity` (`1 / 2 ≤ C₁₀₀`). -/
theorem half_le_unitEquilateralSupremeDensity :
    (1 / 2 : ℝ) ≤ unitEquilateralSupremeDensity := by
  unfold unitEquilateralSupremeDensity
  refine le_trans half_le_upperBanachDensity_horizontalStrips ?_
  refine le_csSup ?_ ⟨horizontalStrips, measurableSet_horizontalStrips,
    avoidsUnitEquilateralTriangle_horizontalStrips, rfl⟩
  refine ⟨1, ?_⟩
  rintro d ⟨E, _, _, rfl⟩
  exact upperBanachDensity_le_one E

end TruthMines.UnitEquilateralTriangleDensity
