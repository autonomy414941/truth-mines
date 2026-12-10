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
      · exact sorted_not_all_in_strips hxz hzy hx hz hy (isUnitEquilateralTriangle_perm₂₃ htri)
      · exact sorted_not_all_in_strips hzx hxy hz hx hy
          (isUnitEquilateralTriangle_perm₁₂ (isUnitEquilateralTriangle_perm₂₃ htri))
  · rcases le_total (x 1) (z 1) with hxz | hzx
    · exact sorted_not_all_in_strips hyx hxz hy hx hz (isUnitEquilateralTriangle_perm₁₂ htri)
    · rcases le_total (y 1) (z 1) with hyz | hzy
      · exact sorted_not_all_in_strips hyz hzx hy hz hx
          (isUnitEquilateralTriangle_perm₂₃ (isUnitEquilateralTriangle_perm₁₂ htri))
      · exact sorted_not_all_in_strips hzy hyx hz hy hx
          (isUnitEquilateralTriangle_perm₁₂ (isUnitEquilateralTriangle_perm₂₃
            (isUnitEquilateralTriangle_perm₁₂ htri)))

end TruthMines.UnitEquilateralTriangleDensity
