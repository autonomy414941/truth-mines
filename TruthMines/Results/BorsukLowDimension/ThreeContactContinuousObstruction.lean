module

public import TruthMines.Results.BorsukLowDimension.ThreeContactAngularSpan
public import TruthMines.Results.BorsukLowDimension.ThreeContactConnectedArc
public import TruthMines.Results.BorsukLowDimension.ThreeContactSimultaneousExclusion
public import TruthMines.Results.BorsukLowDimension.EquilateralCylinderFiveCover
public import TruthMines.Results.BorsukLowDimension.ShiftedJungDiskFiveCover
public import TruthMines.Results.BorsukLowDimension.ChebyshevJungStaircase
public import TruthMines.Results.BorsukLowDimension.PlaneTwoRotationallyInvariantSplit
public import TruthMines.Results.BorsukLowDimension.PolarCapAdaptiveSplit

/-!
# Unified Continuous Obstructions and Five-Part Cover Regimes on `H₃(1/3)`

This module integrates the continuous angular-span theorems (`ThreeContactAngularSpan`),
the connected-arc and three-chord circle minimality suite (`ThreeContactConnectedArc`),
the `125`-triple simultaneous three-contact classification (`ThreeContactSimultaneousExclusion`),
and the cylindrical, shifted-Jung, Chebyshev–Jung staircase, polar acute cap, and Plane-2
`SO(2)`-invariant five-part covers directly at the level of `Admissible K` and `FrameSplits K k θ`:

1. `equilateralContact_eq_contact`: exact identification of `equilateralContact i` with
   `DoubleTriangleSectors.contact false i`.
2. `antipodal_same_cell_chords_ne`: for any `Admissible K`, no unordered unit chord `{p, q}`
   in `K` can witness failure of `FrameSplits` in the same cell `j` at `(k, θ)` and `(k, θ + π)`.
3. `admissible_connected_cell_arc_lt_8_arctan_inv_3` and
   `not_admissible_two_chords_cover_circle_by_connected_arcs`: every connected single-cell
   blocked interval on `Admissible K` has length `< 8 arctan(1/3) < 5π/6`, so no two unit
   chords in `K` can block all angles of `[θ₀, θ₀ + 2π]` via connected single-cell arcs.
4. `unsplit_angle_multi_chord_or_diagonal_pinhole`: at any angle `θ` where all three contacts
   fail to split an admissible body `K`, either two distinct unordered unit chords `{p₁, q₁} ≠
   {p₂, q₂}` witness failure across the three contacts, or a single unit chord occupies the
   second-plane diagonal pinhole `(2, 2, 2)` or `(3, 3, 3)` at `θ` and cannot persist in that
   diagonal cell at any `θ'` with `Real.cos (θ' - θ) ≤ 7 / 8`.
5. `admissible_five_part_cover_of_regime` and
   `admissible_five_part_cover_of_chebyshev_or_rotInvariant`: unified strict-sub-unit five-part
   Borsuk cover theorems on `Admissible K` combining the Plane-2 Chebyshev–Jung staircase
   (`r₀ = 89/200`, `‖c_V‖ ≥ 3/50` for `ρ ≤ 47/100`, `‖c_V‖ ≥ 11/100` for `ρ ≤ 1/2`,
   unconditional `‖c_V‖ ≥ 7/50`), the polar acute cap adaptive-frame split (`ρ ≥ 23/40`), and
   Plane-2 `SO(2)`-invariant admissible bodies up to the sharp antipodal/diametral radius ceiling
   `ρ = 1/2` (`PlaneTwoRotInvariant K`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.ThreeContactContinuousObstruction

open Set
open DoubleTriangleSectors (contact)
open PlaneTwoRotationallyInvariantSplit (PlaneTwoRotInvariant
  five_part_cover_of_planeTwoRotInvariant)
open PolarCapAdaptiveSplit (unconditional_chebyshev_7_50_five_cover
  polar_cap_chebyshev_23_40_five_cover)
open ThreeContactAdaptiveFrames (cell Admissible FrameSplits not_frameSplits_iff_exists_unit_chord)
open ThreeContactCellBounds (admissible_subset_inEquilateralHull)
open ThreeContactAngularSpan (no_unit_chord_blocks_antipodal_cell second_plane_cell_cos_sub_gt)
open ThreeContactConnectedArc (connected_cell_arc_lt_8_arctan_inv_3
  not_two_chords_cover_circle_by_connected_arcs)
open ThreeContactSimultaneousExclusion (three_contact_chord_eq_second_plane_diagonal)

local notation "E" => EuclideanSpace ℝ (Fin 4)

noncomputable section

private lemma root_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- `equilateralContact i` coincides with `DoubleTriangleSectors.contact false i` for every
`i : Fin 3`. -/
theorem equilateralContact_eq_contact (i : Fin 3) :
    equilateralContact i = contact false i := by
  have hs3 : (Real.sqrt 3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  fin_cases i <;> ext m <;> fin_cases m <;>
    simp [equilateralContact, contact]
  · field_simp [hs3]; exact root_sq.symm
  · field_simp [hs3]; linarith [root_sq]
  · field_simp [hs3]; linarith [root_sq]

/-- No unordered unit chord `{p, q}` of an admissible body `K` can block the same closed cell `j`
at antipodal second-plane angles `θ` and `θ + π`. -/
theorem antipodal_same_cell_chords_ne {K : Set E} (hK : Admissible K)
    (k : Fin 3) (θ : ℝ) (j : Fin 5)
    {p₁ q₁ p₂ q₂ : E}
    (hp₁ : p₁ ∈ K) (hq₁ : q₁ ∈ K) (hc₁p : p₁ ∈ cell k θ j) (hc₁q : q₁ ∈ cell k θ j)
    (hd₁ : dist p₁ q₁ = 1)
    (hc₂p : p₂ ∈ cell k (θ + Real.pi) j) (hc₂q : q₂ ∈ cell k (θ + Real.pi) j) :
    ({p₁, q₁} : Set E) ≠ {p₂, q₂} := by
  intro heq
  have hp₁_in : p₁ ∈ ({p₂, q₂} : Set E) := by rw [← heq]; simp
  have hq₁_in : q₁ ∈ ({p₂, q₂} : Set E) := by rw [← heq]; simp
  have hp₁c₂ : p₁ ∈ cell k (θ + Real.pi) j := by
    rcases mem_insert_iff.mp hp₁_in with rfl | hmem
    · exact hc₂p
    · rw [mem_singleton_iff.mp hmem]; exact hc₂q
  have hq₁c₂ : q₁ ∈ cell k (θ + Real.pi) j := by
    rcases mem_insert_iff.mp hq₁_in with rfl | hmem
    · exact hc₂p
    · rw [mem_singleton_iff.mp hmem]; exact hc₂q
  have hhull := admissible_subset_inEquilateralHull hK
  exact no_unit_chord_blocks_antipodal_cell k θ j (hhull p₁ hp₁) (hhull q₁ hq₁)
    hc₁p hc₁q hp₁c₂ hq₁c₂ hd₁

/-- Every connected single-cell interval `Set.Icc θ₁ θ₂` blocked by a unit chord `(p, q)` of an
admissible body `K` (`Admissible K`) has length strictly less than `8 * Real.arctan (1 / 3)`
(`≈ 147.48° < 5π/6`). -/
theorem admissible_connected_cell_arc_lt_8_arctan_inv_3 {K : Set E} (hK : Admissible K)
    (k : Fin 3) (j : Fin 5) {θ₁ θ₂ : ℝ} {p q : E}
    (hp : p ∈ K) (hq : q ∈ K)
    (harc : ∀ θ ∈ Icc θ₁ θ₂, p ∈ cell k θ j ∧ q ∈ cell k θ j)
    (hd : dist p q = 1) :
    θ₂ - θ₁ < 8 * Real.arctan (1 / 3) := by
  have hhull := admissible_subset_inEquilateralHull hK
  exact connected_cell_arc_lt_8_arctan_inv_3 k j (hhull p hp) (hhull q hq) harc hd

/-- No two unit chords `(p₁, q₁), (p₂, q₂)` of an admissible body `K` (`Admissible K`) can cover
`Set.Icc θ₀ (θ₀ + 2π)` via two connected single-cell arcs `Set.Icc a₁ a₂` and `Set.Icc b₁ b₂`. -/
theorem not_admissible_two_chords_cover_circle_by_connected_arcs {K : Set E} (hK : Admissible K)
    (k₁ k₂ : Fin 3) (j₁ j₂ : Fin 5) (θ₀ a₁ a₂ b₁ b₂ : ℝ)
    {p₁ q₁ p₂ q₂ : E}
    (hp₁ : p₁ ∈ K) (hq₁ : q₁ ∈ K) (hd₁ : dist p₁ q₁ = 1)
    (harc₁ : ∀ θ ∈ Icc a₁ a₂, p₁ ∈ cell k₁ θ j₁ ∧ q₁ ∈ cell k₁ θ j₁)
    (hp₂ : p₂ ∈ K) (hq₂ : q₂ ∈ K) (hd₂ : dist p₂ q₂ = 1)
    (harc₂ : ∀ θ ∈ Icc b₁ b₂, p₂ ∈ cell k₂ θ j₂ ∧ q₂ ∈ cell k₂ θ j₂) :
    ¬ Icc θ₀ (θ₀ + 2 * Real.pi) ⊆ Icc a₁ a₂ ∪ Icc b₁ b₂ := by
  have hhull := admissible_subset_inEquilateralHull hK
  exact not_two_chords_cover_circle_by_connected_arcs k₁ k₂ j₁ j₂ θ₀ a₁ a₂ b₁ b₂
    (hhull p₁ hp₁) (hhull q₁ hq₁) hd₁ harc₁
    (hhull p₂ hp₂) (hhull q₂ hq₂) hd₂ harc₂

/-- Structural dichotomy at any unsplit second-plane angle `θ`: if `¬ FrameSplits K k θ` for all
`k ∈ {0, 1, 2}`, then either two distinct unordered unit chords of `K` witness failure across the
three contact frames at `θ`, or a single unit chord `(p, q)` of `K` occupies the simultaneous
second-plane diagonal `(2, 2, 2)` or `(3, 3, 3)` at `θ` (and cannot remain in that diagonal cell
at any `θ'` with `Real.cos (θ' - θ) ≤ 7 / 8`). -/
theorem unsplit_angle_multi_chord_or_diagonal_pinhole {K : Set E} (hK : Admissible K)
    {θ : ℝ} (hunsplit : ∀ k : Fin 3, ¬ FrameSplits K k θ) :
    (∃ k₁ k₂ : Fin 3, k₁ ≠ k₂ ∧ ∃ j₁ j₂ : Fin 5, ∃ p₁ ∈ K, ∃ q₁ ∈ K, ∃ p₂ ∈ K, ∃ q₂ ∈ K,
      p₁ ∈ cell k₁ θ j₁ ∧ q₁ ∈ cell k₁ θ j₁ ∧ dist p₁ q₁ = 1 ∧
      p₂ ∈ cell k₂ θ j₂ ∧ q₂ ∈ cell k₂ θ j₂ ∧ dist p₂ q₂ = 1 ∧
      ({p₁, q₁} : Set E) ≠ {p₂, q₂}) ∨
    (∃ p ∈ K, ∃ q ∈ K, dist p q = 1 ∧
      ∃ j : Fin 5, (j = 2 ∨ j = 3) ∧
        (∀ k : Fin 3, p ∈ cell k θ j ∧ q ∈ cell k θ j) ∧
        (∀ θ' : ℝ, Real.cos (θ' - θ) ≤ 7 / 8 →
          ¬ (p ∈ cell 0 θ' j ∧ q ∈ cell 0 θ' j))) := by
  have hex : ∀ k : Fin 3, ∃ j : Fin 5, ∃ p ∈ K, ∃ q ∈ K,
      p ∈ cell k θ j ∧ q ∈ cell k θ j ∧ dist p q = 1 :=
    fun k => (not_frameSplits_iff_exists_unit_chord hK k θ).mp (hunsplit k)
  obtain ⟨j₀, p₀, hp₀, q₀, hq₀, hp₀c, hq₀c, hd₀⟩ := hex 0
  obtain ⟨j₁, p₁, hp₁, q₁, hq₁, hp₁c, hq₁c, hd₁⟩ := hex 1
  obtain ⟨j₂, p₂, hp₂, q₂, hq₂, hp₂c, hq₂c, hd₂⟩ := hex 2
  by_cases h01 : ({p₀, q₀} : Set E) = {p₁, q₁}
  · by_cases h02 : ({p₀, q₀} : Set E) = {p₂, q₂}
    · right
      have hmem1p : p₀ ∈ ({p₁, q₁} : Set E) := by rw [← h01]; simp
      have hmem1q : q₀ ∈ ({p₁, q₁} : Set E) := by rw [← h01]; simp
      have hp₀c1 : p₀ ∈ cell 1 θ j₁ := by
        rcases mem_insert_iff.mp hmem1p with rfl | h
        · exact hp₁c
        · rw [mem_singleton_iff.mp h]; exact hq₁c
      have hq₀c1 : q₀ ∈ cell 1 θ j₁ := by
        rcases mem_insert_iff.mp hmem1q with rfl | h
        · exact hp₁c
        · rw [mem_singleton_iff.mp h]; exact hq₁c
      have hmem2p : p₀ ∈ ({p₂, q₂} : Set E) := by rw [← h02]; simp
      have hmem2q : q₀ ∈ ({p₂, q₂} : Set E) := by rw [← h02]; simp
      have hp₀c2 : p₀ ∈ cell 2 θ j₂ := by
        rcases mem_insert_iff.mp hmem2p with rfl | h
        · exact hp₂c
        · rw [mem_singleton_iff.mp h]; exact hq₂c
      have hq₀c2 : q₀ ∈ cell 2 θ j₂ := by
        rcases mem_insert_iff.mp hmem2q with rfl | h
        · exact hp₂c
        · rw [mem_singleton_iff.mp h]; exact hq₂c
      have hhull := admissible_subset_inEquilateralHull hK
      have hdiag := three_contact_chord_eq_second_plane_diagonal
        (hhull p₀ hp₀) (hhull q₀ hq₀) hp₀c hp₀c1 hp₀c2 hq₀c hq₀c1 hq₀c2 hd₀
      rcases hdiag with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨p₀, hp₀, q₀, hq₀, hd₀, 2, Or.inl rfl, ?_, ?_⟩
        · intro k
          fin_cases k
          · exact ⟨hp₀c, hq₀c⟩
          · exact ⟨hp₀c1, hq₀c1⟩
          · exact ⟨hp₀c2, hq₀c2⟩
        · intro θ' hcos ⟨hp', hq'⟩
          have hgt := second_plane_cell_cos_sub_gt 0 (Or.inl rfl)
            (hhull p₀ hp₀) (hhull q₀ hq₀) hp₀c hq₀c hp' hq' hd₀
          linarith
      · refine ⟨p₀, hp₀, q₀, hq₀, hd₀, 3, Or.inr rfl, ?_, ?_⟩
        · intro k
          fin_cases k
          · exact ⟨hp₀c, hq₀c⟩
          · exact ⟨hp₀c1, hq₀c1⟩
          · exact ⟨hp₀c2, hq₀c2⟩
        · intro θ' hcos ⟨hp', hq'⟩
          have hgt := second_plane_cell_cos_sub_gt 0 (Or.inr rfl)
            (hhull p₀ hp₀) (hhull q₀ hq₀) hp₀c hq₀c hp' hq' hd₀
          linarith
    · exact Or.inl ⟨0, 2, by decide, j₀, j₂, p₀, hp₀, q₀, hq₀, p₂, hp₂, q₂, hq₂,
        hp₀c, hq₀c, hd₀, hp₂c, hq₂c, hd₂, h02⟩
  · exact Or.inl ⟨0, 1, by decide, j₀, j₁, p₀, hp₀, q₀, hq₀, p₁, hp₁, q₁, hq₁,
      hp₀c, hq₀c, hd₀, hp₁c, hq₁c, hd₁, h01⟩

/-- Cylindrical and shifted-2D-Jung strict-sub-unit five-part Borsuk covering theorem on
`H₃(1/3)`: every admissible body `K` (`Admissible K`) falling into the centered Plane-2 cylinder
(`r₀ = 89/200 = 0.445`) or any shifted 2D disk (`‖c‖ ≥ 6/25`, `ρ ≤ 1/√3`) admits a 5-part
partition of uniform Euclidean diameter at most `999 / 1000 < 1`. -/
theorem admissible_five_part_cover_of_regime {K : Set E} (hK : Admissible K)
    (hregime :
      (∀ x ∈ K, x 2 ^ 2 + x 3 ^ 2 ≤ (89 / 200 : ℝ) ^ 2) ∨
      (∃ c2 c3 rho : ℝ, (6 / 25 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2 ∧ rho ^ 2 ≤ 1 / 3 ∧
        ∀ x ∈ K, (x 2 - c2) ^ 2 + (x 3 - c3) ^ 2 ≤ rho ^ 2)) :
    ∃ (parts : Fin 5 → Set E) (d : ℝ),
      d < 1 ∧ (K ⊆ ⋃ i, parts i) ∧
      ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i, dist x y ≤ d := by
  have hhull := admissible_subset_inEquilateralHull hK
  have hdist_eq : ∀ x ∈ K, ∀ i : Fin 3, dist x (equilateralContact i) ^ 2 ≤ 1 := by
    intro x hx i
    rw [equilateralContact_eq_contact i]
    have hle : dist x (contact false i) ≤ 1 := (hhull x hx).2 i
    nlinarith [dist_nonneg (x := x) (y := contact false i)]
  rcases hregime with hcyl | hjung
  · obtain ⟨parts, hcov, hdiam⟩ :=
      ChebyshevJungStaircase.equilateral_cylinder_89_200_five_cover K (fun x hx =>
        ⟨(hhull x hx).1, hdist_eq x hx, hcyl x hx⟩)
    exact ⟨parts, 999 / 1000, by norm_num, hcov, hdiam⟩
  · obtain ⟨c2, c3, rho, hc, hrho, hdisk⟩ := hjung
    obtain ⟨parts, hcov, hdiam⟩ := shifted_jung_five_cover c2 c3 rho hc hrho K (fun x hx =>
      ⟨(hhull x hx).1, hdist_eq x hx, hdisk x hx⟩)
    exact ⟨parts, 999 / 1000, by norm_num, hcov, hdiam⟩

/-- **Unified Plane-2 Chebyshev Staircase, Polar Acute Cap & `SO(2)`-Invariant Five-Cover**:
For any admissible body `K` (`Admissible K`) and any minimal-radius Plane-2 enclosing disk
`(c₂, c₃, ρ)` of `K` (`IsPlane2ChebyshevDisk K c₂ c₃ ρ`, guaranteed to exist by
`admissible_exists_plane2_chebyshev_disk hK` and satisfy `c₂² + c₃² + ρ² ≤ 1/3`), `K` admits a
strict-sub-unit 5-part cover whenever `(c₂, c₃, ρ)` lies in the Chebyshev–Jung staircase
(`√(c₂² + c₃²) + ρ ≤ 89/200`, or `‖c_V‖ ≥ 3/50 ∧ ρ ≤ 47/100`, or `‖c_V‖ ≥ 11/100 ∧ ρ ≤ 1/2`, or
`‖c_V‖ ≥ 7/50` unconditionally), `(c₂, c₃, ρ)` lies in the polar acute cap `23 / 40 ≤ ρ`, or
`K` is Plane-2 `SO(2)`-invariant (`PlaneTwoRotInvariant K`, covering arbitrary first-plane
cross-sections up to the sharp antipodal/diametral radius ceiling `ρ = 1/2`). -/
theorem admissible_five_part_cover_of_chebyshev_or_rotInvariant {K : Set E} (hK : Admissible K)
    {c2 c3 rho : ℝ} (hcheb : ChebyshevJungStaircase.IsPlane2ChebyshevDisk K c2 c3 rho)
    (hcond :
      Real.sqrt (c2 ^ 2 + c3 ^ 2) + rho ≤ 89 / 200 ∨
      ((3 / 50 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2 ∧ rho ≤ 47 / 100) ∨
      ((11 / 100 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2 ∧ rho ≤ 1 / 2) ∨
      (7 / 50 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2 ∨
      23 / 40 ≤ rho ∨
      PlaneTwoRotInvariant K) :
    ∃ (parts : Fin 5 → Set E) (d : ℝ),
      d < 1 ∧ (K ⊆ ⋃ i, parts i) ∧
      ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i, dist x y ≤ d := by
  rcases hcond with h1 | h2 | h3 | h4 | hcap | hrot
  · obtain ⟨parts, hcov, hdiam⟩ :=
      ChebyshevJungStaircase.admissible_chebyshev_phase_five_cover hK hcheb (Or.inl h1)
    exact ⟨parts, 999 / 1000, by norm_num, hcov, hdiam⟩
  · obtain ⟨parts, hcov, hdiam⟩ :=
      ChebyshevJungStaircase.admissible_chebyshev_phase_five_cover hK hcheb (Or.inr (Or.inl h2))
    exact ⟨parts, 999 / 1000, by norm_num, hcov, hdiam⟩
  · obtain ⟨parts, hcov, hdiam⟩ :=
      ChebyshevJungStaircase.admissible_chebyshev_phase_five_cover hK hcheb
        (Or.inr (Or.inr (Or.inl h3)))
    exact ⟨parts, 999 / 1000, by norm_num, hcov, hdiam⟩
  · obtain ⟨parts, hcov, hdiam⟩ := unconditional_chebyshev_7_50_five_cover hK hcheb h4
    exact ⟨parts, 999 / 1000, by norm_num, hcov, hdiam⟩
  · exact polar_cap_chebyshev_23_40_five_cover hK hcheb hcap
  · exact five_part_cover_of_planeTwoRotInvariant hK hrot

end

end TruthMines.BorsukLowDimension.ThreeContactContinuousObstruction
