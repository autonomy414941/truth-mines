module

public import TruthMines.Core.Geometry.SphericalRotationalAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TruthMines.Results.UnitDistanceDensity21D.Statement

/-!
# Eleven-Rung Spherical Bessel Scale-Derivative Spectral Dual in `ℝ²¹`

Specializes `TruthMines.Core.Geometry.SphericalRotationalAverage` and `TruthMines.Core.Geometry.TorusSpectralDual`
to dimension `d = 21` across the full 11-rung odd-dimensional scale-derivative ladder
`(Ω₂₁, Ω₁₉, Ω₁₇, Ω₁₅, Ω₁₃, Ω₁₁, Ω₉, Ω₇, Ω₅, Ω₃, cos)`:

1. Uses `tsum_sphericalOmega_ladder_band` (`d = 21`, `k = 0, …, 9`) to propagate band vanishing
   from `Ω₂₁` down through `Ω₁₉, Ω₁₇, Ω₁₅, Ω₁₃, Ω₁₁, Ω₉, Ω₇, Ω₅, Ω₃`.
2. Extends the ladder by one final scale-derivative step `x * Ω₃'(x) = cos x - Ω₃(x)` to include
   `Real.cos` (`Ω₁`), yielding `compact_volume_le_of_dualProfile21D`,
   `upperCubeDensity_le_of_dualProfile21D`, and `unitDistanceSupremeDensity_le_of_dualProfile21D`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity21D

noncomputable section

open MeasureTheory Filter
open TruthMines.Core.Geometry.TorusSpectralDual
open TruthMines.Core.Geometry.SphericalRotationalAverage

theorem sphericalOmega_3_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 3 x = Real.sin x / x := by
  simp [sphericalOmega_three, hx]

theorem mul_sphericalOmegaDeriv_3 (x : ℝ) :
    x * sphericalOmegaDeriv 3 x = Real.cos x - sphericalOmega 3 x := by
  by_cases hx : x = 0
  · subst hx
    simp [sphericalOmega_zero]
  · have h_ev : (fun u : ℝ => Real.sin u / u) =ᶠ[nhds x] sphericalOmega 3 := by
      filter_upwards [eventually_ne_nhds hx] with u hu
      exact (sphericalOmega_3_eq hu).symm
    have hd_quot : HasDerivAt (fun u : ℝ => Real.sin u / u)
        ((Real.cos x * x - Real.sin x * 1) / x ^ 2) x :=
      (Real.hasDerivAt_sin x).div (hasDerivAt_id' x) hx
    have hd_eq : sphericalOmegaDeriv 3 x = (Real.cos x * x - Real.sin x * 1) / x ^ 2 :=
      (hasDerivAt_sphericalOmega 3 x).unique (hd_quot.congr_of_eventuallyEq h_ev.symm)
    rw [hd_eq, sphericalOmega_3_eq hx]
    field_simp [hx]

theorem hasDerivAt_sphericalOmega_3_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => sphericalOmega 3 (s * t))
      (1 * (Real.cos (ρ * t) - sphericalOmega 3 (ρ * t)) / ρ) ρ := by
  have hcomp := (hasDerivAt_sphericalOmega 3 (ρ * t)).comp ρ
    ((hasDerivAt_id ρ).mul_const t)
  refine hcomp.congr_deriv ?_
  have hmul := mul_sphericalOmegaDeriv_3 (ρ * t)
  apply mul_left_cancel₀ hρ
  calc ρ * (sphericalOmegaDeriv 3 (ρ * t) * (1 * t))
    _ = (ρ * t) * sphericalOmegaDeriv 3 (ρ * t) := by ring
    _ = Real.cos (ρ * t) - sphericalOmega 3 (ρ * t) := hmul
    _ = ρ * (1 * (Real.cos (ρ * t) - sphericalOmega 3 (ρ * t)) / ρ) := by
        field_simp [hρ]

/-- Explicit 21D 11-rung radial dual profile combining `B` and the multipliers
`(c21, c19, c17, c15, c13, c11, c9, c7, c5, c3, cCos)` on
`(Ω₂₁, Ω₁₉, Ω₁₇, Ω₁₅, Ω₁₃, Ω₁₁, Ω₉, Ω₇, Ω₅, Ω₃, cos)`. -/
def dualProfile21D (B c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos t : ℝ) : ℝ :=
  B + c21 * sphericalOmega 21 t + c19 * sphericalOmega 19 t +
    c17 * sphericalOmega 17 t + c15 * sphericalOmega 15 t +
    c13 * sphericalOmega 13 t + c11 * sphericalOmega 11 t +
    c9 * sphericalOmega 9 t + c7 * sphericalOmega 7 t +
    c5 * sphericalOmega 5 t + c3 * sphericalOmega 3 t +
    cCos * Real.cos t

private abbrev radialTerms21D (c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos : ℝ) :
    List (ℝ × (ℝ → ℝ)) :=
  [(c21, sphericalOmega 21), (c19, sphericalOmega 19), (c17, sphericalOmega 17),
   (c15, sphericalOmega 15), (c13, sphericalOmega 13), (c11, sphericalOmega 11),
   (c9, sphericalOmega 9), (c7, sphericalOmega 7), (c5, sphericalOmega 5),
   (c3, sphericalOmega 3), (cCos, Real.cos)]

private theorem dualProfile21D_eq_radialDualProfile
    (B c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos t : ℝ) :
    dualProfile21D B c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos t =
      radialDualProfile B (radialTerms21D c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos)
        (isotropicPlanarRotationFrame 21 (by omega)).kernel [] t := by
  unfold dualProfile21D radialDualProfile radialTerms21D
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private theorem radialTerms21D_bdd (c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos : ℝ) :
    ∀ p ∈ radialTerms21D c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos, ∀ x, |p.2 x| ≤ 1 := by
  intro p hp x
  simp only [radialTerms21D, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact abs_sphericalOmega_le_one 21 x
  · exact abs_sphericalOmega_le_one 19 x
  · exact abs_sphericalOmega_le_one 17 x
  · exact abs_sphericalOmega_le_one 15 x
  · exact abs_sphericalOmega_le_one 13 x
  · exact abs_sphericalOmega_le_one 11 x
  · exact abs_sphericalOmega_le_one 9 x
  · exact abs_sphericalOmega_le_one 7 x
  · exact abs_sphericalOmega_le_one 5 x
  · exact abs_sphericalOmega_le_one 3 x
  · exact Real.abs_cos_le_one x

private theorem radialLadder21D_vanish (c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos : ℝ)
    {w_n t_n : (Fin 21 → ℤ) → ℝ} {η : ℝ}
    (hw_nn : ∀ n, 0 ≤ w_n n) (hw_sum : Summable w_n)
    (_hη_pos : 0 < η) (hη_lt : η < 1 / 2)
    (h_band : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : Fin 21 → ℤ, w_n n * sphericalOmega 21 (ρ * t_n n)) = 0) :
    ∀ p ∈ radialTerms21D c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos,
      (∑' n : Fin 21 → ℤ, w_n n * p.2 (t_n n)) = 0 := by
  have hladder := tsum_sphericalOmega_ladder_band hw_nn hw_sum hη_lt (d := 21) (by omega) h_band
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 - η) (1 + η) := ⟨by linarith, by linarith⟩
  have h_om3_band : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : Fin 21 → ℤ, w_n n * sphericalOmega 3 (ρ * t_n n)) = 0 :=
    hladder 9 (by omega)
  intro p hp
  simp only [radialTerms21D, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using hladder 0 (by omega) 1 h1_mem
  · simpa using hladder 1 (by omega) 1 h1_mem
  · simpa using hladder 2 (by omega) 1 h1_mem
  · simpa using hladder 3 (by omega) 1 h1_mem
  · simpa using hladder 4 (by omega) 1 h1_mem
  · simpa using hladder 5 (by omega) 1 h1_mem
  · simpa using hladder 6 (by omega) 1 h1_mem
  · simpa using hladder 7 (by omega) 1 h1_mem
  · simpa using hladder 8 (by omega) 1 h1_mem
  · simpa using h_om3_band 1 h1_mem
  · have hcos := tsum_scale_deriv_transfer hw_nn hw_sum t_n one_ne_zero
      (abs_sphericalOmega_le_one 3) Real.abs_cos_le_one
      (continuous_sphericalOmega 3) Real.continuous_cos
      (fun t _ hne => hasDerivAt_sphericalOmega_3_scale t hne)
      hη_lt h_om3_band h1_mem
    simpa using hcos

/-- **Isotropic Eleven-Rung Compact Volume Bound in `ℝ²¹`**. -/
theorem compact_volume_le_of_dualProfile21D {B : ℝ} (hB : 0 ≤ B)
    (c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos : ℝ)
    (h_zero : 1 ≤ dualProfile21D B c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile21D B c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos t)
    {L : ℝ} (hL : 0 < L) {K : Set Space21}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 21 L)
    (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ B * (L + 2) ^ 21 :=
  compact_volume_le_of_radialDual (isotropicPlanarRotationFrame 21 (by omega)) hB
    (radialTerms21D c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos)
    (radialTerms21D_bdd c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos)
    (radialLadder21D_vanish c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos)
    []
    (by simpa [dualProfile21D_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile21D_eq_radialDualProfile] using h_pos t ht)
    hL hK_comp hK_cube hK_avoid

/-- **Isotropic Eleven-Rung Upper Cube Density Bound in `ℝ²¹`**. -/
theorem upperCubeDensity_le_of_dualProfile21D {B : ℝ} (hB : 0 ≤ B)
    (c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos : ℝ)
    (h_zero : 1 ≤ dualProfile21D B c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile21D B c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos t)
    {A : Set Space21} (hA_meas : NullMeasurableSet A volume)
    (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  upperCubeDensity_le_of_radialDual (isotropicPlanarRotationFrame 21 (by omega)) hB
    (radialTerms21D c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos)
    (radialTerms21D_bdd c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos)
    (radialLadder21D_vanish c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos)
    []
    (by simpa [dualProfile21D_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile21D_eq_radialDualProfile] using h_pos t ht)
    hA_meas hA_avoid

/-- **Isotropic Eleven-Rung Supreme Density Bound (`m₁(ℝ²¹) ≤ B`)**. -/
theorem unitDistanceSupremeDensity_le_of_dualProfile21D {B : ℝ} (hB : 0 ≤ B)
    (c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos : ℝ)
    (h_zero : 1 ≤ dualProfile21D B c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile21D B c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos t) :
    unitDistanceSupremeDensity ≤ B :=
  unitDistanceSupremeDensity_le_of_radialDual (isotropicPlanarRotationFrame 21 (by omega)) hB
    (radialTerms21D c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos)
    (radialTerms21D_bdd c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos)
    (radialLadder21D_vanish c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cCos)
    []
    (by simpa [dualProfile21D_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile21D_eq_radialDualProfile] using h_pos t ht)

end

end TruthMines.Results.UnitDistanceDensity21D
