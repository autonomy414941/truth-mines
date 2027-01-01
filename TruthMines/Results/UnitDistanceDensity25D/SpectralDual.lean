module

public import TruthMines.Core.Geometry.SphericalRotationalAverage
public import TruthMines.Results.UnitDistanceDensity25D.Statement

/-!
# Twelve-Rung Spherical Ladder and Planar Hypermetric Spectral Dual in `ℝ²⁵`

Specializes `TruthMines.Core.Geometry.SphericalRotationalAverage` to dimension `d = 25`:

1. The 12-rung odd scale-derivative ladder
   `(Ω₂₅, Ω₂₃, Ω₂₁, Ω₁₉, Ω₁₇, Ω₁₅, Ω₁₃, Ω₁₁, Ω₉, Ω₇, Ω₅, Ω₃)`
   (`2k ≤ 25 - 2 = 23` for `k = 0, …, 11`).
2. Arbitrary planar hypermetric cuts (`PlanarHypermetricCut`, including collinear three-point
   hypermetric cuts `((0, 0), (r₁, 0), (r₁ + r₂, 0)) ⊂ ℝ²` with integer weights `b = (1, -1, 1)`),
   yielding `compact_volume_le_of_dualProfile25D`, `upperCubeDensity_le_of_dualProfile25D`, and
   `unitDistanceSupremeDensity_le_of_dualProfile25D`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity25D

noncomputable section

open MeasureTheory
open TruthMines.Core.Geometry.TorusSpectralDual
open TruthMines.Core.Geometry.SphericalRotationalAverage

/-- The 12-rung `(25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3)` ladder list for `d = 25`. -/
def ladderRungs25D (c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 : ℝ) : List (ℝ × ℕ) :=
  [(c25, 0), (c23, 1), (c21, 2), (c19, 3), (c17, 4), (c15, 5), (c13, 6), (c11, 7), (c9, 8),
   (c7, 9), (c5, 10), (c3, 11)]

theorem ladderRungs25D_valid (c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 : ℝ) :
    ∀ q ∈ ladderRungs25D c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3, 2 * q.2 ≤ 25 - 2 := by
  intro q hq
  simp only [ladderRungs25D, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Explicit 25D radial dual profile combining `B`, the 12 spherical Bessel rungs
`(Ω₂₅, Ω₂₃, Ω₂₁, Ω₁₉, Ω₁₇, Ω₁₅, Ω₁₃, Ω₁₁, Ω₉, Ω₇, Ω₅, Ω₃)`, and a list of planar hypermetric cuts. -/
def dualProfile25D (B c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 : ℝ)
    (cuts : List PlanarHypermetricCut) (t : ℝ) : ℝ :=
  radialDualProfile B
    ((ladderRungs25D c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3).map fun q =>
      (q.1, sphericalOmega (25 - 2 * q.2)))
    (sphericalOmega 25) cuts t

theorem dualProfile25D_eq (B c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 : ℝ)
    (cuts : List PlanarHypermetricCut) (t : ℝ) :
    dualProfile25D B c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cuts t =
      B + c25 * sphericalOmega 25 t + c23 * sphericalOmega 23 t +
        c21 * sphericalOmega 21 t + c19 * sphericalOmega 19 t +
        c17 * sphericalOmega 17 t + c15 * sphericalOmega 15 t +
        c13 * sphericalOmega 13 t + c11 * sphericalOmega 11 t +
        c9 * sphericalOmega 9 t + c7 * sphericalOmega 7 t +
        c5 * sphericalOmega 5 t + c3 * sphericalOmega 3 t -
        (cuts.map fun C => C.weight * C.responseOf (sphericalOmega 25) t).sum := by
  unfold dualProfile25D radialDualProfile ladderRungs25D
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  ring

theorem compact_volume_le_of_dualProfile25D {B : ℝ} (hB : 0 ≤ B)
    (c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 : ℝ) (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile25D B c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile25D B c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cuts t)
    {L : ℝ} (hL : 0 < L) {K : Set Space25}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L)
    (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ B * (L + 2) ^ 25 :=
  compact_volume_le_of_sphericalLadder (d := 25) (by omega) hB
    (ladderRungs25D c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3)
    (ladderRungs25D_valid c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3)
    cuts h_zero h_pos hL hK_comp hK_cube hK_avoid

theorem upperCubeDensity_le_of_dualProfile25D {B : ℝ} (hB : 0 ≤ B)
    (c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 : ℝ) (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile25D B c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile25D B c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cuts t)
    {A : Set Space25} (hA_meas : NullMeasurableSet A volume)
    (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  upperCubeDensity_le_of_sphericalLadder (d := 25) (by omega) hB
    (ladderRungs25D c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3)
    (ladderRungs25D_valid c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3)
    cuts h_zero h_pos hA_meas hA_avoid

theorem unitDistanceSupremeDensity_le_of_dualProfile25D {B : ℝ} (hB : 0 ≤ B)
    (c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 : ℝ) (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile25D B c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile25D B c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3 cuts t) :
    unitDistanceSupremeDensity ≤ B :=
  unitDistanceSupremeDensity_le_of_sphericalLadder (d := 25) (by omega) hB
    (ladderRungs25D c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3)
    (ladderRungs25D_valid c25 c23 c21 c19 c17 c15 c13 c11 c9 c7 c5 c3)
    cuts h_zero h_pos

end

end TruthMines.UnitDistanceDensity25D
