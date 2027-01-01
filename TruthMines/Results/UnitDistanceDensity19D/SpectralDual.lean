module

public import TruthMines.Core.Geometry.SphericalRotationalAverage
public import TruthMines.Results.UnitDistanceDensity19D.Statement

/-!
# Nine-Rung Spherical Ladder and Collinear Hypermetric Spectral Dual in `ℝ¹⁹`

Specializes `TruthMines.Core.Geometry.SphericalRotationalAverage` to dimension `d = 19`:

1. Collinear three-point hypermetric cuts `(0, r₁, r₁ + r₂) ⊂ ℝ × {0}` with integer weights
   `b = (1, -1, 1)` (`r₁, r₂, w ≥ 0`), whose isotropic `O(19)` radial response equals
   `1 - Ω₁₉(r₁ t) - Ω₁₉(r₂ t) + Ω₁₉((r₁ + r₂) t)`.
2. The 9-rung scale-derivative ladder `(Ω₁₉, Ω₁₇, Ω₁₅, Ω₁₃, Ω₁₁, Ω₉, Ω₇, Ω₅, Ω₃)`
   (`2k ≤ 19 - 2 = 17` for `k = 0, …, 8`), yielding `compact_volume_le_of_dualProfile19D`,
   `upperCubeDensity_le_of_dualProfile19D`, and `unitDistanceSupremeDensity_le_of_dualProfile19D`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity19D

noncomputable section

open MeasureTheory
open TruthMines.Core.Geometry.TorusSpectralDual
open TruthMines.Core.Geometry.SphericalRotationalAverage

/-- Collinear 3-point hypermetric cut at `((0, 0), (r₁, 0), (r₁ + r₂, 0)) ∈ ℝ²` with integer
weights `b = (1, -1, 1)` and dual multiplier `w ≥ 0`. -/
def mkCollinearCut (r1 r2 w : ℝ) (hw : 0 ≤ w) : PlanarHypermetricCut where
  arity := 3
  pts := ![(0, 0), (r1, 0), (r1 + r2, 0)]
  b := ![1, -1, 1]
  weight := w
  weight_nonneg := hw

theorem mkCollinearCut_responseOf {r1 r2 w : ℝ} (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hw : 0 ≤ w)
    (t : ℝ) :
    (mkCollinearCut r1 r2 w hw).responseOf (sphericalOmega 19) t =
      1 - sphericalOmega 19 (r1 * t) - sphericalOmega 19 (r2 * t) +
        sphericalOmega 19 ((r1 + r2) * t) := by
  unfold PlanarHypermetricCut.responseOf PlanarHypermetricCut.coeff
    PlanarHypermetricCut.pairDist mkCollinearCut
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hd00 : Real.sqrt (((0 : ℝ) - 0) ^ 2 + ((0 : ℝ) - 0) ^ 2) = 0 := by norm_num
  have hd11 : Real.sqrt ((r1 - r1) ^ 2 + ((0 : ℝ) - 0) ^ 2) = 0 := by
    rw [sub_self]; norm_num
  have hd22 : Real.sqrt (((r1 + r2) - (r1 + r2)) ^ 2 + ((0 : ℝ) - 0) ^ 2) = 0 := by
    rw [sub_self]; norm_num
  have hd01 : Real.sqrt ((r1 - 0) ^ 2 + ((0 : ℝ) - 0) ^ 2) = r1 := by
    rw [sub_zero, sub_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr1]
  have hd10 : Real.sqrt ((0 - r1) ^ 2 + ((0 : ℝ) - 0) ^ 2) = r1 := by
    rw [show (0 - r1) ^ 2 + ((0 : ℝ) - 0) ^ 2 = r1 ^ 2 by ring, Real.sqrt_sq hr1]
  have hd02 : Real.sqrt (((r1 + r2) - 0) ^ 2 + ((0 : ℝ) - 0) ^ 2) = r1 + r2 := by
    rw [sub_zero, sub_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (add_nonneg hr1 hr2)]
  have hd20 : Real.sqrt ((0 - (r1 + r2)) ^ 2 + ((0 : ℝ) - 0) ^ 2) = r1 + r2 := by
    rw [show (0 - (r1 + r2)) ^ 2 + ((0 : ℝ) - 0) ^ 2 = (r1 + r2) ^ 2 by ring,
      Real.sqrt_sq (add_nonneg hr1 hr2)]
  have hd12 : Real.sqrt (((r1 + r2) - r1) ^ 2 + ((0 : ℝ) - 0) ^ 2) = r2 := by
    rw [show ((r1 + r2) - r1) ^ 2 + ((0 : ℝ) - 0) ^ 2 = r2 ^ 2 by ring, Real.sqrt_sq hr2]
  have hd21 : Real.sqrt ((r1 - (r1 + r2)) ^ 2 + ((0 : ℝ) - 0) ^ 2) = r2 := by
    rw [show (r1 - (r1 + r2)) ^ 2 + ((0 : ℝ) - 0) ^ 2 = r2 ^ 2 by ring, Real.sqrt_sq hr2]
  rw [hd00, hd11, hd22, hd01, hd10, hd02, hd20, hd12, hd21]
  simp only [Fin.reduceEq, ↓reduceIte, zero_mul, sphericalOmega_zero]
  norm_num
  ring

/-- The 9-rung `(19, 17, 15, 13, 11, 9, 7, 5, 3)` ladder list for `d = 19`. -/
def ladderRungs19D (c19 c17 c15 c13 c11 c9 c7 c5 c3 : ℝ) : List (ℝ × ℕ) :=
  [(c19, 0), (c17, 1), (c15, 2), (c13, 3), (c11, 4), (c9, 5), (c7, 6), (c5, 7), (c3, 8)]

theorem ladderRungs19D_valid (c19 c17 c15 c13 c11 c9 c7 c5 c3 : ℝ) :
    ∀ q ∈ ladderRungs19D c19 c17 c15 c13 c11 c9 c7 c5 c3, 2 * q.2 ≤ 19 - 2 := by
  intro q hq
  simp only [ladderRungs19D, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Explicit 19D radial dual profile combining `B`, the 9 spherical Bessel rungs
`(Ω₁₉, Ω₁₇, Ω₁₅, Ω₁₃, Ω₁₁, Ω₉, Ω₇, Ω₅, Ω₃)`, and a list of planar hypermetric cuts. -/
def dualProfile19D (B c19 c17 c15 c13 c11 c9 c7 c5 c3 : ℝ)
    (cuts : List PlanarHypermetricCut) (t : ℝ) : ℝ :=
  radialDualProfile B
    ((ladderRungs19D c19 c17 c15 c13 c11 c9 c7 c5 c3).map fun q =>
      (q.1, sphericalOmega (19 - 2 * q.2)))
    (sphericalOmega 19) cuts t

theorem dualProfile19D_eq (B c19 c17 c15 c13 c11 c9 c7 c5 c3 : ℝ)
    (cuts : List PlanarHypermetricCut) (t : ℝ) :
    dualProfile19D B c19 c17 c15 c13 c11 c9 c7 c5 c3 cuts t =
      B + c19 * sphericalOmega 19 t + c17 * sphericalOmega 17 t +
        c15 * sphericalOmega 15 t + c13 * sphericalOmega 13 t +
        c11 * sphericalOmega 11 t + c9 * sphericalOmega 9 t +
        c7 * sphericalOmega 7 t + c5 * sphericalOmega 5 t +
        c3 * sphericalOmega 3 t -
        (cuts.map fun C => C.weight * C.responseOf (sphericalOmega 19) t).sum := by
  unfold dualProfile19D radialDualProfile ladderRungs19D
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  ring

theorem compact_volume_le_of_dualProfile19D {B : ℝ} (hB : 0 ≤ B)
    (c19 c17 c15 c13 c11 c9 c7 c5 c3 : ℝ) (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile19D B c19 c17 c15 c13 c11 c9 c7 c5 c3 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile19D B c19 c17 c15 c13 c11 c9 c7 c5 c3 cuts t)
    {L : ℝ} (hL : 0 < L) {K : Set Space19}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L)
    (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ B * (L + 2) ^ 19 :=
  compact_volume_le_of_sphericalLadder (d := 19) (by omega) hB
    (ladderRungs19D c19 c17 c15 c13 c11 c9 c7 c5 c3)
    (ladderRungs19D_valid c19 c17 c15 c13 c11 c9 c7 c5 c3)
    cuts h_zero h_pos hL hK_comp hK_cube hK_avoid

theorem upperCubeDensity_le_of_dualProfile19D {B : ℝ} (hB : 0 ≤ B)
    (c19 c17 c15 c13 c11 c9 c7 c5 c3 : ℝ) (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile19D B c19 c17 c15 c13 c11 c9 c7 c5 c3 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile19D B c19 c17 c15 c13 c11 c9 c7 c5 c3 cuts t)
    {A : Set Space19} (hA_meas : NullMeasurableSet A volume)
    (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  upperCubeDensity_le_of_sphericalLadder (d := 19) (by omega) hB
    (ladderRungs19D c19 c17 c15 c13 c11 c9 c7 c5 c3)
    (ladderRungs19D_valid c19 c17 c15 c13 c11 c9 c7 c5 c3)
    cuts h_zero h_pos hA_meas hA_avoid

theorem unitDistanceSupremeDensity_le_of_dualProfile19D {B : ℝ} (hB : 0 ≤ B)
    (c19 c17 c15 c13 c11 c9 c7 c5 c3 : ℝ) (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile19D B c19 c17 c15 c13 c11 c9 c7 c5 c3 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile19D B c19 c17 c15 c13 c11 c9 c7 c5 c3 cuts t) :
    unitDistanceSupremeDensity ≤ B :=
  unitDistanceSupremeDensity_le_of_sphericalLadder (d := 19) (by omega) hB
    (ladderRungs19D c19 c17 c15 c13 c11 c9 c7 c5 c3)
    (ladderRungs19D_valid c19 c17 c15 c13 c11 c9 c7 c5 c3)
    cuts h_zero h_pos

end

end TruthMines.Results.UnitDistanceDensity19D
