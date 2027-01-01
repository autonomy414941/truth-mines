module

public import TruthMines.Core.Geometry.SphericalRotationalAverage
public import TruthMines.Results.UnitDistanceDensity15D.Statement

/-!
# Seven-Rung Spherical Ladder and Collinear Hypermetric Spectral Dual in `ℝ¹⁵`

Specializes `TruthMines.Core.Geometry.SphericalRotationalAverage` to dimension `d = 15`:

1. Collinear three-point hypermetric cuts `(0, r₁, r₁ + r₂) ⊂ ℝ × {0}` with integer weights
   `b = (1, -1, 1)` (`r₁, r₂, w ≥ 0`), whose isotropic `O(15)` radial response equals
   `1 - Ω₁₅(r₁ t) - Ω₁₅(r₂ t) + Ω₁₅((r₁ + r₂) t)`.
2. The 7-rung scale-derivative ladder `(Ω₁₅, Ω₁₃, Ω₁₁, Ω₉, Ω₇, Ω₅, Ω₃)` (`2k ≤ 15 - 2 = 13` for
   `k = 0, …, 6`), yielding `compact_volume_le_of_dualProfile15D`,
   `upperCubeDensity_le_of_dualProfile15D`, and `unitDistanceSupremeDensity_le_of_dualProfile15D`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity15D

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
    (mkCollinearCut r1 r2 w hw).responseOf (sphericalOmega 15) t =
      1 - sphericalOmega 15 (r1 * t) - sphericalOmega 15 (r2 * t) +
        sphericalOmega 15 ((r1 + r2) * t) := by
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

/-- The 7-rung `(15, 13, 11, 9, 7, 5, 3)` ladder list for `d = 15`. -/
def ladderRungs15D (c15 c13 c11 c9 c7 c5 c3 : ℝ) : List (ℝ × ℕ) :=
  [(c15, 0), (c13, 1), (c11, 2), (c9, 3), (c7, 4), (c5, 5), (c3, 6)]

theorem ladderRungs15D_valid (c15 c13 c11 c9 c7 c5 c3 : ℝ) :
    ∀ q ∈ ladderRungs15D c15 c13 c11 c9 c7 c5 c3, 2 * q.2 ≤ 15 - 2 := by
  intro q hq
  simp only [ladderRungs15D, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Explicit 15D radial dual profile combining `B`, the 7 spherical Bessel rungs
`(Ω₁₅, Ω₁₃, Ω₁₁, Ω₉, Ω₇, Ω₅, Ω₃)`, and a list of planar hypermetric cuts. -/
def dualProfile15D (B c15 c13 c11 c9 c7 c5 c3 : ℝ)
    (cuts : List PlanarHypermetricCut) (t : ℝ) : ℝ :=
  radialDualProfile B
    ((ladderRungs15D c15 c13 c11 c9 c7 c5 c3).map fun q =>
      (q.1, sphericalOmega (15 - 2 * q.2)))
    (sphericalOmega 15) cuts t

theorem dualProfile15D_eq (B c15 c13 c11 c9 c7 c5 c3 : ℝ)
    (cuts : List PlanarHypermetricCut) (t : ℝ) :
    dualProfile15D B c15 c13 c11 c9 c7 c5 c3 cuts t =
      B + c15 * sphericalOmega 15 t + c13 * sphericalOmega 13 t +
        c11 * sphericalOmega 11 t + c9 * sphericalOmega 9 t +
        c7 * sphericalOmega 7 t + c5 * sphericalOmega 5 t +
        c3 * sphericalOmega 3 t -
        (cuts.map fun C => C.weight * C.responseOf (sphericalOmega 15) t).sum := by
  unfold dualProfile15D radialDualProfile ladderRungs15D
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  ring

theorem compact_volume_le_of_dualProfile15D {B : ℝ} (hB : 0 ≤ B)
    (c15 c13 c11 c9 c7 c5 c3 : ℝ) (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile15D B c15 c13 c11 c9 c7 c5 c3 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile15D B c15 c13 c11 c9 c7 c5 c3 cuts t)
    {L : ℝ} (hL : 0 < L) {K : Set Space15}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L)
    (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ B * (L + 2) ^ 15 :=
  compact_volume_le_of_sphericalLadder (d := 15) (by omega) hB
    (ladderRungs15D c15 c13 c11 c9 c7 c5 c3)
    (ladderRungs15D_valid c15 c13 c11 c9 c7 c5 c3)
    cuts h_zero h_pos hL hK_comp hK_cube hK_avoid

theorem upperCubeDensity_le_of_dualProfile15D {B : ℝ} (hB : 0 ≤ B)
    (c15 c13 c11 c9 c7 c5 c3 : ℝ) (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile15D B c15 c13 c11 c9 c7 c5 c3 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile15D B c15 c13 c11 c9 c7 c5 c3 cuts t)
    {A : Set Space15} (hA_meas : NullMeasurableSet A volume)
    (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  upperCubeDensity_le_of_sphericalLadder (d := 15) (by omega) hB
    (ladderRungs15D c15 c13 c11 c9 c7 c5 c3)
    (ladderRungs15D_valid c15 c13 c11 c9 c7 c5 c3)
    cuts h_zero h_pos hA_meas hA_avoid

theorem unitDistanceSupremeDensity_le_of_dualProfile15D {B : ℝ} (hB : 0 ≤ B)
    (c15 c13 c11 c9 c7 c5 c3 : ℝ) (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile15D B c15 c13 c11 c9 c7 c5 c3 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile15D B c15 c13 c11 c9 c7 c5 c3 cuts t) :
    unitDistanceSupremeDensity ≤ B :=
  unitDistanceSupremeDensity_le_of_sphericalLadder (d := 15) (by omega) hB
    (ladderRungs15D c15 c13 c11 c9 c7 c5 c3)
    (ladderRungs15D_valid c15 c13 c11 c9 c7 c5 c3)
    cuts h_zero h_pos

end

end TruthMines.Results.UnitDistanceDensity15D
