module

public import TruthMines.Core.Geometry.SphericalRotationalAverage
public import TruthMines.Core.Geometry.TorusSpectralDual
public import TruthMines.Core.Geometry.EuclideanPeriodization
public import TruthMines.Results.UnitDistanceDensity10D.RotationalAverage

/-!
# Torus Parseval Identity, Four-Rung Radial-Derivative Ladder, and Spectral Dual Synthesis in `ℝ¹⁰`

This module instantiates the dimension-generic spectral dual framework in
`TruthMines.Core.Geometry.TorusSpectralDual` at `d = 10` with the `O(10)`-invariant planar frame
`(rotDomain, rot2D, omega10)` and the even-dimensional spherical Bessel ladder
`omega10 → omega8 → omega6 → omega4 → besselJ 2` (via `besselJ 2 = omega4 - besselJ 0`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity10D

open TruthMines.Core.Geometry.EuclideanPeriodization (torusProj)

noncomputable section

open scoped ComplexConjugate ENNReal TruthMines.Core.Geometry.EuclideanPeriodization
open MeasureTheory Set Filter Topology
open TruthMines.UnitDistanceDensity4D
open TruthMines.Core.Geometry.SphericalRotationalAverage

/-- Spatial frequency vector `ξ(L, n) = (2π / (L + 2)) * n ∈ ℝ¹⁰` associated to the torus Fourier
mode `n : Fin 10 → ℤ` at period `L + 2`. -/
abbrev freqVec (L : ℝ) (n : Fin 10 → ℤ) : Space10 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec L n

theorem freqVec_zero (L : ℝ) : freqVec L 0 = 0 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec_zero L

theorem freqVec_ne_zero {L : ℝ} (hL : 0 < L) {n : Fin 10 → ℤ} (hn : n ≠ 0) :
    freqVec L n ≠ 0 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec_ne_zero hL hn

theorem norm_freqVec_pos {L : ℝ} (hL : 0 < L) {n : Fin 10 → ℤ} (hn : n ≠ 0) :
    0 < ‖freqVec L n‖ :=
  TruthMines.Core.Geometry.TorusSpectralDual.norm_freqVec_pos hL hn

/-- **Torus Parseval Autocorrelation Formula on `(ℝ / ℤ)¹⁰`**. -/
theorem torus_autocorrelation_hasSum (L : ℝ) {S : Set (UnitAddTorus (Fin 10))}
    (hS : MeasurableSet S) (h : Space10) :
    HasSum
      (fun n : Fin 10 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
          Real.cos (inner ℝ (freqVec L n) h))
      (∫ u : UnitAddTorus (Fin 10),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • h))) :=
  TruthMines.Core.Geometry.TorusSpectralDual.torus_autocorrelation_hasSum L hS h

theorem hasSum_sq_mFourierCoeff_indicator {S : Set (UnitAddTorus (Fin 10))} (hS : MeasurableSet S) :
    HasSum
      (fun n : Fin 10 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2)
      (∫ u : UnitAddTorus (Fin 10), S.indicator (fun _ => (1 : ℝ)) u) :=
  TruthMines.Core.Geometry.TorusSpectralDual.hasSum_sq_mFourierCoeff_indicator hS

/-- `O(10)`-invariant planar rotation frame equipping `Space10` with radial kernel `omega10`. -/
abbrev rotFrame10D :
    TruthMines.Core.Geometry.TorusSpectralDual.PlanarRotationFrame 10 (Space10 × Space10) where
  domain := rotDomain
  rot2D := rot2D
  kernel := omega10
  measurableSet_domain := measurableSet_rotDomain
  volume_domain_lt_top := volume_rotDomain_lt_top
  volume_domain_toReal_pos := volume_rotDomain_toReal_pos
  measurable_rot2D := measurable_rot2D
  rot2D_sub p a0 a1 b0 b1 := by unfold rot2D; rw [sub_smul, sub_smul]; abel
  norm_rot2D hp x0 x1 := norm_rot2D hp x0 x1
  setIntegral_cos_inner := setIntegral_rotDomain_cos_inner
  abs_kernel_le_one := abs_omega10_le_one

/-- Planar integer hypermetric cut type imported from `TruthMines.Core.Geometry.TorusSpectralDual`. -/
abbrev PlanarHypermetricCut : Type :=
  TruthMines.Core.Geometry.TorusSpectralDual.PlanarHypermetricCut

/-- Pairwise quadratic matrix entry `Q_{i, j}` of `(1 / 2) * S * (S - 1)`. -/
def PlanarHypermetricCut.coeff (C : PlanarHypermetricCut) (i j : Fin C.arity) : ℝ :=
  if i = j then ((C.b i : ℝ) ^ 2 - (C.b i : ℝ)) / 2
  else ((C.b i : ℝ) * (C.b j : ℝ)) / 2

/-- Pairwise Euclidean distance between planar vertices `pts i` and `pts j`. -/
def PlanarHypermetricCut.pairDist (C : PlanarHypermetricCut) (i j : Fin C.arity) : ℝ :=
  Real.sqrt (((C.pts j).1 - (C.pts i).1) ^ 2 + ((C.pts j).2 - (C.pts i).2) ^ 2)

/-- Radial spectral response `∑_{i, j} Q_{i, j} * omega10 (pairDist i j * t)` at frequency `t`. -/
def PlanarHypermetricCut.response (C : PlanarHypermetricCut) (t : ℝ) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity, C.coeff i j * omega10 (C.pairDist i j * t)

/-- The 10D dual spectral profile `H(t)` combining the objective constant `B`, the five bounded
radial-derivative multipliers `(c10, c8, c6, c4, cJ2)` on `(omega10, omega8, omega6, omega4, besselJ 2)`,
and any list of planar integer hypermetric cuts. -/
def dualProfile (B c10 c8 c6 c4 cJ2 : ℝ) (cuts : List PlanarHypermetricCut) (t : ℝ) : ℝ :=
  B + c10 * omega10 t + c8 * omega8 t + c6 * omega6 t + c4 * omega4 t + cJ2 * besselJ 2 t -
    (cuts.map fun C => C.weight * C.response t).sum

/-- The last two coefficients use `J₂ = Ω₄ - Ω₂`. Each index counts steps of size two
down from dimension 10. -/
private def rungs (c10 c8 c6 c4 cJ2 : ℝ) : List (ℝ × ℕ) :=
  [(c10, 0), (c8, 1), (c6, 2), (c4 + cJ2, 3), (-cJ2, 4)]

private theorem rungs_valid (c10 c8 c6 c4 cJ2 : ℝ) :
    ∀ q ∈ rungs c10 c8 c6 c4 cJ2, 2 * q.2 ≤ 10 - 2 := by
  norm_num [rungs]

private theorem dualProfile_eq_radialDualProfile (B c10 c8 c6 c4 cJ2 : ℝ)
    (cuts : List PlanarHypermetricCut) (t : ℝ) :
    dualProfile B c10 c8 c6 c4 cJ2 cuts t =
      TruthMines.Core.Geometry.TorusSpectralDual.radialDualProfile B
        ((rungs c10 c8 c6 c4 cJ2).map fun q => (q.1, sphericalOmega (10 - 2 * q.2)))
        (sphericalOmega 10) cuts t := by
  have hcuts : (cuts.map fun C => C.weight * C.response t) =
      cuts.map fun C => C.weight * C.responseOf omega10 t := rfl
  have hj : besselJ 2 t = omega4 t - besselJ 0 t := by
    rw [omega4_eq_besselJ_zero_add_two]
    ring
  unfold dualProfile TruthMines.Core.Geometry.TorusSpectralDual.radialDualProfile
  rw [hcuts, hj, omega10_eq_sphericalOmega, omega8_eq_sphericalOmega, omega6_eq_sphericalOmega,
    omega4_eq_sphericalOmega, besselJ_zero_eq_sphericalOmega]
  norm_num [rungs, List.sum_cons]
  ring

/-- **Master Spectral Dual Volume Bound for Compact Unit-Distance-Avoiding Sets in `ℝ¹⁰`**. -/
theorem compact_volume_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c10 c8 c6 c4 cJ2 : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c10 c8 c6 c4 cJ2 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c10 c8 c6 c4 cJ2 cuts t)
    {L : ℝ} (hL : 0 < L) {K : Set Space10}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L) (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ B * (L + 2) ^ 10 :=
  compact_volume_le_of_sphericalLadder (by decide : 2 ≤ 10) hB
    (rungs c10 c8 c6 c4 cJ2) (rungs_valid c10 c8 c6 c4 cJ2) cuts
    (by simpa only [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa only [dualProfile_eq_radialDualProfile] using h_pos t ht)
    hL hK_comp hK_cube hK_avoid

/-- **Measurable Set Upper Density Bound in `ℝ¹⁰` from a Certified Dual Profile**. -/
theorem upperCubeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c10 c8 c6 c4 cJ2 : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c10 c8 c6 c4 cJ2 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c10 c8 c6 c4 cJ2 cuts t)
    {A : Set Space10} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  upperCubeDensity_le_of_sphericalLadder (by decide : 2 ≤ 10) hB
    (rungs c10 c8 c6 c4 cJ2) (rungs_valid c10 c8 c6 c4 cJ2) cuts
    (by simpa only [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa only [dualProfile_eq_radialDualProfile] using h_pos t ht)
    hA_meas hA_avoid

/-- **Supreme 10D Unit-Distance-Avoiding Density Bound (`m₁(ℝ¹⁰) ≤ B`) from a Certified Dual Profile**. -/
theorem unitDistanceSupremeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c10 c8 c6 c4 cJ2 : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c10 c8 c6 c4 cJ2 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c10 c8 c6 c4 cJ2 cuts t) :
    unitDistanceSupremeDensity ≤ B :=
  unitDistanceSupremeDensity_le_of_sphericalLadder (by decide : 2 ≤ 10) hB
    (rungs c10 c8 c6 c4 cJ2) (rungs_valid c10 c8 c6 c4 cJ2) cuts
    (by simpa only [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa only [dualProfile_eq_radialDualProfile] using h_pos t ht)

end

end TruthMines.UnitDistanceDensity10D
