module

public import TruthMines.Core.Geometry.SphericalRotationalAverage
public import TruthMines.Core.Geometry.TorusSpectralDual
public import TruthMines.Core.Geometry.EuclideanPeriodization
public import TruthMines.Results.UnitDistanceDensity20D.RotationalAverage

/-!
# Torus Parseval Identity, Nine-Rung Radial-Derivative Ladder, and Spectral Dual Synthesis in `ℝ²⁰`

Instantiates `TruthMines.Core.Geometry.TorusSpectralDual` at `d = 20` with the `O(20)`-invariant planar frame
`(rotDomain, rot2D, omega20)` and the nine-rung even-dimensional spherical Bessel ladder
`omega20 → omega18 → omega16 → omega14 → omega12 → omega10 → omega8 → omega6 → omega4 → besselJ 2`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity20D

open TruthMines.Core.Geometry.EuclideanPeriodization (torusProj)
open TruthMines.UnitDistanceDensity10D
  (omega6 omega8 omega4_eq_sphericalOmega besselJ_zero_eq_sphericalOmega
   omega6_eq_sphericalOmega omega8_eq_sphericalOmega omega10 omega10_eq_sphericalOmega)
open TruthMines.UnitDistanceDensity12D (omega12 omega12_eq_sphericalOmega)
open TruthMines.UnitDistanceDensity14D (omega14 omega14_eq_sphericalOmega)
open TruthMines.UnitDistanceDensity16D (omega16 omega16_eq_sphericalOmega)
open TruthMines.UnitDistanceDensity18D (omega18 omega18_eq_sphericalOmega)

noncomputable section

open scoped ComplexConjugate ENNReal TruthMines.Core.Geometry.EuclideanPeriodization
open MeasureTheory Set Filter Topology
open TruthMines.UnitDistanceDensity4D
open TruthMines.Core.Geometry.SphericalRotationalAverage

/-- Spatial frequency vector `ξ(L, n) = (2π / (L + 2)) * n ∈ ℝ²⁰`. -/
abbrev freqVec (L : ℝ) (n : Fin 20 → ℤ) : Space20 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec L n

theorem freqVec_zero (L : ℝ) : freqVec L 0 = 0 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec_zero L

theorem freqVec_ne_zero {L : ℝ} (hL : 0 < L) {n : Fin 20 → ℤ} (hn : n ≠ 0) :
    freqVec L n ≠ 0 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec_ne_zero hL hn

theorem norm_freqVec_pos {L : ℝ} (hL : 0 < L) {n : Fin 20 → ℤ} (hn : n ≠ 0) :
    0 < ‖freqVec L n‖ :=
  TruthMines.Core.Geometry.TorusSpectralDual.norm_freqVec_pos hL hn

theorem torus_autocorrelation_hasSum (L : ℝ) {S : Set (UnitAddTorus (Fin 20))}
    (hS : MeasurableSet S) (h : Space20) :
    HasSum
      (fun n : Fin 20 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
          Real.cos (inner ℝ (freqVec L n) h))
      (∫ u : UnitAddTorus (Fin 20),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • h))) :=
  TruthMines.Core.Geometry.TorusSpectralDual.torus_autocorrelation_hasSum L hS h

theorem hasSum_sq_mFourierCoeff_indicator {S : Set (UnitAddTorus (Fin 20))} (hS : MeasurableSet S) :
    HasSum
      (fun n : Fin 20 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2)
      (∫ u : UnitAddTorus (Fin 20), S.indicator (fun _ => (1 : ℝ)) u) :=
  TruthMines.Core.Geometry.TorusSpectralDual.hasSum_sq_mFourierCoeff_indicator hS

/-- `O(20)`-invariant planar rotation frame equipping `Space20` with radial kernel `omega20`. -/
abbrev rotFrame20D :
    TruthMines.Core.Geometry.TorusSpectralDual.PlanarRotationFrame 20 (Space20 × Space20) where
  domain := rotDomain
  rot2D := rot2D
  kernel := omega20
  measurableSet_domain := measurableSet_rotDomain
  volume_domain_lt_top := volume_rotDomain_lt_top
  volume_domain_toReal_pos := volume_rotDomain_toReal_pos
  measurable_rot2D := measurable_rot2D
  rot2D_sub p a0 a1 b0 b1 := by unfold rot2D; rw [sub_smul, sub_smul]; abel
  norm_rot2D hp x0 x1 := norm_rot2D hp x0 x1
  setIntegral_cos_inner := setIntegral_rotDomain_cos_inner
  abs_kernel_le_one := abs_omega20_le_one

abbrev PlanarHypermetricCut : Type :=
  TruthMines.Core.Geometry.TorusSpectralDual.PlanarHypermetricCut

def PlanarHypermetricCut.coeff (C : PlanarHypermetricCut) (i j : Fin C.arity) : ℝ :=
  if i = j then ((C.b i : ℝ) ^ 2 - (C.b i : ℝ)) / 2
  else ((C.b i : ℝ) * (C.b j : ℝ)) / 2

def PlanarHypermetricCut.pairDist (C : PlanarHypermetricCut) (i j : Fin C.arity) : ℝ :=
  Real.sqrt (((C.pts j).1 - (C.pts i).1) ^ 2 + ((C.pts j).2 - (C.pts i).2) ^ 2)

def PlanarHypermetricCut.response (C : PlanarHypermetricCut) (t : ℝ) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity, C.coeff i j * omega20 (C.pairDist i j * t)

/-- The 20D dual spectral profile `H(t)` combining `B`, the ten bounded radial-derivative
multipliers `(c20, c18, c16, c14, c12, c10, c8, c6, c4, cJ2)` on
`(omega20, omega18, omega16, omega14, omega12, omega10, omega8, omega6, omega4, besselJ 2)`,
and any list of planar integer hypermetric cuts. -/
def dualProfile (B c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 : ℝ) (cuts : List PlanarHypermetricCut) (t : ℝ) : ℝ :=
  B + c20 * omega20 t + c18 * omega18 t + c16 * omega16 t + c14 * omega14 t + c12 * omega12 t +
    c10 * omega10 t + c8 * omega8 t + c6 * omega6 t + c4 * omega4 t + cJ2 * besselJ 2 t -
    (cuts.map fun C => C.weight * C.response t).sum

/-- The last two coefficients use `J₂ = Ω₄ - Ω₂`. Each index counts steps of size two
down from dimension 20. -/
private def rungs (c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 : ℝ) : List (ℝ × ℕ) :=
  [(c20, 0), (c18, 1), (c16, 2), (c14, 3), (c12, 4), (c10, 5),
   (c8, 6), (c6, 7), (c4 + cJ2, 8), (-cJ2, 9)]

private theorem rungs_valid (c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 : ℝ) :
    ∀ q ∈ rungs c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2, 2 * q.2 ≤ 20 - 2 := by
  norm_num [rungs]

private theorem dualProfile_eq_radialDualProfile (B c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 : ℝ)
    (cuts : List PlanarHypermetricCut) (t : ℝ) :
    dualProfile B c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 cuts t =
      TruthMines.Core.Geometry.TorusSpectralDual.radialDualProfile B
        ((rungs c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2).map fun q => (q.1, sphericalOmega (20 - 2 * q.2)))
        (sphericalOmega 20) cuts t := by
  have hcuts : (cuts.map fun C => C.weight * C.response t) =
      cuts.map fun C => C.weight * C.responseOf omega20 t := rfl
  have hj : besselJ 2 t = omega4 t - besselJ 0 t := by
    rw [omega4_eq_besselJ_zero_add_two]
    ring
  unfold dualProfile TruthMines.Core.Geometry.TorusSpectralDual.radialDualProfile
  rw [hcuts, hj, omega20_eq_sphericalOmega, omega18_eq_sphericalOmega, omega16_eq_sphericalOmega,
    omega14_eq_sphericalOmega, omega12_eq_sphericalOmega, omega10_eq_sphericalOmega,
    omega8_eq_sphericalOmega, omega6_eq_sphericalOmega, omega4_eq_sphericalOmega,
    besselJ_zero_eq_sphericalOmega]
  norm_num [rungs, List.sum_cons]
  ring

theorem upperCubeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B)
    (c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 : ℝ) (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 cuts t)
    {A : Set Space20} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  upperCubeDensity_le_of_sphericalLadder (by decide : 2 ≤ 20) hB
    (rungs c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2) (rungs_valid c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2) cuts
    (by simpa only [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa only [dualProfile_eq_radialDualProfile] using h_pos t ht)
    hA_meas hA_avoid

/-- **Supreme 20D Unit-Distance-Avoiding Density Bound (`m₁(ℝ²⁰) ≤ B`) from a Certified Dual Profile**. -/
theorem unitDistanceSupremeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B)
    (c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 : ℝ) (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 cuts t) :
    unitDistanceSupremeDensity ≤ B :=
  unitDistanceSupremeDensity_le_of_sphericalLadder (by decide : 2 ≤ 20) hB
    (rungs c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2) (rungs_valid c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2) cuts
    (by simpa only [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa only [dualProfile_eq_radialDualProfile] using h_pos t ht)

end

end TruthMines.UnitDistanceDensity20D
