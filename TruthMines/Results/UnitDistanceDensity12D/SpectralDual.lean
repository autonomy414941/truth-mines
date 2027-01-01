module

public import TruthMines.Core.Geometry.SphericalRotationalAverage
public import TruthMines.Core.Geometry.TorusSpectralDual
public import TruthMines.Core.Geometry.EuclideanPeriodization
public import TruthMines.Results.UnitDistanceDensity12D.RotationalAverage

/-!
# Torus Parseval Identity, Five-Rung Radial-Derivative Ladder, and Spectral Dual Synthesis in `ℝ¹²`

Instantiates `TruthMines.Core.Geometry.TorusSpectralDual` at `d = 12` with the `O(12)`-invariant planar frame
`(rotDomain, rot2D, omega12)` and the five-rung even-dimensional spherical Bessel ladder
`omega12 → omega10 → omega8 → omega6 → omega4 → besselJ 2`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity12D

open TruthMines.Core.Geometry.EuclideanPeriodization (torusProj)
open TruthMines.UnitDistanceDensity10D
  (omega6 omega8 omega4_eq_sphericalOmega besselJ_zero_eq_sphericalOmega
   omega6_eq_sphericalOmega omega8_eq_sphericalOmega omega10 omega10_eq_sphericalOmega)

noncomputable section

open scoped ComplexConjugate ENNReal TruthMines.Core.Geometry.EuclideanPeriodization
open MeasureTheory Set Filter Topology
open TruthMines.UnitDistanceDensity4D
open TruthMines.Core.Geometry.SphericalRotationalAverage

/-- Spatial frequency vector `ξ(L, n) = (2π / (L + 2)) * n ∈ ℝ¹²`. -/
abbrev freqVec (L : ℝ) (n : Fin 12 → ℤ) : Space12 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec L n

theorem freqVec_zero (L : ℝ) : freqVec L 0 = 0 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec_zero L

theorem freqVec_ne_zero {L : ℝ} (hL : 0 < L) {n : Fin 12 → ℤ} (hn : n ≠ 0) :
    freqVec L n ≠ 0 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec_ne_zero hL hn

theorem norm_freqVec_pos {L : ℝ} (hL : 0 < L) {n : Fin 12 → ℤ} (hn : n ≠ 0) :
    0 < ‖freqVec L n‖ :=
  TruthMines.Core.Geometry.TorusSpectralDual.norm_freqVec_pos hL hn

theorem torus_autocorrelation_hasSum (L : ℝ) {S : Set (UnitAddTorus (Fin 12))}
    (hS : MeasurableSet S) (h : Space12) :
    HasSum
      (fun n : Fin 12 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
          Real.cos (inner ℝ (freqVec L n) h))
      (∫ u : UnitAddTorus (Fin 12),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • h))) :=
  TruthMines.Core.Geometry.TorusSpectralDual.torus_autocorrelation_hasSum L hS h

theorem hasSum_sq_mFourierCoeff_indicator {S : Set (UnitAddTorus (Fin 12))} (hS : MeasurableSet S) :
    HasSum
      (fun n : Fin 12 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2)
      (∫ u : UnitAddTorus (Fin 12), S.indicator (fun _ => (1 : ℝ)) u) :=
  TruthMines.Core.Geometry.TorusSpectralDual.hasSum_sq_mFourierCoeff_indicator hS

/-- `O(12)`-invariant planar rotation frame equipping `Space12` with radial kernel `omega12`. -/
abbrev rotFrame12D :
    TruthMines.Core.Geometry.TorusSpectralDual.PlanarRotationFrame 12 (Space12 × Space12) where
  domain := rotDomain
  rot2D := rot2D
  kernel := omega12
  measurableSet_domain := measurableSet_rotDomain
  volume_domain_lt_top := volume_rotDomain_lt_top
  volume_domain_toReal_pos := volume_rotDomain_toReal_pos
  measurable_rot2D := measurable_rot2D
  rot2D_sub p a0 a1 b0 b1 := by unfold rot2D; rw [sub_smul, sub_smul]; abel
  norm_rot2D hp x0 x1 := norm_rot2D hp x0 x1
  setIntegral_cos_inner := setIntegral_rotDomain_cos_inner
  abs_kernel_le_one := abs_omega12_le_one

abbrev PlanarHypermetricCut : Type :=
  TruthMines.Core.Geometry.TorusSpectralDual.PlanarHypermetricCut

def PlanarHypermetricCut.coeff (C : PlanarHypermetricCut) (i j : Fin C.arity) : ℝ :=
  if i = j then ((C.b i : ℝ) ^ 2 - (C.b i : ℝ)) / 2
  else ((C.b i : ℝ) * (C.b j : ℝ)) / 2

def PlanarHypermetricCut.pairDist (C : PlanarHypermetricCut) (i j : Fin C.arity) : ℝ :=
  Real.sqrt (((C.pts j).1 - (C.pts i).1) ^ 2 + ((C.pts j).2 - (C.pts i).2) ^ 2)

def PlanarHypermetricCut.response (C : PlanarHypermetricCut) (t : ℝ) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity, C.coeff i j * omega12 (C.pairDist i j * t)

/-- The 12D dual spectral profile `H(t)` combining `B`, the six bounded radial-derivative
multipliers `(c12, c10, c8, c6, c4, cJ2)` on `(omega12, omega10, omega8, omega6, omega4, besselJ 2)`,
and any list of planar integer hypermetric cuts. -/
def dualProfile (B c12 c10 c8 c6 c4 cJ2 : ℝ) (cuts : List PlanarHypermetricCut) (t : ℝ) : ℝ :=
  B + c12 * omega12 t + c10 * omega10 t + c8 * omega8 t + c6 * omega6 t +
    c4 * omega4 t + cJ2 * besselJ 2 t -
    (cuts.map fun C => C.weight * C.response t).sum

/-- The last two coefficients use `J₂ = Ω₄ - Ω₂`. Each index counts steps of size two
down from dimension 12. -/
private def rungs (c12 c10 c8 c6 c4 cJ2 : ℝ) : List (ℝ × ℕ) :=
  [(c12, 0), (c10, 1), (c8, 2), (c6, 3), (c4 + cJ2, 4), (-cJ2, 5)]

private theorem rungs_valid (c12 c10 c8 c6 c4 cJ2 : ℝ) :
    ∀ q ∈ rungs c12 c10 c8 c6 c4 cJ2, 2 * q.2 ≤ 12 - 2 := by
  norm_num [rungs]

private theorem dualProfile_eq_radialDualProfile (B c12 c10 c8 c6 c4 cJ2 : ℝ)
    (cuts : List PlanarHypermetricCut) (t : ℝ) :
    dualProfile B c12 c10 c8 c6 c4 cJ2 cuts t =
      TruthMines.Core.Geometry.TorusSpectralDual.radialDualProfile B
        ((rungs c12 c10 c8 c6 c4 cJ2).map fun q => (q.1, sphericalOmega (12 - 2 * q.2)))
        (sphericalOmega 12) cuts t := by
  have hcuts : (cuts.map fun C => C.weight * C.response t) =
      cuts.map fun C => C.weight * C.responseOf omega12 t := rfl
  have hj : besselJ 2 t = omega4 t - besselJ 0 t := by
    rw [omega4_eq_besselJ_zero_add_two]
    ring
  unfold dualProfile TruthMines.Core.Geometry.TorusSpectralDual.radialDualProfile
  rw [hcuts, hj, omega12_eq_sphericalOmega, omega10_eq_sphericalOmega, omega8_eq_sphericalOmega,
    omega6_eq_sphericalOmega, omega4_eq_sphericalOmega, besselJ_zero_eq_sphericalOmega]
  norm_num [rungs, List.sum_cons]
  ring

theorem upperCubeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c12 c10 c8 c6 c4 cJ2 : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c12 c10 c8 c6 c4 cJ2 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c12 c10 c8 c6 c4 cJ2 cuts t)
    {A : Set Space12} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  upperCubeDensity_le_of_sphericalLadder (by decide : 2 ≤ 12) hB
    (rungs c12 c10 c8 c6 c4 cJ2) (rungs_valid c12 c10 c8 c6 c4 cJ2) cuts
    (by simpa only [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa only [dualProfile_eq_radialDualProfile] using h_pos t ht)
    hA_meas hA_avoid

/-- **Supreme 12D Unit-Distance-Avoiding Density Bound (`m₁(ℝ¹²) ≤ B`) from a Certified Dual Profile**. -/
theorem unitDistanceSupremeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B)
    (c12 c10 c8 c6 c4 cJ2 : ℝ) (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c12 c10 c8 c6 c4 cJ2 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c12 c10 c8 c6 c4 cJ2 cuts t) :
    unitDistanceSupremeDensity ≤ B :=
  unitDistanceSupremeDensity_le_of_sphericalLadder (by decide : 2 ≤ 12) hB
    (rungs c12 c10 c8 c6 c4 cJ2) (rungs_valid c12 c10 c8 c6 c4 cJ2) cuts
    (by simpa only [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa only [dualProfile_eq_radialDualProfile] using h_pos t ht)

end

end TruthMines.UnitDistanceDensity12D
