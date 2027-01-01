module

public import TruthMines.Core.Geometry.TorusSpectralDual
public import TruthMines.Core.Geometry.EuclideanPeriodization
public import TruthMines.Results.UnitDistanceDensity8D.RotationalAverage

/-!
# Torus Parseval Identity, Radial-Derivative Ladder, and Hypermetric Dual Synthesis in `ℝ⁸`

This module instantiates the dimension-generic spectral dual framework in
`TruthMines.Core.Geometry.TorusSpectralDual` at `d = 8` with the `O(8)`-invariant planar frame
`(rotDomain, rot2D, omega8)` and the even-dimensional spherical Bessel ladder
`omega8 → omega6 → omega4`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity8D

open TruthMines.Core.Geometry.EuclideanPeriodization (torusProj)
open TruthMines.Core.Analysis.BesselKernels

noncomputable section

open scoped ComplexConjugate ENNReal TruthMines.Core.Geometry.EuclideanPeriodization
open MeasureTheory Set Filter Topology
open TruthMines.Core.Analysis.BesselEnvelopes

/-- Spatial frequency vector `ξ(L, n) = (2π / (L + 2)) * n ∈ ℝ⁸` associated to the torus Fourier
mode `n : Fin 8 → ℤ` at period `L + 2`. -/
abbrev freqVec (L : ℝ) (n : Fin 8 → ℤ) : Space8 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec L n

theorem freqVec_zero (L : ℝ) : freqVec L 0 = 0 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec_zero L

theorem freqVec_ne_zero {L : ℝ} (hL : 0 < L) {n : Fin 8 → ℤ} (hn : n ≠ 0) :
    freqVec L n ≠ 0 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec_ne_zero hL hn

theorem norm_freqVec_pos {L : ℝ} (hL : 0 < L) {n : Fin 8 → ℤ} (hn : n ≠ 0) :
    0 < ‖freqVec L n‖ :=
  TruthMines.Core.Geometry.TorusSpectralDual.norm_freqVec_pos hL hn

/-- **Torus Parseval Autocorrelation Formula on `(ℝ / ℤ)⁸`**. -/
theorem torus_autocorrelation_hasSum (L : ℝ) {S : Set (UnitAddTorus (Fin 8))}
    (hS : MeasurableSet S) (h : Space8) :
    HasSum
      (fun n : Fin 8 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
          Real.cos (inner ℝ (freqVec L n) h))
      (∫ u : UnitAddTorus (Fin 8),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • h))) :=
  TruthMines.Core.Geometry.TorusSpectralDual.torus_autocorrelation_hasSum L hS h

theorem hasSum_sq_mFourierCoeff_indicator {S : Set (UnitAddTorus (Fin 8))} (hS : MeasurableSet S) :
    HasSum
      (fun n : Fin 8 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2)
      (∫ u : UnitAddTorus (Fin 8), S.indicator (fun _ => (1 : ℝ)) u) :=
  TruthMines.Core.Geometry.TorusSpectralDual.hasSum_sq_mFourierCoeff_indicator hS

/-- `O(8)`-invariant planar rotation frame equipping `Space8` with radial kernel `omega8`. -/
abbrev rotFrame8D :
    TruthMines.Core.Geometry.TorusSpectralDual.PlanarRotationFrame 8 (Space8 × Space8) where
  domain := rotDomain
  rot2D := rot2D
  kernel := omega8
  measurableSet_domain := measurableSet_rotDomain
  volume_domain_lt_top := volume_rotDomain_lt_top
  volume_domain_toReal_pos := volume_rotDomain_toReal_pos
  measurable_rot2D := measurable_rot2D
  rot2D_sub p a0 a1 b0 b1 := by unfold rot2D; rw [sub_smul, sub_smul]; abel
  norm_rot2D hp x0 x1 := norm_rot2D hp x0 x1
  setIntegral_cos_inner := setIntegral_rotDomain_cos_inner
  abs_kernel_le_one := abs_omega8_le_one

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

/-- Radial spectral response `∑_{i, j} Q_{i, j} * omega8 (pairDist i j * t)` at frequency `t`. -/
def PlanarHypermetricCut.response (C : PlanarHypermetricCut) (t : ℝ) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity, C.coeff i j * omega8 (C.pairDist i j * t)

/-- The 8D dual spectral profile `H(t)` combining the objective constant `B`, the three bounded
radial-derivative multipliers `(c8, c6, c4)` on `(omega8, omega6, omega4)`, and any list of
planar integer hypermetric cuts. -/
def dualProfile (B c8 c6 c4 : ℝ) (cuts : List PlanarHypermetricCut) (t : ℝ) : ℝ :=
  B + c8 * omega8 t + c6 * omega6 t + c4 * omega4 t -
    (cuts.map fun C => C.weight * C.response t).sum

abbrev radialTerms8D (c8 c6 c4 : ℝ) : List (ℝ × (ℝ → ℝ)) :=
  [(c8, omega8), (c6, omega6), (c4, omega4)]

private theorem dualProfile_eq_radialDualProfile (B c8 c6 c4 : ℝ)
    (cuts : List PlanarHypermetricCut) (t : ℝ) :
    dualProfile B c8 c6 c4 cuts t =
      TruthMines.Core.Geometry.TorusSpectralDual.radialDualProfile
        B (radialTerms8D c8 c6 c4) omega8 cuts t := by
  unfold dualProfile TruthMines.Core.Geometry.TorusSpectralDual.radialDualProfile radialTerms8D
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hcuts : (cuts.map fun C => C.weight * C.response t) =
      cuts.map fun C => C.weight * C.responseOf omega8 t := rfl
  rw [hcuts]
  ring

private theorem radialTerms8D_bdd (c8 c6 c4 : ℝ) :
    ∀ p ∈ radialTerms8D c8 c6 c4, ∀ x, |p.2 x| ≤ 1 := by
  intro p hp x
  simp only [radialTerms8D, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact abs_omega8_le_one x
  · exact abs_omega6_le_one x
  · exact abs_omega4_le_one x

private theorem radialLadder8D_vanish (c8 c6 c4 : ℝ)
    {w_n t_n : (Fin 8 → ℤ) → ℝ} {η : ℝ}
    (hw_nn : ∀ n, 0 ≤ w_n n) (hw_sum : Summable w_n)
    (_hη_pos : 0 < η) (hη_lt : η < 1 / 2)
    (h_om8_band : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : Fin 8 → ℤ, w_n n * omega8 (ρ * t_n n)) = 0) :
    ∀ p ∈ radialTerms8D c8 c6 c4, (∑' n : Fin 8 → ℤ, w_n n * p.2 (t_n n)) = 0 := by
  have h_om6_band := TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (6 : ℝ) ≠ 0)
    abs_omega8_le_one abs_omega6_le_one continuous_omega8 continuous_omega6
    (fun t _ hne => hasDerivAt_omega8_scale t hne) hη_lt h_om8_band
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 - η) (1 + η) := ⟨by linarith, by linarith⟩
  have h_om6_zero : (∑' n : Fin 8 → ℤ, w_n n * omega6 (t_n n)) = 0 := by
    simpa using h_om6_band 1 h1_mem
  have h_om4_zero : (∑' n : Fin 8 → ℤ, w_n n * omega4 (t_n n)) = 0 := by
    have h := TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer
      hw_nn hw_sum t_n (by norm_num : (4 : ℝ) ≠ 0)
      abs_omega6_le_one abs_omega4_le_one continuous_omega6 continuous_omega4
      (fun t _ hne => hasDerivAt_omega6_scale t hne)
      hη_lt h_om6_band h1_mem
    simpa using h
  intro p hp
  simp only [radialTerms8D, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · simpa using h_om8_band 1 h1_mem
  · exact h_om6_zero
  · exact h_om4_zero

/-- **Master Spectral Dual Volume Bound for Compact Unit-Distance-Avoiding Sets in `ℝ⁸`**. -/
theorem compact_volume_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c8 c6 c4 : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c8 c6 c4 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c8 c6 c4 cuts t)
    {L : ℝ} (hL : 0 < L) {K : Set Space8}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L) (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ B * (L + 2) ^ 8 :=
  TruthMines.Core.Geometry.TorusSpectralDual.compact_volume_le_of_radialDual
    rotFrame8D hB (radialTerms8D c8 c6 c4)
    (radialTerms8D_bdd c8 c6 c4)
    (radialLadder8D_vanish c8 c6 c4)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)
    hL hK_comp hK_cube hK_avoid

/-- **Measurable Set Upper Density Bound in `ℝ⁸` from a Certified Dual Profile**. -/
theorem upperCubeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c8 c6 c4 : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c8 c6 c4 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c8 c6 c4 cuts t)
    {A : Set Space8} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  TruthMines.Core.Geometry.TorusSpectralDual.upperCubeDensity_le_of_radialDual
    rotFrame8D hB (radialTerms8D c8 c6 c4)
    (radialTerms8D_bdd c8 c6 c4)
    (radialLadder8D_vanish c8 c6 c4)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)
    hA_meas hA_avoid

/-- **Supreme 8D Unit-Distance-Avoiding Density Bound (`m₁(ℝ⁸) ≤ B`) from a Certified Dual Profile**. -/
theorem unitDistanceSupremeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c8 c6 c4 : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c8 c6 c4 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c8 c6 c4 cuts t) :
    unitDistanceSupremeDensity ≤ B :=
  TruthMines.Core.Geometry.TorusSpectralDual.unitDistanceSupremeDensity_le_of_radialDual
    rotFrame8D hB (radialTerms8D c8 c6 c4)
    (radialTerms8D_bdd c8 c6 c4)
    (radialLadder8D_vanish c8 c6 c4)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)

end

end TruthMines.Results.UnitDistanceDensity8D
