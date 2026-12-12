import TruthMines.Core.TorusSpectralDual
import TruthMines.UnitDistanceDensity10D.Periodization
import TruthMines.UnitDistanceDensity10D.RotationalAverage

/-!
# Torus Parseval Identity, Four-Rung Radial-Derivative Ladder, and Spectral Dual Synthesis in `ℝ¹⁰`

This module instantiates the dimension-generic spectral dual framework in
`TruthMines.Core.TorusSpectralDual` at `d = 10` with the `O(10)`-invariant planar frame
`(rotDomain, rot2D, omega10)` and the even-dimensional spherical Bessel ladder
`omega10 → omega8 → omega6 → omega4 → besselJ 2` (via `besselJ 2 = omega4 - besselJ 0`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity10D

noncomputable section

open scoped ComplexConjugate ENNReal TruthMines.Core.EuclideanPeriodization
open MeasureTheory Set Filter Topology
open TruthMines.UnitDistanceDensity4D

/-- Spatial frequency vector `ξ(L, n) = (2π / (L + 2)) * n ∈ ℝ¹⁰` associated to the torus Fourier
mode `n : Fin 10 → ℤ` at period `L + 2`. -/
abbrev freqVec (L : ℝ) (n : Fin 10 → ℤ) : Space10 :=
  TruthMines.Core.TorusSpectralDual.freqVec L n

theorem freqVec_zero (L : ℝ) : freqVec L 0 = 0 :=
  TruthMines.Core.TorusSpectralDual.freqVec_zero L

theorem freqVec_ne_zero {L : ℝ} (hL : 0 < L) {n : Fin 10 → ℤ} (hn : n ≠ 0) :
    freqVec L n ≠ 0 :=
  TruthMines.Core.TorusSpectralDual.freqVec_ne_zero hL hn

theorem norm_freqVec_pos {L : ℝ} (hL : 0 < L) {n : Fin 10 → ℤ} (hn : n ≠ 0) :
    0 < ‖freqVec L n‖ :=
  TruthMines.Core.TorusSpectralDual.norm_freqVec_pos hL hn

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
  TruthMines.Core.TorusSpectralDual.torus_autocorrelation_hasSum L hS h

theorem hasSum_sq_mFourierCoeff_indicator {S : Set (UnitAddTorus (Fin 10))} (hS : MeasurableSet S) :
    HasSum
      (fun n : Fin 10 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2)
      (∫ u : UnitAddTorus (Fin 10), S.indicator (fun _ => (1 : ℝ)) u) :=
  TruthMines.Core.TorusSpectralDual.hasSum_sq_mFourierCoeff_indicator hS

/-- `O(10)`-invariant planar rotation frame equipping `Space10` with radial kernel `omega10`. -/
abbrev rotFrame10D :
    TruthMines.Core.TorusSpectralDual.PlanarRotationFrame 10 (Space10 × Space10) where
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

/-- Planar integer hypermetric cut type imported from `TruthMines.Core.TorusSpectralDual`. -/
abbrev PlanarHypermetricCut : Type :=
  TruthMines.Core.TorusSpectralDual.PlanarHypermetricCut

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

private abbrev radialTerms10D (c10 c8 c6 c4 cJ2 : ℝ) : List (ℝ × (ℝ → ℝ)) :=
  [(c10, omega10), (c8, omega8), (c6, omega6), (c4, omega4), (cJ2, besselJ 2)]

private theorem dualProfile_eq_radialDualProfile (B c10 c8 c6 c4 cJ2 : ℝ)
    (cuts : List PlanarHypermetricCut) (t : ℝ) :
    dualProfile B c10 c8 c6 c4 cJ2 cuts t =
      TruthMines.Core.TorusSpectralDual.radialDualProfile
        B (radialTerms10D c10 c8 c6 c4 cJ2) omega10 cuts t := by
  unfold dualProfile TruthMines.Core.TorusSpectralDual.radialDualProfile radialTerms10D
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hcuts : (cuts.map fun C => C.weight * C.response t) =
      cuts.map fun C => C.weight * C.responseOf omega10 t := rfl
  rw [hcuts]
  ring

private theorem radialTerms10D_bdd (c10 c8 c6 c4 cJ2 : ℝ) :
    ∀ p ∈ radialTerms10D c10 c8 c6 c4 cJ2, ∀ x, |p.2 x| ≤ 1 := by
  intro p hp x
  simp only [radialTerms10D, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact abs_omega10_le_one x
  · exact abs_omega8_le_one x
  · exact abs_omega6_le_one x
  · exact abs_omega4_le_one x
  · exact abs_besselJ_le_one 2 x

private theorem radialLadder10D_vanish (c10 c8 c6 c4 cJ2 : ℝ)
    {w_n t_n : (Fin 10 → ℤ) → ℝ} {η : ℝ}
    (hw_nn : ∀ n, 0 ≤ w_n n) (hw_sum : Summable w_n)
    (_hη_pos : 0 < η) (hη_lt : η < 1 / 2)
    (h_om10_band : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : Fin 10 → ℤ, w_n n * omega10 (ρ * t_n n)) = 0) :
    ∀ p ∈ radialTerms10D c10 c8 c6 c4 cJ2, (∑' n : Fin 10 → ℤ, w_n n * p.2 (t_n n)) = 0 := by
  have h_om8_band := TruthMines.Core.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (8 : ℝ) ≠ 0)
    abs_omega10_le_one abs_omega8_le_one continuous_omega10 continuous_omega8
    (fun t _ hne => hasDerivAt_omega10_scale t hne) hη_lt h_om10_band
  have h_om6_band := TruthMines.Core.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (6 : ℝ) ≠ 0)
    abs_omega8_le_one abs_omega6_le_one continuous_omega8 continuous_omega6
    (fun t _ hne => hasDerivAt_omega8_scale t hne) hη_lt h_om8_band
  have h_om4_band := TruthMines.Core.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (4 : ℝ) ≠ 0)
    abs_omega6_le_one abs_omega4_le_one continuous_omega6 continuous_omega4
    (fun t _ hne => hasDerivAt_omega6_scale t hne) hη_lt h_om6_band
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 - η) (1 + η) := ⟨by linarith, by linarith⟩
  have h_om4_zero : (∑' n : Fin 10 → ℤ, w_n n * omega4 (t_n n)) = 0 := by
    simpa using h_om4_band 1 h1_mem
  have h_j0_zero : (∑' n : Fin 10 → ℤ, w_n n * besselJ 0 (t_n n)) = 0 := by
    have h := TruthMines.Core.TorusSpectralDual.tsum_scale_deriv_transfer
      hw_nn hw_sum t_n (by norm_num : (2 : ℝ) ≠ 0)
      abs_omega4_le_one (abs_besselJ_le_one 0) continuous_omega4 (continuous_besselJ 0)
      (fun t _ hne => hasDerivAt_omega4_scale_besselJ0 t hne)
      hη_lt h_om4_band h1_mem
    simpa using h
  intro p hp
  simp only [radialTerms10D, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · simpa using h_om10_band 1 h1_mem
  · simpa using h_om8_band 1 h1_mem
  · simpa using h_om6_band 1 h1_mem
  · exact h_om4_zero
  · have hsum_om4 : Summable (fun n : Fin 10 → ℤ => w_n n * omega4 (t_n n)) := by
      refine Summable.of_norm_bounded hw_sum fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
      exact mul_le_of_le_one_right (hw_nn n) (abs_omega4_le_one _)
    have hsum_j0 : Summable (fun n : Fin 10 → ℤ => w_n n * besselJ 0 (t_n n)) := by
      refine Summable.of_norm_bounded hw_sum fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
      exact mul_le_of_le_one_right (hw_nn n) (abs_besselJ_le_one 0 _)
    have hfn : (fun n : Fin 10 → ℤ => w_n n * besselJ 2 (t_n n)) =
        fun n => w_n n * omega4 (t_n n) - w_n n * besselJ 0 (t_n n) := by
      ext n
      have h := omega4_eq_besselJ_zero_add_two (t_n n)
      linarith [congr_arg (fun z => w_n n * z) h]
    rw [hfn, Summable.tsum_sub hsum_om4 hsum_j0, h_om4_zero, h_j0_zero, sub_zero]

/-- **Master Spectral Dual Volume Bound for Compact Unit-Distance-Avoiding Sets in `ℝ¹⁰`**. -/
theorem compact_volume_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c10 c8 c6 c4 cJ2 : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c10 c8 c6 c4 cJ2 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c10 c8 c6 c4 cJ2 cuts t)
    {L : ℝ} (hL : 0 < L) {K : Set Space10}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L) (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ B * (L + 2) ^ 10 :=
  TruthMines.Core.TorusSpectralDual.compact_volume_le_of_radialDual
    rotFrame10D hB (radialTerms10D c10 c8 c6 c4 cJ2)
    (radialTerms10D_bdd c10 c8 c6 c4 cJ2)
    (radialLadder10D_vanish c10 c8 c6 c4 cJ2)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)
    hL hK_comp hK_cube hK_avoid

/-- **Measurable Set Upper Density Bound in `ℝ¹⁰` from a Certified Dual Profile**. -/
theorem upperCubeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c10 c8 c6 c4 cJ2 : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c10 c8 c6 c4 cJ2 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c10 c8 c6 c4 cJ2 cuts t)
    {A : Set Space10} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  TruthMines.Core.TorusSpectralDual.upperCubeDensity_le_of_radialDual
    rotFrame10D hB (radialTerms10D c10 c8 c6 c4 cJ2)
    (radialTerms10D_bdd c10 c8 c6 c4 cJ2)
    (radialLadder10D_vanish c10 c8 c6 c4 cJ2)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)
    hA_meas hA_avoid

/-- **Supreme 10D Unit-Distance-Avoiding Density Bound (`m₁(ℝ¹⁰) ≤ B`) from a Certified Dual Profile**. -/
theorem unitDistanceSupremeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c10 c8 c6 c4 cJ2 : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c10 c8 c6 c4 cJ2 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c10 c8 c6 c4 cJ2 cuts t) :
    unitDistanceSupremeDensity ≤ B :=
  TruthMines.Core.TorusSpectralDual.unitDistanceSupremeDensity_le_of_radialDual
    rotFrame10D hB (radialTerms10D c10 c8 c6 c4 cJ2)
    (radialTerms10D_bdd c10 c8 c6 c4 cJ2)
    (radialLadder10D_vanish c10 c8 c6 c4 cJ2)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)

end

end TruthMines.UnitDistanceDensity10D
