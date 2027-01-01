module

public import TruthMines.Core.Geometry.TorusSpectralDual
public import TruthMines.Core.Geometry.EuclideanPeriodization
public import TruthMines.Results.UnitDistanceDensity6D.RotationalAverage

/-!
# Torus Parseval Identity, Two-Rung Radial-Derivative Ladder, and Spectral Dual Synthesis in `ℝ⁶`

This module instantiates the dimension-generic spectral dual framework in
`TruthMines.Core.Geometry.TorusSpectralDual` at `d = 6` with the `O(6)`-invariant planar frame
`(rotDomain, rot2D, omega6)` and the even-dimensional spherical Bessel ladder
`omega6 → omega4 → besselJ 2` (via `besselJ 2 = omega4 - besselJ 0`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity6D

open TruthMines.Core.Geometry.EuclideanPeriodization (torusProj)

noncomputable section

open scoped ComplexConjugate ENNReal TruthMines.Core.Geometry.EuclideanPeriodization
open MeasureTheory Set Filter Topology
open TruthMines.UnitDistanceDensity4D

/-- Spatial frequency vector `ξ(L, n) = (2π / (L + 2)) * n ∈ ℝ⁶` associated to the torus Fourier
mode `n : Fin 6 → ℤ` at period `L + 2`. -/
abbrev freqVec (L : ℝ) (n : Fin 6 → ℤ) : Space6 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec L n

theorem freqVec_zero (L : ℝ) : freqVec L 0 = 0 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec_zero L

theorem freqVec_ne_zero {L : ℝ} (hL : 0 < L) {n : Fin 6 → ℤ} (hn : n ≠ 0) :
    freqVec L n ≠ 0 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec_ne_zero hL hn

theorem norm_freqVec_pos {L : ℝ} (hL : 0 < L) {n : Fin 6 → ℤ} (hn : n ≠ 0) :
    0 < ‖freqVec L n‖ :=
  TruthMines.Core.Geometry.TorusSpectralDual.norm_freqVec_pos hL hn

/-- **Torus Parseval Autocorrelation Formula on `(ℝ / ℤ)⁶`**. -/
theorem torus_autocorrelation_hasSum (L : ℝ) {S : Set (UnitAddTorus (Fin 6))}
    (hS : MeasurableSet S) (h : Space6) :
    HasSum
      (fun n : Fin 6 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
          Real.cos (inner ℝ (freqVec L n) h))
      (∫ u : UnitAddTorus (Fin 6),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • h))) :=
  TruthMines.Core.Geometry.TorusSpectralDual.torus_autocorrelation_hasSum L hS h

theorem hasSum_sq_mFourierCoeff_indicator {S : Set (UnitAddTorus (Fin 6))} (hS : MeasurableSet S) :
    HasSum
      (fun n : Fin 6 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2)
      (∫ u : UnitAddTorus (Fin 6), S.indicator (fun _ => (1 : ℝ)) u) :=
  TruthMines.Core.Geometry.TorusSpectralDual.hasSum_sq_mFourierCoeff_indicator hS

/-- `O(6)`-invariant planar rotation frame equipping `Space6` with radial kernel `omega6`. -/
abbrev rotFrame6D :
    TruthMines.Core.Geometry.TorusSpectralDual.PlanarRotationFrame 6 (Space6 × Space6) where
  domain := rotDomain
  rot2D := rot2D
  kernel := omega6
  measurableSet_domain := measurableSet_rotDomain
  volume_domain_lt_top := volume_rotDomain_lt_top
  volume_domain_toReal_pos := volume_rotDomain_toReal_pos
  measurable_rot2D := measurable_rot2D
  rot2D_sub p a0 a1 b0 b1 := by unfold rot2D; rw [sub_smul, sub_smul]; abel
  norm_rot2D hp x0 x1 := norm_rot2D hp x0 x1
  setIntegral_cos_inner := setIntegral_rotDomain_cos_inner
  abs_kernel_le_one := abs_omega6_le_one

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

/-- Radial spectral response `∑_{i, j} Q_{i, j} * omega6 (pairDist i j * t)` at frequency `t`. -/
def PlanarHypermetricCut.response (C : PlanarHypermetricCut) (t : ℝ) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity, C.coeff i j * omega6 (C.pairDist i j * t)

/-- The 6D dual spectral profile `H(t)` combining the objective constant `B`, the three bounded
radial-derivative multipliers `(c6, c4, cJ2)` on `(omega6, omega4, besselJ 2)`, and any list of
planar integer hypermetric cuts. -/
def dualProfile (B c6 c4 cJ2 : ℝ) (cuts : List PlanarHypermetricCut) (t : ℝ) : ℝ :=
  B + c6 * omega6 t + c4 * omega4 t + cJ2 * besselJ 2 t -
    (cuts.map fun C => C.weight * C.response t).sum

private abbrev radialTerms6D (c6 c4 cJ2 : ℝ) : List (ℝ × (ℝ → ℝ)) :=
  [(c6, omega6), (c4, omega4), (cJ2, besselJ 2)]

private theorem dualProfile_eq_radialDualProfile (B c6 c4 cJ2 : ℝ)
    (cuts : List PlanarHypermetricCut) (t : ℝ) :
    dualProfile B c6 c4 cJ2 cuts t =
      TruthMines.Core.Geometry.TorusSpectralDual.radialDualProfile
        B (radialTerms6D c6 c4 cJ2) omega6 cuts t := by
  unfold dualProfile TruthMines.Core.Geometry.TorusSpectralDual.radialDualProfile radialTerms6D
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hcuts : (cuts.map fun C => C.weight * C.response t) =
      cuts.map fun C => C.weight * C.responseOf omega6 t := rfl
  rw [hcuts]
  ring

private theorem radialTerms6D_bdd (c6 c4 cJ2 : ℝ) :
    ∀ p ∈ radialTerms6D c6 c4 cJ2, ∀ x, |p.2 x| ≤ 1 := by
  intro p hp x
  simp only [radialTerms6D, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact abs_omega6_le_one x
  · exact abs_omega4_le_one x
  · exact abs_besselJ_le_one 2 x

private theorem radialLadder6D_vanish (c6 c4 cJ2 : ℝ)
    {w_n t_n : (Fin 6 → ℤ) → ℝ} {η : ℝ}
    (hw_nn : ∀ n, 0 ≤ w_n n) (hw_sum : Summable w_n)
    (_hη_pos : 0 < η) (hη_lt : η < 1 / 2)
    (h_om6_band : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : Fin 6 → ℤ, w_n n * omega6 (ρ * t_n n)) = 0) :
    ∀ p ∈ radialTerms6D c6 c4 cJ2, (∑' n : Fin 6 → ℤ, w_n n * p.2 (t_n n)) = 0 := by
  have h_om4_band := TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (4 : ℝ) ≠ 0)
    abs_omega6_le_one abs_omega4_le_one continuous_omega6 continuous_omega4
    (fun t _ hne => hasDerivAt_omega6_scale t hne) hη_lt h_om6_band
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 - η) (1 + η) := ⟨by linarith, by linarith⟩
  have h_om4_zero : (∑' n : Fin 6 → ℤ, w_n n * omega4 (t_n n)) = 0 := by
    simpa using h_om4_band 1 h1_mem
  have h_j0_zero : (∑' n : Fin 6 → ℤ, w_n n * besselJ 0 (t_n n)) = 0 := by
    have h := TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer
      hw_nn hw_sum t_n (by norm_num : (2 : ℝ) ≠ 0)
      abs_omega4_le_one (abs_besselJ_le_one 0) continuous_omega4 (continuous_besselJ 0)
      (fun t _ hne => hasDerivAt_omega4_scale_besselJ0 t hne)
      hη_lt h_om4_band h1_mem
    simpa using h
  intro p hp
  simp only [radialTerms6D, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · simpa using h_om6_band 1 h1_mem
  · exact h_om4_zero
  · have hsum_om4 : Summable (fun n : Fin 6 → ℤ => w_n n * omega4 (t_n n)) := by
      refine Summable.of_norm_bounded hw_sum fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
      exact mul_le_of_le_one_right (hw_nn n) (abs_omega4_le_one _)
    have hsum_j0 : Summable (fun n : Fin 6 → ℤ => w_n n * besselJ 0 (t_n n)) := by
      refine Summable.of_norm_bounded hw_sum fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
      exact mul_le_of_le_one_right (hw_nn n) (abs_besselJ_le_one 0 _)
    have hfn : (fun n : Fin 6 → ℤ => w_n n * besselJ 2 (t_n n)) =
        fun n => w_n n * omega4 (t_n n) - w_n n * besselJ 0 (t_n n) := by
      ext n
      have h := omega4_eq_besselJ_zero_add_two (t_n n)
      linarith [congr_arg (fun z => w_n n * z) h]
    rw [hfn, Summable.tsum_sub hsum_om4 hsum_j0, h_om4_zero, h_j0_zero, sub_zero]

/-- **Master Spectral Dual Volume Bound for Compact Unit-Distance-Avoiding Sets in `ℝ⁶`**. -/
theorem compact_volume_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c6 c4 cJ2 : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c6 c4 cJ2 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c6 c4 cJ2 cuts t)
    {L : ℝ} (hL : 0 < L) {K : Set Space6}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L) (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ B * (L + 2) ^ 6 :=
  TruthMines.Core.Geometry.TorusSpectralDual.compact_volume_le_of_radialDual
    rotFrame6D hB (radialTerms6D c6 c4 cJ2)
    (radialTerms6D_bdd c6 c4 cJ2)
    (radialLadder6D_vanish c6 c4 cJ2)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)
    hL hK_comp hK_cube hK_avoid

/-- **Measurable Set Upper Density Bound in `ℝ⁶` from a Certified Dual Profile**. -/
theorem upperCubeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c6 c4 cJ2 : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c6 c4 cJ2 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c6 c4 cJ2 cuts t)
    {A : Set Space6} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  TruthMines.Core.Geometry.TorusSpectralDual.upperCubeDensity_le_of_radialDual
    rotFrame6D hB (radialTerms6D c6 c4 cJ2)
    (radialTerms6D_bdd c6 c4 cJ2)
    (radialLadder6D_vanish c6 c4 cJ2)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)
    hA_meas hA_avoid

/-- **Supreme 6D Unit-Distance-Avoiding Density Bound (`m₁(ℝ⁶) ≤ B`) from a Certified Dual Profile**. -/
theorem unitDistanceSupremeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c6 c4 cJ2 : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c6 c4 cJ2 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c6 c4 cJ2 cuts t) :
    unitDistanceSupremeDensity ≤ B :=
  TruthMines.Core.Geometry.TorusSpectralDual.unitDistanceSupremeDensity_le_of_radialDual
    rotFrame6D hB (radialTerms6D c6 c4 cJ2)
    (radialTerms6D_bdd c6 c4 cJ2)
    (radialLadder6D_vanish c6 c4 cJ2)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)

end

end TruthMines.UnitDistanceDensity6D
