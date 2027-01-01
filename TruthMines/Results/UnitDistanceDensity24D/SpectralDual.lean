module

public import TruthMines.Core.Geometry.TorusSpectralDual
public import TruthMines.Core.Geometry.EuclideanPeriodization
public import TruthMines.Results.UnitDistanceDensity24D.RotationalAverage

/-!
# Torus Parseval Identity, Eleven-Rung Radial-Derivative Ladder, and Spectral Dual Synthesis in `ℝ²⁴`

Instantiates `TruthMines.Core.Geometry.TorusSpectralDual` at `d = 24` with the `O(24)`-invariant planar frame
`(rotDomain, rot2D, omega24)` and the eleven-rung even-dimensional spherical Bessel ladder
`omega24 → omega22 → omega20 → omega18 → omega16 → omega14 → omega12 → omega10 → omega8 → omega6 → omega4 → besselJ 2`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity24D

open TruthMines.Core.Geometry.EuclideanPeriodization (torusProj)
open TruthMines.UnitDistanceDensity10D
  (omega6 omega8 continuous_omega4 continuous_omega6 continuous_omega8 abs_omega6_le_one
   abs_omega8_le_one hasDerivAt_omega6_scale hasDerivAt_omega8_scale omega10 continuous_omega10
   abs_omega10_le_one hasDerivAt_omega4_scale_besselJ0 hasDerivAt_omega10_scale)
open TruthMines.UnitDistanceDensity12D
  (omega12 continuous_omega12 abs_omega12_le_one hasDerivAt_omega12_scale)
open TruthMines.UnitDistanceDensity14D
  (omega14 continuous_omega14 abs_omega14_le_one hasDerivAt_omega14_scale)
open TruthMines.UnitDistanceDensity16D
  (omega16 continuous_omega16 abs_omega16_le_one hasDerivAt_omega16_scale)
open TruthMines.UnitDistanceDensity18D
  (omega18 continuous_omega18 abs_omega18_le_one hasDerivAt_omega18_scale)
open TruthMines.UnitDistanceDensity20D
  (omega20 continuous_omega20 abs_omega20_le_one hasDerivAt_omega20_scale)

noncomputable section

open scoped ComplexConjugate ENNReal TruthMines.Core.Geometry.EuclideanPeriodization
open MeasureTheory Set Filter Topology
open TruthMines.UnitDistanceDensity4D

/-- Spatial frequency vector `ξ(L, n) = (2π / (L + 2)) * n ∈ ℝ²⁴`. -/
abbrev freqVec (L : ℝ) (n : Fin 24 → ℤ) : Space24 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec L n

theorem freqVec_zero (L : ℝ) : freqVec L 0 = 0 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec_zero L

theorem freqVec_ne_zero {L : ℝ} (hL : 0 < L) {n : Fin 24 → ℤ} (hn : n ≠ 0) :
    freqVec L n ≠ 0 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec_ne_zero hL hn

theorem norm_freqVec_pos {L : ℝ} (hL : 0 < L) {n : Fin 24 → ℤ} (hn : n ≠ 0) :
    0 < ‖freqVec L n‖ :=
  TruthMines.Core.Geometry.TorusSpectralDual.norm_freqVec_pos hL hn

theorem torus_autocorrelation_hasSum (L : ℝ) {S : Set (UnitAddTorus (Fin 24))}
    (hS : MeasurableSet S) (h : Space24) :
    HasSum
      (fun n : Fin 24 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
          Real.cos (inner ℝ (freqVec L n) h))
      (∫ u : UnitAddTorus (Fin 24),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • h))) :=
  TruthMines.Core.Geometry.TorusSpectralDual.torus_autocorrelation_hasSum L hS h

theorem hasSum_sq_mFourierCoeff_indicator {S : Set (UnitAddTorus (Fin 24))} (hS : MeasurableSet S) :
    HasSum
      (fun n : Fin 24 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2)
      (∫ u : UnitAddTorus (Fin 24), S.indicator (fun _ => (1 : ℝ)) u) :=
  TruthMines.Core.Geometry.TorusSpectralDual.hasSum_sq_mFourierCoeff_indicator hS

/-- `O(24)`-invariant planar rotation frame equipping `Space24` with radial kernel `omega24`. -/
abbrev rotFrame24D :
    TruthMines.Core.Geometry.TorusSpectralDual.PlanarRotationFrame 24 (Space24 × Space24) where
  domain := rotDomain
  rot2D := rot2D
  kernel := omega24
  measurableSet_domain := measurableSet_rotDomain
  volume_domain_lt_top := volume_rotDomain_lt_top
  volume_domain_toReal_pos := volume_rotDomain_toReal_pos
  measurable_rot2D := measurable_rot2D
  rot2D_sub p a0 a1 b0 b1 := by unfold rot2D; rw [sub_smul, sub_smul]; abel
  norm_rot2D hp x0 x1 := norm_rot2D hp x0 x1
  setIntegral_cos_inner := setIntegral_rotDomain_cos_inner
  abs_kernel_le_one := abs_omega24_le_one

abbrev PlanarHypermetricCut : Type :=
  TruthMines.Core.Geometry.TorusSpectralDual.PlanarHypermetricCut

def PlanarHypermetricCut.coeff (C : PlanarHypermetricCut) (i j : Fin C.arity) : ℝ :=
  if i = j then ((C.b i : ℝ) ^ 2 - (C.b i : ℝ)) / 2
  else ((C.b i : ℝ) * (C.b j : ℝ)) / 2

def PlanarHypermetricCut.pairDist (C : PlanarHypermetricCut) (i j : Fin C.arity) : ℝ :=
  Real.sqrt (((C.pts j).1 - (C.pts i).1) ^ 2 + ((C.pts j).2 - (C.pts i).2) ^ 2)

def PlanarHypermetricCut.response (C : PlanarHypermetricCut) (t : ℝ) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity, C.coeff i j * omega24 (C.pairDist i j * t)

/-- The 24D dual spectral profile `H(t)` combining `B`, the twelve bounded radial-derivative
multipliers `(c24, c22, c20, c18, c16, c14, c12, c10, c8, c6, c4, cJ2)` on
`(omega24, omega22, omega20, omega18, omega16, omega14, omega12, omega10, omega8, omega6, omega4, besselJ 2)`,
and any list of planar integer hypermetric cuts. -/
def dualProfile (B c24 c22 c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 : ℝ) (cuts : List PlanarHypermetricCut) (t : ℝ) : ℝ :=
  B + c24 * omega24 t + c22 * omega22 t + c20 * omega20 t + c18 * omega18 t + c16 * omega16 t +
    c14 * omega14 t + c12 * omega12 t + c10 * omega10 t + c8 * omega8 t + c6 * omega6 t +
    c4 * omega4 t + cJ2 * besselJ 2 t -
    (cuts.map fun C => C.weight * C.response t).sum

private abbrev radialTerms24D (c24 c22 c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 : ℝ) : List (ℝ × (ℝ → ℝ)) :=
  [(c24, omega24), (c22, omega22), (c20, omega20), (c18, omega18), (c16, omega16), (c14, omega14),
   (c12, omega12), (c10, omega10), (c8, omega8), (c6, omega6), (c4, omega4), (cJ2, besselJ 2)]

private theorem dualProfile_eq_radialDualProfile (B c24 c22 c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 : ℝ)
    (cuts : List PlanarHypermetricCut) (t : ℝ) :
    dualProfile B c24 c22 c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 cuts t =
      TruthMines.Core.Geometry.TorusSpectralDual.radialDualProfile
        B (radialTerms24D c24 c22 c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2) omega24 cuts t := by
  unfold dualProfile TruthMines.Core.Geometry.TorusSpectralDual.radialDualProfile radialTerms24D
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hcuts : (cuts.map fun C => C.weight * C.response t) =
      cuts.map fun C => C.weight * C.responseOf omega24 t := rfl
  rw [hcuts]
  ring

private theorem radialTerms24D_bdd (c24 c22 c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 : ℝ) :
    ∀ p ∈ radialTerms24D c24 c22 c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2, ∀ x, |p.2 x| ≤ 1 := by
  intro p hp x
  simp only [radialTerms24D, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact abs_omega24_le_one x
  · exact abs_omega22_le_one x
  · exact abs_omega20_le_one x
  · exact abs_omega18_le_one x
  · exact abs_omega16_le_one x
  · exact abs_omega14_le_one x
  · exact abs_omega12_le_one x
  · exact abs_omega10_le_one x
  · exact abs_omega8_le_one x
  · exact abs_omega6_le_one x
  · exact abs_omega4_le_one x
  · exact abs_besselJ_le_one 2 x

private theorem radialLadder24D_vanish (c24 c22 c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 : ℝ)
    {w_n t_n : (Fin 24 → ℤ) → ℝ} {η : ℝ}
    (hw_nn : ∀ n, 0 ≤ w_n n) (hw_sum : Summable w_n)
    (_hη_pos : 0 < η) (hη_lt : η < 1 / 2)
    (h_om24_band : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : Fin 24 → ℤ, w_n n * omega24 (ρ * t_n n)) = 0) :
    ∀ p ∈ radialTerms24D c24 c22 c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2,
      (∑' n : Fin 24 → ℤ, w_n n * p.2 (t_n n)) = 0 := by
  have h_om22_band := TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (22 : ℝ) ≠ 0)
    abs_omega24_le_one abs_omega22_le_one continuous_omega24 continuous_omega22
    (fun t _ hne => hasDerivAt_omega24_scale t hne) hη_lt h_om24_band
  have h_om20_band := TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (20 : ℝ) ≠ 0)
    abs_omega22_le_one abs_omega20_le_one continuous_omega22 continuous_omega20
    (fun t _ hne => hasDerivAt_omega22_scale t hne) hη_lt h_om22_band
  have h_om18_band := TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (18 : ℝ) ≠ 0)
    abs_omega20_le_one abs_omega18_le_one continuous_omega20 continuous_omega18
    (fun t _ hne => hasDerivAt_omega20_scale t hne) hη_lt h_om20_band
  have h_om16_band := TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (16 : ℝ) ≠ 0)
    abs_omega18_le_one abs_omega16_le_one continuous_omega18 continuous_omega16
    (fun t _ hne => hasDerivAt_omega18_scale t hne) hη_lt h_om18_band
  have h_om14_band := TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (14 : ℝ) ≠ 0)
    abs_omega16_le_one abs_omega14_le_one continuous_omega16 continuous_omega14
    (fun t _ hne => hasDerivAt_omega16_scale t hne) hη_lt h_om16_band
  have h_om12_band := TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (12 : ℝ) ≠ 0)
    abs_omega14_le_one abs_omega12_le_one continuous_omega14 continuous_omega12
    (fun t _ hne => hasDerivAt_omega14_scale t hne) hη_lt h_om14_band
  have h_om10_band := TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (10 : ℝ) ≠ 0)
    abs_omega12_le_one abs_omega10_le_one continuous_omega12 continuous_omega10
    (fun t _ hne => hasDerivAt_omega12_scale t hne) hη_lt h_om12_band
  have h_om8_band := TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (8 : ℝ) ≠ 0)
    abs_omega10_le_one abs_omega8_le_one continuous_omega10 continuous_omega8
    (fun t _ hne => hasDerivAt_omega10_scale t hne) hη_lt h_om10_band
  have h_om6_band := TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (6 : ℝ) ≠ 0)
    abs_omega8_le_one abs_omega6_le_one continuous_omega8 continuous_omega6
    (fun t _ hne => hasDerivAt_omega8_scale t hne) hη_lt h_om8_band
  have h_om4_band := TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (4 : ℝ) ≠ 0)
    abs_omega6_le_one abs_omega4_le_one continuous_omega6 continuous_omega4
    (fun t _ hne => hasDerivAt_omega6_scale t hne) hη_lt h_om6_band
  have h_j0_band := TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (2 : ℝ) ≠ 0)
    abs_omega4_le_one (abs_besselJ_le_one 0) continuous_omega4 (continuous_besselJ 0)
    (fun t _ hne => hasDerivAt_omega4_scale_besselJ0 t hne) hη_lt h_om4_band
  have h1 : (1 : ℝ) ∈ Set.Ioo (1 - η) (1 + η) := ⟨by linarith, by linarith⟩
  have h24 : (∑' n : Fin 24 → ℤ, w_n n * omega24 (t_n n)) = 0 := by simpa using h_om24_band 1 h1
  have h22 : (∑' n : Fin 24 → ℤ, w_n n * omega22 (t_n n)) = 0 := by simpa using h_om22_band 1 h1
  have h20 : (∑' n : Fin 24 → ℤ, w_n n * omega20 (t_n n)) = 0 := by simpa using h_om20_band 1 h1
  have h18 : (∑' n : Fin 24 → ℤ, w_n n * omega18 (t_n n)) = 0 := by simpa using h_om18_band 1 h1
  have h16 : (∑' n : Fin 24 → ℤ, w_n n * omega16 (t_n n)) = 0 := by simpa using h_om16_band 1 h1
  have h14 : (∑' n : Fin 24 → ℤ, w_n n * omega14 (t_n n)) = 0 := by simpa using h_om14_band 1 h1
  have h12 : (∑' n : Fin 24 → ℤ, w_n n * omega12 (t_n n)) = 0 := by simpa using h_om12_band 1 h1
  have h10 : (∑' n : Fin 24 → ℤ, w_n n * omega10 (t_n n)) = 0 := by simpa using h_om10_band 1 h1
  have h8 : (∑' n : Fin 24 → ℤ, w_n n * omega8 (t_n n)) = 0 := by simpa using h_om8_band 1 h1
  have h6 : (∑' n : Fin 24 → ℤ, w_n n * omega6 (t_n n)) = 0 := by simpa using h_om6_band 1 h1
  have h4 : (∑' n : Fin 24 → ℤ, w_n n * omega4 (t_n n)) = 0 := by simpa using h_om4_band 1 h1
  have hj0 : (∑' n : Fin 24 → ℤ, w_n n * besselJ 0 (t_n n)) = 0 := by simpa using h_j0_band 1 h1
  have hj2 : (∑' n : Fin 24 → ℤ, w_n n * besselJ 2 (t_n n)) = 0 := by
    have h4_sum : Summable (fun n : Fin 24 → ℤ => w_n n * omega4 (t_n n)) := by
      refine Summable.of_norm_bounded hw_sum fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
      exact mul_le_of_le_one_right (hw_nn n) (abs_omega4_le_one _)
    have hj0_sum : Summable (fun n : Fin 24 → ℤ => w_n n * besselJ 0 (t_n n)) := by
      refine Summable.of_norm_bounded hw_sum fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
      exact mul_le_of_le_one_right (hw_nn n) (abs_besselJ_le_one 0 _)
    have hfn : (fun n : Fin 24 → ℤ => w_n n * besselJ 2 (t_n n)) =
        fun n => w_n n * omega4 (t_n n) - w_n n * besselJ 0 (t_n n) := by
      ext n
      have hid := omega4_eq_besselJ_zero_add_two (t_n n)
      linarith [mul_sub (w_n n) (omega4 (t_n n)) (besselJ 0 (t_n n)),
                congrArg (fun z => w_n n * z) hid]
    rw [hfn, Summable.tsum_sub h4_sum hj0_sum, h4, hj0, sub_zero]
  intro p hp
  simp only [radialTerms24D, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h24
  · exact h22
  · exact h20
  · exact h18
  · exact h16
  · exact h14
  · exact h12
  · exact h10
  · exact h8
  · exact h6
  · exact h4
  · exact hj2

theorem upperCubeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B)
    (c24 c22 c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 : ℝ) (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c24 c22 c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c24 c22 c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 cuts t)
    {A : Set Space24} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  TruthMines.Core.Geometry.TorusSpectralDual.upperCubeDensity_le_of_radialDual
    rotFrame24D hB (radialTerms24D c24 c22 c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2)
    (radialTerms24D_bdd c24 c22 c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2)
    (radialLadder24D_vanish c24 c22 c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)
    hA_meas hA_avoid

/-- **Supreme 24D Unit-Distance-Avoiding Density Bound (`m₁(ℝ²⁴) ≤ B`) from a Certified Dual Profile**. -/
theorem unitDistanceSupremeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B)
    (c24 c22 c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 : ℝ) (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c24 c22 c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c24 c22 c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2 cuts t) :
    unitDistanceSupremeDensity ≤ B :=
  TruthMines.Core.Geometry.TorusSpectralDual.unitDistanceSupremeDensity_le_of_radialDual
    rotFrame24D hB (radialTerms24D c24 c22 c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2)
    (radialTerms24D_bdd c24 c22 c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2)
    (radialLadder24D_vanish c24 c22 c20 c18 c16 c14 c12 c10 c8 c6 c4 cJ2)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)

end

end TruthMines.UnitDistanceDensity24D
