module

public import TruthMines.Core.Geometry.TorusSpectralDual
public import TruthMines.Core.Geometry.EuclideanPeriodization
public import TruthMines.Results.UnitDistanceDensity5D.RotationalAverage

/-!
# Torus Parseval Identity, Two-Rung Radial-Derivative Ladder, and Spectral Dual Synthesis in `ℝ⁵`

This module instantiates the dimension-generic spectral dual framework in
`TruthMines.Core.Geometry.TorusSpectralDual` at `d = 5` with the `O(5)`-invariant planar frame
`(rotDomain, rot2D, omega5)` and the two-rung spherical Bessel ladder
`omega5 → Real.sinc → Real.cos`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity5D

open TruthMines.Core.Geometry.EuclideanPeriodization (torusProj)

noncomputable section

open scoped ComplexConjugate ENNReal TruthMines.Core.Geometry.EuclideanPeriodization
open MeasureTheory Set Filter Topology

/-- Spatial frequency vector `ξ(L, n) = (2π / (L + 2)) * n ∈ ℝ⁵` associated to the torus Fourier
mode `n : Fin 5 → ℤ` at period `L + 2`. -/
abbrev freqVec (L : ℝ) (n : Fin 5 → ℤ) : Space5 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec L n

theorem freqVec_zero (L : ℝ) : freqVec L 0 = 0 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec_zero L

theorem freqVec_ne_zero {L : ℝ} (hL : 0 < L) {n : Fin 5 → ℤ} (hn : n ≠ 0) :
    freqVec L n ≠ 0 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec_ne_zero hL hn

theorem norm_freqVec_pos {L : ℝ} (hL : 0 < L) {n : Fin 5 → ℤ} (hn : n ≠ 0) :
    0 < ‖freqVec L n‖ :=
  TruthMines.Core.Geometry.TorusSpectralDual.norm_freqVec_pos hL hn

/-- **Torus Parseval Autocorrelation Formula on `(ℝ / ℤ)⁵`**. -/
theorem torus_autocorrelation_hasSum (L : ℝ) {S : Set (UnitAddTorus (Fin 5))}
    (hS : MeasurableSet S) (h : Space5) :
    HasSum
      (fun n : Fin 5 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
          Real.cos (inner ℝ (freqVec L n) h))
      (∫ u : UnitAddTorus (Fin 5),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • h))) :=
  TruthMines.Core.Geometry.TorusSpectralDual.torus_autocorrelation_hasSum L hS h

theorem hasSum_sq_mFourierCoeff_indicator {S : Set (UnitAddTorus (Fin 5))} (hS : MeasurableSet S) :
    HasSum
      (fun n : Fin 5 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2)
      (∫ u : UnitAddTorus (Fin 5), S.indicator (fun _ => (1 : ℝ)) u) :=
  TruthMines.Core.Geometry.TorusSpectralDual.hasSum_sq_mFourierCoeff_indicator hS

/-- `O(5)`-invariant planar rotation frame equipping `Space5` with radial kernel `omega5`. -/
abbrev rotFrame5D :
    TruthMines.Core.Geometry.TorusSpectralDual.PlanarRotationFrame 5 (Space5 × Space5) where
  domain := rotDomain
  rot2D := rot2D
  kernel := omega5
  measurableSet_domain := measurableSet_rotDomain
  volume_domain_lt_top := volume_rotDomain_lt_top
  volume_domain_toReal_pos := volume_rotDomain_toReal_pos
  measurable_rot2D := measurable_rot2D
  rot2D_sub p a0 a1 b0 b1 := by unfold rot2D; rw [sub_smul, sub_smul]; abel
  norm_rot2D hp x0 x1 := norm_rot2D hp x0 x1
  setIntegral_cos_inner := setIntegral_rotDomain_cos_inner
  abs_kernel_le_one := abs_omega5_le_one

/-- Planar integer hypermetric cut type imported from `TruthMines.Core.Geometry.TorusSpectralDual`. -/
abbrev PlanarHypermetricCut : Type :=
  TruthMines.Core.Geometry.TorusSpectralDual.PlanarHypermetricCut

/-- Pairwise quadratic matrix entry `Q_{i, j}` of `(1/2) * S * (S - 1)`. -/
def PlanarHypermetricCut.coeff (C : PlanarHypermetricCut) (i j : Fin C.arity) : ℝ :=
  if i = j then ((C.b i : ℝ) ^ 2 - (C.b i : ℝ)) / 2
  else ((C.b i : ℝ) * (C.b j : ℝ)) / 2

/-- Pairwise Euclidean distance between planar vertices `pts i` and `pts j`. -/
def PlanarHypermetricCut.pairDist (C : PlanarHypermetricCut) (i j : Fin C.arity) : ℝ :=
  Real.sqrt (((C.pts j).1 - (C.pts i).1) ^ 2 + ((C.pts j).2 - (C.pts i).2) ^ 2)

/-- Radial spectral response `∑_{i, j} Q_{i, j} * omega5 (pairDist i j * t)` at frequency `t`. -/
def PlanarHypermetricCut.response (C : PlanarHypermetricCut) (t : ℝ) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity, C.coeff i j * omega5 (C.pairDist i j * t)

/-- The 5D dual spectral profile `H(t)` combining the objective constant `B`, the three bounded
radial-derivative multipliers `(c5, c3, cCos)` on `(omega5, Real.sinc, Real.cos)`, and any list of
planar integer hypermetric cuts. -/
def dualProfile (B c5 c3 cCos : ℝ) (cuts : List PlanarHypermetricCut) (t : ℝ) : ℝ :=
  B + c5 * omega5 t + c3 * Real.sinc t + cCos * Real.cos t -
    (cuts.map fun C => C.weight * C.response t).sum

private abbrev radialTerms5D (c5 c3 cCos : ℝ) : List (ℝ × (ℝ → ℝ)) :=
  [(c5, omega5), (c3, Real.sinc), (cCos, Real.cos)]

private theorem dualProfile_eq_radialDualProfile (B c5 c3 cCos : ℝ)
    (cuts : List PlanarHypermetricCut) (t : ℝ) :
    dualProfile B c5 c3 cCos cuts t =
      TruthMines.Core.Geometry.TorusSpectralDual.radialDualProfile
        B (radialTerms5D c5 c3 cCos) omega5 cuts t := by
  unfold dualProfile TruthMines.Core.Geometry.TorusSpectralDual.radialDualProfile radialTerms5D
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hcuts : (cuts.map fun C => C.weight * C.response t) =
      cuts.map fun C => C.weight * C.responseOf omega5 t := rfl
  rw [hcuts]
  ring

private theorem radialTerms5D_bdd (c5 c3 cCos : ℝ) :
    ∀ p ∈ radialTerms5D c5 c3 cCos, ∀ x, |p.2 x| ≤ 1 := by
  intro p hp x
  simp only [radialTerms5D, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact abs_omega5_le_one x
  · exact Real.abs_sinc_le_one x
  · exact Real.abs_cos_le_one x

private theorem radialLadder5D_vanish (c5 c3 cCos : ℝ)
    {w_n t_n : (Fin 5 → ℤ) → ℝ} {η : ℝ}
    (hw_nn : ∀ n, 0 ≤ w_n n) (hw_sum : Summable w_n)
    (_hη_pos : 0 < η) (hη_lt : η < 1 / 2)
    (h_om5_band : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : Fin 5 → ℤ, w_n n * omega5 (ρ * t_n n)) = 0) :
    ∀ p ∈ radialTerms5D c5 c3 cCos, (∑' n : Fin 5 → ℤ, w_n n * p.2 (t_n n)) = 0 := by
  have h_sinc_band := TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (3 : ℝ) ≠ 0)
    abs_omega5_le_one Real.abs_sinc_le_one continuous_omega5 Real.continuous_sinc
    (fun t _ hne => hasDerivAt_omega5_scale t hne) hη_lt h_om5_band
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 - η) (1 + η) := ⟨by linarith, by linarith⟩
  intro p hp
  simp only [radialTerms5D, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · simpa using h_om5_band 1 h1_mem
  · simpa using h_sinc_band 1 h1_mem
  · have h := TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer
      hw_nn hw_sum t_n one_ne_zero
      Real.abs_sinc_le_one Real.abs_cos_le_one Real.continuous_sinc Real.continuous_cos
      (fun t _ hne => by simpa [one_mul] using hasDerivAt_sinc_scale t hne)
      hη_lt h_sinc_band h1_mem
    simpa using h

/-- **Master Spectral Dual Volume Bound for Compact Unit-Distance-Avoiding Sets in `ℝ⁵`**. -/
theorem compact_volume_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c5 c3 cCos : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c5 c3 cCos cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c5 c3 cCos cuts t)
    {L : ℝ} (hL : 0 < L) {K : Set Space5}
    (hK_comp : IsCompact K)
    (hK_cube : K ⊆ TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 5 L)
    (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ B * (L + 2) ^ 5 :=
  TruthMines.Core.Geometry.TorusSpectralDual.compact_volume_le_of_radialDual
    rotFrame5D hB (radialTerms5D c5 c3 cCos)
    (radialTerms5D_bdd c5 c3 cCos)
    (radialLadder5D_vanish c5 c3 cCos)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)
    hL hK_comp hK_cube hK_avoid

/-- **Measurable Set Upper Density Bound in `ℝ⁵` from a Certified Dual Profile**. -/
theorem upperCubeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c5 c3 cCos : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c5 c3 cCos cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c5 c3 cCos cuts t)
    {A : Set Space5} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity (d := 5) A ≤ B :=
  TruthMines.Core.Geometry.TorusSpectralDual.upperCubeDensity_le_of_radialDual
    rotFrame5D hB (radialTerms5D c5 c3 cCos)
    (radialTerms5D_bdd c5 c3 cCos)
    (radialLadder5D_vanish c5 c3 cCos)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)
    hA_meas hA_avoid

/-- **Supreme 5D Unit-Distance-Avoiding Density Bound (`m₁(ℝ⁵) ≤ B`) from a Certified Dual Profile**. -/
theorem unitDistanceSupremeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c5 c3 cCos : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c5 c3 cCos cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c5 c3 cCos cuts t) :
    unitDistanceSupremeDensity ≤ B :=
  TruthMines.Core.Geometry.TorusSpectralDual.unitDistanceSupremeDensity_le_of_radialDual
    rotFrame5D hB (radialTerms5D c5 c3 cCos)
    (radialTerms5D_bdd c5 c3 cCos)
    (radialLadder5D_vanish c5 c3 cCos)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)

end

end TruthMines.Results.UnitDistanceDensity5D
