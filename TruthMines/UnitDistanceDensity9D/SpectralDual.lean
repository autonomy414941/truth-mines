import TruthMines.Core.Geometry.TorusSpectralDual
import TruthMines.UnitDistanceDensity9D.Periodization
import TruthMines.UnitDistanceDensity9D.RotationalAverage

/-!
# Torus Parseval Identity, Four-Rung Radial-Derivative Ladder, and Hypermetric Dual Synthesis in `ℝ⁹`

This module instantiates the dimension-generic spectral dual framework in
`TruthMines.Core.Geometry.TorusSpectralDual` at `d = 9` with the `O(9)`-invariant planar frame
`(rotDomain, rot2D, omega9)` and the four-rung spherical Bessel ladder
`omega9 → omega7 → omega5 → Real.sinc → Real.cos`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity9D

noncomputable section

open scoped ComplexConjugate ENNReal TruthMines.Core.EuclideanPeriodization
open MeasureTheory Set Filter Topology

/-- Spatial frequency vector `ξ(L, n) = (2π / (L + 2)) * n ∈ ℝ⁹` associated to the torus Fourier
mode `n : Fin 9 → ℤ` at period `L + 2`. -/
abbrev freqVec (L : ℝ) (n : Fin 9 → ℤ) : Space9 :=
  TruthMines.Core.TorusSpectralDual.freqVec L n

theorem freqVec_zero (L : ℝ) : freqVec L 0 = 0 :=
  TruthMines.Core.TorusSpectralDual.freqVec_zero L

theorem freqVec_ne_zero {L : ℝ} (hL : 0 < L) {n : Fin 9 → ℤ} (hn : n ≠ 0) :
    freqVec L n ≠ 0 :=
  TruthMines.Core.TorusSpectralDual.freqVec_ne_zero hL hn

theorem norm_freqVec_pos {L : ℝ} (hL : 0 < L) {n : Fin 9 → ℤ} (hn : n ≠ 0) :
    0 < ‖freqVec L n‖ :=
  TruthMines.Core.TorusSpectralDual.norm_freqVec_pos hL hn

theorem re_mFourier_torusProj_scaled (L : ℝ) (n : Fin 9 → ℤ) (h : Space9) :
    (UnitAddTorus.mFourier n (torusProj ((L + 2)⁻¹ • h))).re =
      Real.cos (inner ℝ (freqVec L n) h) :=
  TruthMines.Core.TorusSpectralDual.re_mFourier_torusProj_scaled L n h

theorem measurePreserving_torus_add_right (w : UnitAddTorus (Fin 9)) :
    MeasurePreserving (fun u : UnitAddTorus (Fin 9) => u + w) volume volume :=
  TruthMines.Core.TorusSpectralDual.measurePreserving_torus_add_right w

theorem mFourierCoeff_translate (f : UnitAddTorus (Fin 9) → ℂ)
    (w : UnitAddTorus (Fin 9)) (n : Fin 9 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun u => f (u + w)) n =
      UnitAddTorus.mFourier n w * UnitAddTorus.mFourierCoeff f n :=
  TruthMines.Core.TorusSpectralDual.mFourierCoeff_translate f w n

/-- **Torus Parseval Autocorrelation Formula on `(ℝ / ℤ)⁹`**. -/
theorem torus_autocorrelation_hasSum (L : ℝ) {S : Set (UnitAddTorus (Fin 9))}
    (hS : MeasurableSet S) (h : Space9) :
    HasSum
      (fun n : Fin 9 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
          Real.cos (inner ℝ (freqVec L n) h))
      (∫ u : UnitAddTorus (Fin 9),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • h))) :=
  TruthMines.Core.TorusSpectralDual.torus_autocorrelation_hasSum L hS h

theorem mFourierCoeff_indicator_zero {S : Set (UnitAddTorus (Fin 9))} :
    UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) 0 =
      ((∫ u : UnitAddTorus (Fin 9), S.indicator (fun _ => (1 : ℝ)) u : ℝ) : ℂ) :=
  TruthMines.Core.TorusSpectralDual.mFourierCoeff_indicator_zero

theorem hasSum_sq_mFourierCoeff_indicator {S : Set (UnitAddTorus (Fin 9))} (hS : MeasurableSet S) :
    HasSum
      (fun n : Fin 9 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2)
      (∫ u : UnitAddTorus (Fin 9), S.indicator (fun _ => (1 : ℝ)) u) :=
  TruthMines.Core.TorusSpectralDual.hasSum_sq_mFourierCoeff_indicator hS

abbrev rotFrame9D :
    TruthMines.Core.TorusSpectralDual.PlanarRotationFrame 9 (Space9 × Space9) where
  domain := rotDomain
  rot2D := rot2D
  kernel := omega9
  measurableSet_domain := measurableSet_rotDomain
  volume_domain_lt_top := volume_rotDomain_lt_top
  volume_domain_toReal_pos := volume_rotDomain_toReal_pos
  measurable_rot2D := measurable_rot2D
  rot2D_sub p a0 a1 b0 b1 := by unfold rot2D; rw [sub_smul, sub_smul]; abel
  norm_rot2D hp x0 x1 := norm_rot2D hp x0 x1
  setIntegral_cos_inner := setIntegral_rotDomain_cos_inner
  abs_kernel_le_one := abs_omega9_le_one

/-- **Isotropic Plane-Frame Torus Correlation Formula in `ℝ⁹`**. -/
theorem isotropic_rot2D_correlation_eq_tsum (L : ℝ) {S : Set (UnitAddTorus (Fin 9))}
    (hS : MeasurableSet S) (x0 x1 : ℝ) :
    (∫ p in rotDomain,
      ∫ u : UnitAddTorus (Fin 9),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ))
            (u + torusProj ((L + 2)⁻¹ • rot2D p x0 x1))) =
      (volume rotDomain).toReal *
        ∑' n : Fin 9 → ℤ,
          ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
            omega9 (‖freqVec L n‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) :=
  rotFrame9D.isotropic_correlation_eq_tsum L hS x0 x1

/-- **Radial Scale-Derivative Transfer along the Spherical Bessel Ladder**. -/
theorem tsum_scale_deriv_transfer
    {w_n : (Fin 9 → ℤ) → ℝ} (hw_nn : ∀ n, 0 ≤ w_n n) (hw_sum : Summable w_n)
    (t_n : (Fin 9 → ℤ) → ℝ)
    {φ ψ : ℝ → ℝ} {k : ℝ} (hk : k ≠ 0)
    (hφ_bdd : ∀ x, |φ x| ≤ 1) (hψ_bdd : ∀ x, |ψ x| ≤ 1)
    (hφ_cont : Continuous φ) (hψ_cont : Continuous ψ)
    (h_deriv : ∀ (t : ℝ) {ρ : ℝ}, ρ ≠ 0 →
      HasDerivAt (fun s : ℝ => φ (s * t)) (k * (ψ (ρ * t) - φ (ρ * t)) / ρ) ρ)
    {η : ℝ} (hη_lt : η < 1 / 2)
    (h_zero : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η), (∑' n : Fin 9 → ℤ, w_n n * φ (ρ * t_n n)) = 0)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Ioo (1 - η) (1 + η)) :
    (∑' n : Fin 9 → ℤ, w_n n * ψ (ρ₀ * t_n n)) = 0 :=
  TruthMines.Core.TorusSpectralDual.tsum_scale_deriv_transfer
    hw_nn hw_sum t_n hk hφ_bdd hψ_bdd hφ_cont hψ_cont h_deriv hη_lt h_zero hρ₀

/-! ## Planar Integer Hypermetric Cuts in `ℝ⁹` -/

abbrev PlanarHypermetricCut : Type :=
  TruthMines.Core.TorusSpectralDual.PlanarHypermetricCut

def PlanarHypermetricCut.coeff (C : PlanarHypermetricCut) (i j : Fin C.arity) : ℝ :=
  if i = j then ((C.b i : ℝ) ^ 2 - (C.b i : ℝ)) / 2
  else ((C.b i : ℝ) * (C.b j : ℝ)) / 2

def PlanarHypermetricCut.pairDist (C : PlanarHypermetricCut) (i j : Fin C.arity) : ℝ :=
  Real.sqrt (((C.pts j).1 - (C.pts i).1) ^ 2 + ((C.pts j).2 - (C.pts i).2) ^ 2)

theorem PlanarHypermetricCut.pointwise_nonneg (C : PlanarHypermetricCut)
    (x : Fin C.arity → ℝ) (hx : ∀ i, x i = 0 ∨ x i = 1) :
    0 ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity, C.coeff i j * (x i * x j) :=
  TruthMines.Core.TorusSpectralDual.PlanarHypermetricCut.pointwise_nonneg C x hx

def PlanarHypermetricCut.response (C : PlanarHypermetricCut) (t : ℝ) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity, C.coeff i j * omega9 (C.pairDist i j * t)

theorem PlanarHypermetricCut.abs_response_le (C : PlanarHypermetricCut) (t : ℝ) :
    |C.response t| ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j| :=
  C.abs_responseOf_le abs_omega9_le_one t

theorem planarHypermetricCut_spectral_nonneg (L : ℝ) {S : Set (UnitAddTorus (Fin 9))}
    (hS : MeasurableSet S) (C : PlanarHypermetricCut) :
    0 ≤ ∑' n : Fin 9 → ℤ,
      ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
        C.response ‖freqVec L n‖ :=
  rotFrame9D.planarHypermetricCut_spectral_nonneg L hS C

/-! ## Dual Spectral Profile `dualProfile` and Master Density Theorem -/

/-- The 9D dual spectral profile `H(t)` combining the objective constant `B`, the five radial
derivative multipliers `(c9, c7, c5, c3, cCos)` on `(omega9, omega7, omega5, Real.sinc, Real.cos)`,
and a list of planar integer hypermetric cuts. -/
def dualProfile (B c9 c7 c5 c3 cCos : ℝ) (cuts : List PlanarHypermetricCut) (t : ℝ) : ℝ :=
  B + c9 * omega9 t + c7 * omega7 t + c5 * omega5 t + c3 * Real.sinc t + cCos * Real.cos t -
    (cuts.map fun C => C.weight * C.response t).sum

private abbrev radialTerms9D (c9 c7 c5 c3 cCos : ℝ) : List (ℝ × (ℝ → ℝ)) :=
  [(c9, omega9), (c7, omega7), (c5, omega5), (c3, Real.sinc), (cCos, Real.cos)]

private theorem dualProfile_eq_radialDualProfile (B c9 c7 c5 c3 cCos : ℝ)
    (cuts : List PlanarHypermetricCut) (t : ℝ) :
    dualProfile B c9 c7 c5 c3 cCos cuts t =
      TruthMines.Core.TorusSpectralDual.radialDualProfile
        B (radialTerms9D c9 c7 c5 c3 cCos) omega9 cuts t := by
  unfold dualProfile TruthMines.Core.TorusSpectralDual.radialDualProfile radialTerms9D
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hcuts : (cuts.map fun C => C.weight * C.response t) =
      cuts.map fun C => C.weight * C.responseOf omega9 t := rfl
  rw [hcuts]
  ring

private theorem radialTerms9D_bdd (c9 c7 c5 c3 cCos : ℝ) :
    ∀ p ∈ radialTerms9D c9 c7 c5 c3 cCos, ∀ x, |p.2 x| ≤ 1 := by
  intro p hp x
  simp only [radialTerms9D, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact abs_omega9_le_one x
  · exact abs_omega7_le_one x
  · exact abs_omega5_le_one x
  · exact Real.abs_sinc_le_one x
  · exact Real.abs_cos_le_one x

theorem radialLadder9D_vanish (c9 c7 c5 c3 cCos : ℝ)
    {w_n t_n : (Fin 9 → ℤ) → ℝ} {η : ℝ}
    (hw_nn : ∀ n, 0 ≤ w_n n) (hw_sum : Summable w_n)
    (hη_pos : 0 < η) (hη_lt : η < 1 / 2)
    (h_om9_band : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : Fin 9 → ℤ, w_n n * omega9 (ρ * t_n n)) = 0) :
    ∀ p ∈ radialTerms9D c9 c7 c5 c3 cCos, (∑' n : Fin 9 → ℤ, w_n n * p.2 (t_n n)) = 0 := by
  have h_om7_band := TruthMines.Core.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (7 : ℝ) ≠ 0)
    abs_omega9_le_one abs_omega7_le_one continuous_omega9 continuous_omega7
    (fun t _ hne => hasDerivAt_omega9_scale t hne) hη_lt h_om9_band
  have h_om5_band := TruthMines.Core.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (5 : ℝ) ≠ 0)
    abs_omega7_le_one abs_omega5_le_one continuous_omega7 continuous_omega5
    (fun t _ hne => hasDerivAt_omega7_scale t hne) hη_lt h_om7_band
  have h_sinc_band := TruthMines.Core.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (3 : ℝ) ≠ 0)
    abs_omega5_le_one Real.abs_sinc_le_one continuous_omega5 Real.continuous_sinc
    (fun t _ hne => hasDerivAt_omega5_scale t hne) hη_lt h_om5_band
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 - η) (1 + η) := ⟨by linarith, by linarith⟩
  intro p hp
  simp only [radialTerms9D, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · simpa using h_om9_band 1 h1_mem
  · simpa using h_om7_band 1 h1_mem
  · simpa using h_om5_band 1 h1_mem
  · simpa using h_sinc_band 1 h1_mem
  · have h := tsum_scale_deriv_transfer hw_nn hw_sum t_n one_ne_zero
      Real.abs_sinc_le_one Real.abs_cos_le_one Real.continuous_sinc Real.continuous_cos
      (fun t _ hne => by simpa [one_mul] using hasDerivAt_sinc_scale t hne)
      hη_lt h_sinc_band h1_mem
    simpa using h

theorem abs_dualProfile_le (B c9 c7 c5 c3 cCos : ℝ) (cuts : List PlanarHypermetricCut) (t : ℝ) :
    |dualProfile B c9 c7 c5 c3 cCos cuts t| ≤
      |B| + |c9| + |c7| + |c5| + |c3| + |cCos| +
        (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum := by
  rw [dualProfile_eq_radialDualProfile]
  refine (TruthMines.Core.TorusSpectralDual.abs_radialDualProfile_le
    B (radialTerms9D c9 c7 c5 c3 cCos) omega9 cuts
    (radialTerms9D_bdd c9 c7 c5 c3 cCos) abs_omega9_le_one t).trans_eq ?_
  simp only [radialTerms9D, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hcuts : (cuts.map fun C : PlanarHypermetricCut =>
        C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity,
          |TruthMines.Core.TorusSpectralDual.PlanarHypermetricCut.coeff C i j|).sum =
      (cuts.map fun C : PlanarHypermetricCut =>
        C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum := rfl
  rw [hcuts]
  ring

/-- **Master Spectral Dual Volume Bound for Compact Unit-Distance-Avoiding Sets in `ℝ⁹`**. -/
theorem compact_volume_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c9 c7 c5 c3 cCos : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c9 c7 c5 c3 cCos cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c9 c7 c5 c3 cCos cuts t)
    {L : ℝ} (hL : 0 < L) {K : Set Space9}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L) (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ B * (L + 2) ^ 9 :=
  TruthMines.Core.TorusSpectralDual.compact_volume_le_of_radialDual
    rotFrame9D hB (radialTerms9D c9 c7 c5 c3 cCos)
    (radialTerms9D_bdd c9 c7 c5 c3 cCos)
    (radialLadder9D_vanish c9 c7 c5 c3 cCos)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)
    hL hK_comp hK_cube hK_avoid

/-- **Measurable Set Upper Density Bound in `ℝ⁹` from a Certified Dual Profile**. -/
theorem upperCubeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c9 c7 c5 c3 cCos : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c9 c7 c5 c3 cCos cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c9 c7 c5 c3 cCos cuts t)
    {A : Set Space9} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  TruthMines.Core.TorusSpectralDual.upperCubeDensity_le_of_radialDual
    rotFrame9D hB (radialTerms9D c9 c7 c5 c3 cCos)
    (radialTerms9D_bdd c9 c7 c5 c3 cCos)
    (radialLadder9D_vanish c9 c7 c5 c3 cCos)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)
    hA_meas hA_avoid

/-- **Supreme 9D Unit-Distance-Avoiding Density Bound (`m₁(ℝ⁹) ≤ B`) from a Certified Dual Profile**. -/
theorem unitDistanceSupremeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c9 c7 c5 c3 cCos : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c9 c7 c5 c3 cCos cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c9 c7 c5 c3 cCos cuts t) :
    unitDistanceSupremeDensity ≤ B :=
  TruthMines.Core.TorusSpectralDual.unitDistanceSupremeDensity_le_of_radialDual
    rotFrame9D hB (radialTerms9D c9 c7 c5 c3 cCos)
    (radialTerms9D_bdd c9 c7 c5 c3 cCos)
    (radialLadder9D_vanish c9 c7 c5 c3 cCos)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)

end

end TruthMines.UnitDistanceDensity9D
