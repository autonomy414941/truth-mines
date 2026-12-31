module

public import TruthMines.Core.Geometry.TorusSpectralDual
public import TruthMines.Core.Geometry.EuclideanPeriodization
public import TruthMines.Results.UnitDistanceDensity7D.RotationalAverage

/-!
# Torus Parseval Identity, Three-Rung Radial-Derivative Ladder, and Hypermetric Dual Synthesis in `ℝ⁷`

This module instantiates the dimension-generic spectral dual framework in
`TruthMines.Core.Geometry.TorusSpectralDual` at `d = 7` with the `O(7)`-invariant planar frame
`(rotDomain, rot2D, omega7)` and the three-rung spherical Bessel ladder
`omega7 → omega5 → Real.sinc → Real.cos`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity7D

open TruthMines.Core.Geometry.EuclideanPeriodization (torusProj)

noncomputable section

open scoped ComplexConjugate ENNReal TruthMines.Core.Geometry.EuclideanPeriodization
open MeasureTheory Set Filter Topology

/-- Spatial frequency vector `ξ(L, n) = (2π / (L + 2)) * n ∈ ℝ⁷` associated to the torus Fourier
mode `n : Fin 7 → ℤ` at period `L + 2`. -/
abbrev freqVec (L : ℝ) (n : Fin 7 → ℤ) : Space7 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec L n

theorem freqVec_zero (L : ℝ) : freqVec L 0 = 0 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec_zero L

theorem freqVec_ne_zero {L : ℝ} (hL : 0 < L) {n : Fin 7 → ℤ} (hn : n ≠ 0) :
    freqVec L n ≠ 0 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec_ne_zero hL hn

theorem norm_freqVec_pos {L : ℝ} (hL : 0 < L) {n : Fin 7 → ℤ} (hn : n ≠ 0) :
    0 < ‖freqVec L n‖ :=
  TruthMines.Core.Geometry.TorusSpectralDual.norm_freqVec_pos hL hn

/-- Real part of the torus character `mFourier n` at `torusProj ((L + 2)⁻¹ • h)` equals
`cos ⟨freqVec L n, h⟩`. -/
theorem re_mFourier_torusProj_scaled (L : ℝ) (n : Fin 7 → ℤ) (h : Space7) :
    (UnitAddTorus.mFourier n (torusProj ((L + 2)⁻¹ • h))).re =
      Real.cos (inner ℝ (freqVec L n) h) :=
  TruthMines.Core.Geometry.TorusSpectralDual.re_mFourier_torusProj_scaled L n h

/-- Measure-preserving right translation on `UnitAddTorus (Fin 7)`. -/
theorem measurePreserving_torus_add_right (w : UnitAddTorus (Fin 7)) :
    MeasurePreserving (fun u : UnitAddTorus (Fin 7) => u + w) volume volume :=
  TruthMines.Core.Geometry.TorusSpectralDual.measurePreserving_torus_add_right w

/-- Fourier coefficient of a translated function on `UnitAddTorus (Fin 7)`. -/
theorem mFourierCoeff_translate (f : UnitAddTorus (Fin 7) → ℂ)
    (w : UnitAddTorus (Fin 7)) (n : Fin 7 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun u => f (u + w)) n =
      UnitAddTorus.mFourier n w * UnitAddTorus.mFourierCoeff f n :=
  TruthMines.Core.Geometry.TorusSpectralDual.mFourierCoeff_translate f w n

/-- **Torus Parseval Autocorrelation Formula on `(ℝ / ℤ)⁷`**. -/
theorem torus_autocorrelation_hasSum (L : ℝ) {S : Set (UnitAddTorus (Fin 7))}
    (hS : MeasurableSet S) (h : Space7) :
    HasSum
      (fun n : Fin 7 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
          Real.cos (inner ℝ (freqVec L n) h))
      (∫ u : UnitAddTorus (Fin 7),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • h))) :=
  TruthMines.Core.Geometry.TorusSpectralDual.torus_autocorrelation_hasSum L hS h

theorem mFourierCoeff_indicator_zero {S : Set (UnitAddTorus (Fin 7))} :
    UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) 0 =
      ((∫ u : UnitAddTorus (Fin 7), S.indicator (fun _ => (1 : ℝ)) u : ℝ) : ℂ) :=
  TruthMines.Core.Geometry.TorusSpectralDual.mFourierCoeff_indicator_zero

theorem hasSum_sq_mFourierCoeff_indicator {S : Set (UnitAddTorus (Fin 7))} (hS : MeasurableSet S) :
    HasSum
      (fun n : Fin 7 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2)
      (∫ u : UnitAddTorus (Fin 7), S.indicator (fun _ => (1 : ℝ)) u) :=
  TruthMines.Core.Geometry.TorusSpectralDual.hasSum_sq_mFourierCoeff_indicator hS

private abbrev rotFrame7D :
    TruthMines.Core.Geometry.TorusSpectralDual.PlanarRotationFrame 7 (Space7 × Space7) where
  domain := rotDomain
  rot2D := rot2D
  kernel := omega7
  measurableSet_domain := measurableSet_rotDomain
  volume_domain_lt_top := volume_rotDomain_lt_top
  volume_domain_toReal_pos := volume_rotDomain_toReal_pos
  measurable_rot2D := measurable_rot2D
  rot2D_sub p a0 a1 b0 b1 := by unfold rot2D; rw [sub_smul, sub_smul]; abel
  norm_rot2D hp x0 x1 := norm_rot2D hp x0 x1
  setIntegral_cos_inner := setIntegral_rotDomain_cos_inner
  abs_kernel_le_one := abs_omega7_le_one

/-- **Isotropic Plane-Frame Torus Correlation Formula in `ℝ⁷`**:
Integrating the torus autocorrelation over `p ∈ rotDomain` for a planar displacement
`(x₀, x₁) ∈ ℝ²` yields
`(volume rotDomain).toReal * ∑' n, ‖f̂(n)‖² * omega7 (‖freqVec L n‖ * √(x₀² + x₁²))`. -/
theorem isotropic_rot2D_correlation_eq_tsum (L : ℝ) {S : Set (UnitAddTorus (Fin 7))}
    (hS : MeasurableSet S) (x0 x1 : ℝ) :
    (∫ p in rotDomain,
      ∫ u : UnitAddTorus (Fin 7),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ))
            (u + torusProj ((L + 2)⁻¹ • rot2D p x0 x1))) =
      (volume rotDomain).toReal *
        ∑' n : Fin 7 → ℤ,
          ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
            omega7 (‖freqVec L n‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) :=
  rotFrame7D.isotropic_correlation_eq_tsum L hS x0 x1

/-- **Radial Scale-Derivative Transfer along the Spherical Bessel Ladder**. -/
theorem tsum_scale_deriv_transfer
    {w_n : (Fin 7 → ℤ) → ℝ} (hw_nn : ∀ n, 0 ≤ w_n n) (hw_sum : Summable w_n)
    (t_n : (Fin 7 → ℤ) → ℝ)
    {φ ψ : ℝ → ℝ} {k : ℝ} (hk : k ≠ 0)
    (hφ_bdd : ∀ x, |φ x| ≤ 1) (hψ_bdd : ∀ x, |ψ x| ≤ 1)
    (hφ_cont : Continuous φ) (hψ_cont : Continuous ψ)
    (h_deriv : ∀ (t : ℝ) {ρ : ℝ}, ρ ≠ 0 →
      HasDerivAt (fun s : ℝ => φ (s * t)) (k * (ψ (ρ * t) - φ (ρ * t)) / ρ) ρ)
    {η : ℝ} (hη_lt : η < 1 / 2)
    (h_zero : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η), (∑' n : Fin 7 → ℤ, w_n n * φ (ρ * t_n n)) = 0)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Ioo (1 - η) (1 + η)) :
    (∑' n : Fin 7 → ℤ, w_n n * ψ (ρ₀ * t_n n)) = 0 :=
  TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer
    hw_nn hw_sum t_n hk hφ_bdd hψ_bdd hφ_cont hψ_cont h_deriv hη_lt h_zero hρ₀

theorem continuous_omega5 : Continuous omega5 :=
  TruthMines.Core.Geometry.TorusSpectralDual.continuous_of_quadratic_quartic_bounds
    (a := 10) (b := 280) (by norm_num) (by norm_num)
    (show omega5 0 = 1 by simp [omega5])
    omega5_quadratic_quartic_bounds
    (fun h => (hasDerivAt_omega5_ne_zero h).continuousAt)

theorem continuous_omega7 : Continuous omega7 :=
  TruthMines.Core.Geometry.TorusSpectralDual.continuous_of_quadratic_quartic_bounds
    (a := 14) (b := 504) (by norm_num) (by norm_num)
    omega7_zero
    omega7_quadratic_quartic_bounds
    (fun h => (hasDerivAt_omega7_ne_zero h).continuousAt)

/-! ## Planar Integer Hypermetric Cuts in `ℝ⁷` -/

/-- An integer hypermetric cut supported on a finite planar configuration `pts : Fin arity → ℝ × ℝ`
with integer weights `b : Fin arity → ℤ` and nonnegative dual multiplier `weight ≥ 0`, representing
the universal Boolean inequality `(1 / 2) * S * (S - 1) ≥ 0` (`S = ∑_{x_i = 1} b_i ∈ ℤ`). -/
abbrev PlanarHypermetricCut : Type :=
  TruthMines.Core.Geometry.TorusSpectralDual.PlanarHypermetricCut

/-- Pairwise quadratic matrix entry `Q_{i, j}` of the hypermetric cut `(1/2) * S * (S - 1)`:
`(b_i^2 - b_i) / 2` on the diagonal `i = j` and `(b_i * b_j) / 2` off the diagonal `i ≠ j`. -/
def PlanarHypermetricCut.coeff (C : PlanarHypermetricCut) (i j : Fin C.arity) : ℝ :=
  if i = j then ((C.b i : ℝ) ^ 2 - (C.b i : ℝ)) / 2
  else ((C.b i : ℝ) * (C.b j : ℝ)) / 2

/-- Pairwise Euclidean distance between planar vertices `pts i` and `pts j`. -/
def PlanarHypermetricCut.pairDist (C : PlanarHypermetricCut) (i j : Fin C.arity) : ℝ :=
  Real.sqrt (((C.pts j).1 - (C.pts i).1) ^ 2 + ((C.pts j).2 - (C.pts i).2) ^ 2)

/-- Pointwise nonnegativity of the quadratic form `∑_{i, j} Q_{i, j} x_i x_j` on `{0, 1}`-valued
vectors `x : Fin C.arity → ℝ`. -/
theorem PlanarHypermetricCut.pointwise_nonneg (C : PlanarHypermetricCut)
    (x : Fin C.arity → ℝ) (hx : ∀ i, x i = 0 ∨ x i = 1) :
    0 ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity, C.coeff i j * (x i * x j) :=
  TruthMines.Core.Geometry.TorusSpectralDual.PlanarHypermetricCut.pointwise_nonneg C x hx

/-- Radial spectral response `∑_{i, j} Q_{i, j} * omega7 (pairDist i j * t)` at frequency `t`. -/
def PlanarHypermetricCut.response (C : PlanarHypermetricCut) (t : ℝ) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity, C.coeff i j * omega7 (C.pairDist i j * t)

theorem PlanarHypermetricCut.abs_response_le (C : PlanarHypermetricCut) (t : ℝ) :
    |C.response t| ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j| :=
  C.abs_responseOf_le abs_omega7_le_one t

/-- Spectral nonnegativity of any planar integer hypermetric cut averaged over `(p, u) ∈ rotDomain × 𝕋⁷`. -/
theorem planarHypermetricCut_spectral_nonneg (L : ℝ) {S : Set (UnitAddTorus (Fin 7))}
    (hS : MeasurableSet S) (C : PlanarHypermetricCut) :
    0 ≤ ∑' n : Fin 7 → ℤ,
      ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
        C.response ‖freqVec L n‖ :=
  rotFrame7D.planarHypermetricCut_spectral_nonneg L hS C

/-! ## Dual Spectral Profile `dualProfile` and Master Density Theorem -/

/-- The 7D dual spectral profile `H(t)` combining the objective constant `B`, the four radial
derivative multipliers `(c7, c5, c3, cCos)` on `(omega7, omega5, Real.sinc, Real.cos)`, and a
list of planar integer hypermetric cuts. -/
def dualProfile (B c7 c5 c3 cCos : ℝ) (cuts : List PlanarHypermetricCut) (t : ℝ) : ℝ :=
  B + c7 * omega7 t + c5 * omega5 t + c3 * Real.sinc t + cCos * Real.cos t -
    (cuts.map fun C => C.weight * C.response t).sum

private abbrev radialTerms7D (c7 c5 c3 cCos : ℝ) : List (ℝ × (ℝ → ℝ)) :=
  [(c7, omega7), (c5, omega5), (c3, Real.sinc), (cCos, Real.cos)]

private theorem dualProfile_eq_radialDualProfile (B c7 c5 c3 cCos : ℝ)
    (cuts : List PlanarHypermetricCut) (t : ℝ) :
    dualProfile B c7 c5 c3 cCos cuts t =
      TruthMines.Core.Geometry.TorusSpectralDual.radialDualProfile
        B (radialTerms7D c7 c5 c3 cCos) omega7 cuts t := by
  unfold dualProfile TruthMines.Core.Geometry.TorusSpectralDual.radialDualProfile radialTerms7D
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hcuts : (cuts.map fun C => C.weight * C.response t) =
      cuts.map fun C => C.weight * C.responseOf omega7 t := rfl
  rw [hcuts]
  ring

private theorem radialTerms7D_bdd (c7 c5 c3 cCos : ℝ) :
    ∀ p ∈ radialTerms7D c7 c5 c3 cCos, ∀ x, |p.2 x| ≤ 1 := by
  intro p hp x
  simp only [radialTerms7D, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact abs_omega7_le_one x
  · exact abs_omega5_le_one x
  · exact Real.abs_sinc_le_one x
  · exact Real.abs_cos_le_one x

private theorem radialLadder7D_vanish (c7 c5 c3 cCos : ℝ)
    {w_n t_n : (Fin 7 → ℤ) → ℝ} {η : ℝ}
    (hw_nn : ∀ n, 0 ≤ w_n n) (hw_sum : Summable w_n)
    (hη_pos : 0 < η) (hη_lt : η < 1 / 2)
    (h_om7_band : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : Fin 7 → ℤ, w_n n * omega7 (ρ * t_n n)) = 0) :
    ∀ p ∈ radialTerms7D c7 c5 c3 cCos, (∑' n : Fin 7 → ℤ, w_n n * p.2 (t_n n)) = 0 := by
  have h_om5_band := TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (5 : ℝ) ≠ 0)
    abs_omega7_le_one abs_omega5_le_one continuous_omega7 continuous_omega5
    (fun t _ hne => hasDerivAt_omega7_scale t hne) hη_lt h_om7_band
  have h_sinc_band := TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (3 : ℝ) ≠ 0)
    abs_omega5_le_one Real.abs_sinc_le_one continuous_omega5 Real.continuous_sinc
    (fun t _ hne => hasDerivAt_omega5_scale t hne) hη_lt h_om5_band
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 - η) (1 + η) := ⟨by linarith, by linarith⟩
  intro p hp
  simp only [radialTerms7D, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · simpa using h_om7_band 1 h1_mem
  · simpa using h_om5_band 1 h1_mem
  · simpa using h_sinc_band 1 h1_mem
  · have h := tsum_scale_deriv_transfer hw_nn hw_sum t_n one_ne_zero
      Real.abs_sinc_le_one Real.abs_cos_le_one Real.continuous_sinc Real.continuous_cos
      (fun t _ hne => by simpa [one_mul] using hasDerivAt_sinc_scale t hne)
      hη_lt h_sinc_band h1_mem
    simpa using h

theorem abs_dualProfile_le (B c7 c5 c3 cCos : ℝ) (cuts : List PlanarHypermetricCut) (t : ℝ) :
    |dualProfile B c7 c5 c3 cCos cuts t| ≤
      |B| + |c7| + |c5| + |c3| + |cCos| +
        (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum := by
  rw [dualProfile_eq_radialDualProfile]
  refine (TruthMines.Core.Geometry.TorusSpectralDual.abs_radialDualProfile_le
    B (radialTerms7D c7 c5 c3 cCos) omega7 cuts
    (radialTerms7D_bdd c7 c5 c3 cCos) abs_omega7_le_one t).trans_eq ?_
  simp only [radialTerms7D, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hcuts : (cuts.map fun C : PlanarHypermetricCut =>
        C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity,
          |TruthMines.Core.Geometry.TorusSpectralDual.PlanarHypermetricCut.coeff C i j|).sum =
      (cuts.map fun C : PlanarHypermetricCut =>
        C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum := rfl
  rw [hcuts]
  ring

/-- **Master Spectral Dual Volume Bound for Compact Unit-Distance-Avoiding Sets in `ℝ⁷`**. -/
theorem compact_volume_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c7 c5 c3 cCos : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c7 c5 c3 cCos cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c7 c5 c3 cCos cuts t)
    {L : ℝ} (hL : 0 < L) {K : Set Space7}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L) (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ B * (L + 2) ^ 7 :=
  TruthMines.Core.Geometry.TorusSpectralDual.compact_volume_le_of_radialDual
    rotFrame7D hB (radialTerms7D c7 c5 c3 cCos)
    (radialTerms7D_bdd c7 c5 c3 cCos)
    (radialLadder7D_vanish c7 c5 c3 cCos)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)
    hL hK_comp hK_cube hK_avoid

/-- **Measurable Set Upper Density Bound in `ℝ⁷` from a Certified Dual Profile**. -/
theorem upperCubeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c7 c5 c3 cCos : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c7 c5 c3 cCos cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c7 c5 c3 cCos cuts t)
    {A : Set Space7} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  TruthMines.Core.Geometry.TorusSpectralDual.upperCubeDensity_le_of_radialDual
    rotFrame7D hB (radialTerms7D c7 c5 c3 cCos)
    (radialTerms7D_bdd c7 c5 c3 cCos)
    (radialLadder7D_vanish c7 c5 c3 cCos)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)
    hA_meas hA_avoid

/-- **Supreme 7D Unit-Distance-Avoiding Density Bound (`m₁(ℝ⁷) ≤ B`) from a Certified Dual Profile**. -/
theorem unitDistanceSupremeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c7 c5 c3 cCos : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c7 c5 c3 cCos cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c7 c5 c3 cCos cuts t) :
    unitDistanceSupremeDensity ≤ B :=
  TruthMines.Core.Geometry.TorusSpectralDual.unitDistanceSupremeDensity_le_of_radialDual
    rotFrame7D hB (radialTerms7D c7 c5 c3 cCos)
    (radialTerms7D_bdd c7 c5 c3 cCos)
    (radialLadder7D_vanish c7 c5 c3 cCos)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)

end

end TruthMines.Results.UnitDistanceDensity7D
