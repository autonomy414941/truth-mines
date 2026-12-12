import TruthMines.Core.TorusSpectralDual
import TruthMines.UnitDistanceDensityThirteenDim.Periodization
import TruthMines.UnitDistanceDensityThirteenDim.RotationalAverage

/-!
# Torus Parseval Identity, Six-Rung Radial-Derivative Ladder, and Hypermetric Dual Synthesis in `ℝ¹³`

This module instantiates the dimension-generic spectral dual framework in
`TruthMines.Core.TorusSpectralDual` at `d = 13` with the `O(13)`-invariant planar frame
`(rotDomain, rotTwoDim, omegaThirteen)` on `B¹³ × B¹³` (periodized volume `(volume K).toReal / (L + 2)¹³`)
and the six-rung spherical Bessel ladder
`omegaThirteen → omegaEleven → omegaNine → omegaSeven → omegaFive → Real.sinc → Real.cos`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensityThirteenDim

noncomputable section

open scoped ComplexConjugate ENNReal TruthMines.Core.EuclideanPeriodization
open MeasureTheory Set Filter Topology

/-- Spatial frequency vector `ξ(L, n) = (2π / (L + 2)) * n ∈ ℝ¹³` associated to the torus Fourier
mode `n : Fin 13 → ℤ` at period `L + 2`. -/
abbrev freqVec (L : ℝ) (n : Fin 13 → ℤ) : SpaceThirteen :=
  TruthMines.Core.TorusSpectralDual.freqVec L n

theorem freqVec_zero (L : ℝ) : freqVec L 0 = 0 :=
  TruthMines.Core.TorusSpectralDual.freqVec_zero L

theorem freqVec_ne_zero {L : ℝ} (hL : 0 < L) {n : Fin 13 → ℤ} (hn : n ≠ 0) :
    freqVec L n ≠ 0 :=
  TruthMines.Core.TorusSpectralDual.freqVec_ne_zero hL hn

theorem norm_freqVec_pos {L : ℝ} (hL : 0 < L) {n : Fin 13 → ℤ} (hn : n ≠ 0) :
    0 < ‖freqVec L n‖ :=
  TruthMines.Core.TorusSpectralDual.norm_freqVec_pos hL hn

/-- Real part of the torus character `mFourier n` at `torusProj ((L + 2)⁻¹ • h)` equals
`cos ⟨freqVec L n, h⟩`. -/
theorem re_mFourier_torusProj_scaled (L : ℝ) (n : Fin 13 → ℤ) (h : SpaceThirteen) :
    (UnitAddTorus.mFourier n (torusProj ((L + 2)⁻¹ • h))).re =
      Real.cos (inner ℝ (freqVec L n) h) :=
  TruthMines.Core.TorusSpectralDual.re_mFourier_torusProj_scaled L n h

/-- Measure-preserving right translation on `UnitAddTorus (Fin 13)`. -/
theorem measurePreserving_torus_add_right (w : UnitAddTorus (Fin 13)) :
    MeasurePreserving (fun u : UnitAddTorus (Fin 13) => u + w) volume volume :=
  TruthMines.Core.TorusSpectralDual.measurePreserving_torus_add_right w

/-- Fourier coefficient of a translated function on `UnitAddTorus (Fin 13)`. -/
theorem mFourierCoeff_translate (f : UnitAddTorus (Fin 13) → ℂ)
    (w : UnitAddTorus (Fin 13)) (n : Fin 13 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun u => f (u + w)) n =
      UnitAddTorus.mFourier n w * UnitAddTorus.mFourierCoeff f n :=
  TruthMines.Core.TorusSpectralDual.mFourierCoeff_translate f w n

/-- **Torus Parseval Autocorrelation Formula on `(ℝ / ℤ)¹³`**. -/
theorem torus_autocorrelation_hasSum (L : ℝ) {S : Set (UnitAddTorus (Fin 13))}
    (hS : MeasurableSet S) (h : SpaceThirteen) :
    HasSum
      (fun n : Fin 13 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
          Real.cos (inner ℝ (freqVec L n) h))
      (∫ u : UnitAddTorus (Fin 13),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • h))) :=
  TruthMines.Core.TorusSpectralDual.torus_autocorrelation_hasSum L hS h

theorem mFourierCoeff_indicator_zero {S : Set (UnitAddTorus (Fin 13))} :
    UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) 0 =
      ((∫ u : UnitAddTorus (Fin 13), S.indicator (fun _ => (1 : ℝ)) u : ℝ) : ℂ) :=
  TruthMines.Core.TorusSpectralDual.mFourierCoeff_indicator_zero

theorem hasSum_sq_mFourierCoeff_indicator {S : Set (UnitAddTorus (Fin 13))} (hS : MeasurableSet S) :
    HasSum
      (fun n : Fin 13 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2)
      (∫ u : UnitAddTorus (Fin 13), S.indicator (fun _ => (1 : ℝ)) u) :=
  TruthMines.Core.TorusSpectralDual.hasSum_sq_mFourierCoeff_indicator hS

private abbrev rotFrameThirteenDim :
    TruthMines.Core.TorusSpectralDual.PlanarRotationFrame 13 (SpaceThirteen × SpaceThirteen) where
  domain := rotDomain
  rot2D := rotTwoDim
  kernel := omegaThirteen
  measurableSet_domain := measurableSet_rotDomain
  volume_domain_lt_top := volume_rotDomain_lt_top
  volume_domain_toReal_pos := volume_rotDomain_toReal_pos
  measurable_rot2D := measurable_rotTwoDim
  rot2D_sub p a0 a1 b0 b1 := by unfold rotTwoDim; rw [sub_smul, sub_smul]; abel
  norm_rot2D hp x0 x1 := norm_rotTwoDim hp x0 x1
  setIntegral_cos_inner := setIntegral_rotDomain_cos_inner
  abs_kernel_le_one := abs_omegaThirteen_le_one

/-- **Isotropic Plane-Frame Torus Correlation Formula in `ℝ¹³`**:
Integrating the torus autocorrelation over `p ∈ rotDomain` for a planar displacement
`(x₀, x₁) ∈ ℝ²` yields
`(volume rotDomain).toReal * ∑' n, ‖f̂(n)‖² * omegaThirteen (‖freqVec L n‖ * √(x₀² + x₁²))`. -/
theorem isotropic_rotTwoDim_correlation_eq_tsum (L : ℝ) {S : Set (UnitAddTorus (Fin 13))}
    (hS : MeasurableSet S) (x0 x1 : ℝ) :
    (∫ p in rotDomain,
      ∫ u : UnitAddTorus (Fin 13),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ))
            (u + torusProj ((L + 2)⁻¹ • rotTwoDim p x0 x1))) =
      (volume rotDomain).toReal *
        ∑' n : Fin 13 → ℤ,
          ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
            omegaThirteen (‖freqVec L n‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) :=
  rotFrameThirteenDim.isotropic_correlation_eq_tsum L hS x0 x1

/-- **Radial Scale-Derivative Transfer along the Spherical Bessel Ladder**. -/
theorem tsum_scale_deriv_transfer
    {w_n : (Fin 13 → ℤ) → ℝ} (hw_nn : ∀ n, 0 ≤ w_n n) (hw_sum : Summable w_n)
    (t_n : (Fin 13 → ℤ) → ℝ)
    {φ ψ : ℝ → ℝ} {k : ℝ} (hk : k ≠ 0)
    (hφ_bdd : ∀ x, |φ x| ≤ 1) (hψ_bdd : ∀ x, |ψ x| ≤ 1)
    (hφ_cont : Continuous φ) (hψ_cont : Continuous ψ)
    (h_deriv : ∀ (t : ℝ) {ρ : ℝ}, ρ ≠ 0 →
      HasDerivAt (fun s : ℝ => φ (s * t)) (k * (ψ (ρ * t) - φ (ρ * t)) / ρ) ρ)
    {η : ℝ} (hη_lt : η < 1 / 2)
    (h_zero : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η), (∑' n : Fin 13 → ℤ, w_n n * φ (ρ * t_n n)) = 0)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Ioo (1 - η) (1 + η)) :
    (∑' n : Fin 13 → ℤ, w_n n * ψ (ρ₀ * t_n n)) = 0 :=
  TruthMines.Core.TorusSpectralDual.tsum_scale_deriv_transfer
    hw_nn hw_sum t_n hk hφ_bdd hψ_bdd hφ_cont hψ_cont h_deriv hη_lt h_zero hρ₀

/-! ## Planar Integer Hypermetric Cuts in `ℝ¹³` -/

/-- An integer hypermetric cut supported on a finite planar configuration `pts : Fin arity → ℝ × ℝ`
with integer weights `b : Fin arity → ℤ` and nonnegative dual multiplier `weight ≥ 0`, representing
the universal Boolean inequality `(1 / 2) * S * (S - 1) ≥ 0` (`S = ∑_{x_i = 1} b_i ∈ ℤ`). -/
abbrev PlanarHypermetricCut : Type :=
  TruthMines.Core.TorusSpectralDual.PlanarHypermetricCut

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
  TruthMines.Core.TorusSpectralDual.PlanarHypermetricCut.pointwise_nonneg C x hx

/-- Radial spectral response `∑_{i, j} Q_{i, j} * omegaThirteen (pairDist i j * t)` at frequency `t`. -/
def PlanarHypermetricCut.response (C : PlanarHypermetricCut) (t : ℝ) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity, C.coeff i j * omegaThirteen (C.pairDist i j * t)

theorem PlanarHypermetricCut.abs_response_le (C : PlanarHypermetricCut) (t : ℝ) :
    |C.response t| ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j| :=
  C.abs_responseOf_le abs_omegaThirteen_le_one t

/-- Spectral nonnegativity of any planar integer hypermetric cut averaged over `(p, u) ∈ rotDomain × 𝕋¹³`. -/
theorem planarHypermetricCut_spectral_nonneg (L : ℝ) {S : Set (UnitAddTorus (Fin 13))}
    (hS : MeasurableSet S) (C : PlanarHypermetricCut) :
    0 ≤ ∑' n : Fin 13 → ℤ,
      ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
        C.response ‖freqVec L n‖ :=
  rotFrameThirteenDim.planarHypermetricCut_spectral_nonneg L hS C

/-! ## Dual Spectral Profile `dualProfile` and Master Density Theorem in `ℝ¹³` -/

/-- The 13D dual spectral profile `H(t)` combining the objective constant `B`, the seven radial
derivative multipliers `(cThirteen, cEleven, cNine, cSeven, cFive, cThree, cCos)` on
`(omegaThirteen, omegaEleven, omegaNine, omegaSeven, omegaFive, Real.sinc, Real.cos)`,
and a list of planar integer hypermetric cuts. -/
def dualProfile (B cThirteen cEleven cNine cSeven cFive cThree cCos : ℝ)
    (cuts : List PlanarHypermetricCut) (t : ℝ) : ℝ :=
  B + cThirteen * omegaThirteen t + cEleven * omegaEleven t + cNine * omegaNine t +
    cSeven * omegaSeven t + cFive * omegaFive t + cThree * Real.sinc t + cCos * Real.cos t -
    (cuts.map fun C => C.weight * C.response t).sum

private abbrev radialTermsThirteenDim (cThirteen cEleven cNine cSeven cFive cThree cCos : ℝ) :
    List (ℝ × (ℝ → ℝ)) :=
  [(cThirteen, omegaThirteen), (cEleven, omegaEleven), (cNine, omegaNine),
   (cSeven, omegaSeven), (cFive, omegaFive), (cThree, Real.sinc), (cCos, Real.cos)]

private theorem dualProfile_eq_radialDualProfile
    (B cThirteen cEleven cNine cSeven cFive cThree cCos : ℝ)
    (cuts : List PlanarHypermetricCut) (t : ℝ) :
    dualProfile B cThirteen cEleven cNine cSeven cFive cThree cCos cuts t =
      TruthMines.Core.TorusSpectralDual.radialDualProfile
        B (radialTermsThirteenDim cThirteen cEleven cNine cSeven cFive cThree cCos)
        omegaThirteen cuts t := by
  unfold dualProfile TruthMines.Core.TorusSpectralDual.radialDualProfile radialTermsThirteenDim
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hcuts : (cuts.map fun C => C.weight * C.response t) =
      cuts.map fun C => C.weight * C.responseOf omegaThirteen t := rfl
  rw [hcuts]
  ring

private theorem radialTermsThirteenDim_bdd (cThirteen cEleven cNine cSeven cFive cThree cCos : ℝ) :
    ∀ p ∈ radialTermsThirteenDim cThirteen cEleven cNine cSeven cFive cThree cCos,
      ∀ x, |p.2 x| ≤ 1 := by
  intro p hp x
  simp only [radialTermsThirteenDim, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact abs_omegaThirteen_le_one x
  · exact abs_omegaEleven_le_one x
  · exact abs_omegaNine_le_one x
  · exact abs_omegaSeven_le_one x
  · exact abs_omegaFive_le_one x
  · exact Real.abs_sinc_le_one x
  · exact Real.abs_cos_le_one x

private theorem radialLadderThirteenDim_vanish
    (cThirteen cEleven cNine cSeven cFive cThree cCos : ℝ)
    {w_n t_n : (Fin 13 → ℤ) → ℝ} {η : ℝ}
    (hw_nn : ∀ n, 0 ≤ w_n n) (hw_sum : Summable w_n)
    (_hη_pos : 0 < η) (hη_lt : η < 1 / 2)
    (h_omThirteen_band : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : Fin 13 → ℤ, w_n n * omegaThirteen (ρ * t_n n)) = 0) :
    ∀ p ∈ radialTermsThirteenDim cThirteen cEleven cNine cSeven cFive cThree cCos,
      (∑' n : Fin 13 → ℤ, w_n n * p.2 (t_n n)) = 0 := by
  have h_omEleven_band := TruthMines.Core.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (11 : ℝ) ≠ 0)
    abs_omegaThirteen_le_one abs_omegaEleven_le_one continuous_omegaThirteen continuous_omegaEleven
    (fun t _ hne => hasDerivAt_omegaThirteen_scale t hne) hη_lt h_omThirteen_band
  have h_omNine_band := TruthMines.Core.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (9 : ℝ) ≠ 0)
    abs_omegaEleven_le_one abs_omegaNine_le_one continuous_omegaEleven continuous_omegaNine
    (fun t _ hne => hasDerivAt_omegaEleven_scale t hne) hη_lt h_omEleven_band
  have h_omSeven_band := TruthMines.Core.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (7 : ℝ) ≠ 0)
    abs_omegaNine_le_one abs_omegaSeven_le_one continuous_omegaNine continuous_omegaSeven
    (fun t _ hne => hasDerivAt_omegaNine_scale t hne) hη_lt h_omNine_band
  have h_omFive_band := TruthMines.Core.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (5 : ℝ) ≠ 0)
    abs_omegaSeven_le_one abs_omegaFive_le_one continuous_omegaSeven continuous_omegaFive
    (fun t _ hne => hasDerivAt_omegaSeven_scale t hne) hη_lt h_omSeven_band
  have h_sinc_band := TruthMines.Core.TorusSpectralDual.tsum_scale_deriv_transfer_band
    hw_nn hw_sum t_n (by norm_num : (3 : ℝ) ≠ 0)
    abs_omegaFive_le_one Real.abs_sinc_le_one continuous_omegaFive Real.continuous_sinc
    (fun t _ hne => hasDerivAt_omegaFive_scale t hne) hη_lt h_omFive_band
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 - η) (1 + η) := ⟨by linarith, by linarith⟩
  intro p hp
  simp only [radialTermsThirteenDim, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using h_omThirteen_band 1 h1_mem
  · simpa using h_omEleven_band 1 h1_mem
  · simpa using h_omNine_band 1 h1_mem
  · simpa using h_omSeven_band 1 h1_mem
  · simpa using h_omFive_band 1 h1_mem
  · simpa using h_sinc_band 1 h1_mem
  · have h := tsum_scale_deriv_transfer hw_nn hw_sum t_n one_ne_zero
      Real.abs_sinc_le_one Real.abs_cos_le_one Real.continuous_sinc Real.continuous_cos
      (fun t _ hne => by simpa [one_mul] using hasDerivAt_sinc_scale t hne)
      hη_lt h_sinc_band h1_mem
    simpa using h

theorem abs_dualProfile_le
    (B cThirteen cEleven cNine cSeven cFive cThree cCos : ℝ)
    (cuts : List PlanarHypermetricCut) (t : ℝ) :
    |dualProfile B cThirteen cEleven cNine cSeven cFive cThree cCos cuts t| ≤
      |B| + |cThirteen| + |cEleven| + |cNine| + |cSeven| + |cFive| + |cThree| + |cCos| +
        (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum := by
  rw [dualProfile_eq_radialDualProfile]
  refine (TruthMines.Core.TorusSpectralDual.abs_radialDualProfile_le
    B (radialTermsThirteenDim cThirteen cEleven cNine cSeven cFive cThree cCos) omegaThirteen cuts
    (radialTermsThirteenDim_bdd cThirteen cEleven cNine cSeven cFive cThree cCos)
    abs_omegaThirteen_le_one t).trans_eq ?_
  simp only [radialTermsThirteenDim, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hcuts : (cuts.map fun C : PlanarHypermetricCut =>
        C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity,
          |TruthMines.Core.TorusSpectralDual.PlanarHypermetricCut.coeff C i j|).sum =
      (cuts.map fun C : PlanarHypermetricCut =>
        C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum := rfl
  rw [hcuts]
  ring

/-- **Master Spectral Dual Volume Bound for Compact Unit-Distance-Avoiding Sets in `ℝ¹³`**. -/
theorem compact_volume_le_of_dualProfile
    {B : ℝ} (hB : 0 ≤ B)
    (cThirteen cEleven cNine cSeven cFive cThree cCos : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B cThirteen cEleven cNine cSeven cFive cThree cCos cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B cThirteen cEleven cNine cSeven cFive cThree cCos cuts t)
    {L : ℝ} (hL : 0 < L) {K : Set SpaceThirteen}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L) (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ B * (L + 2) ^ 13 :=
  TruthMines.Core.TorusSpectralDual.compact_volume_le_of_radialDual
    rotFrameThirteenDim hB
    (radialTermsThirteenDim cThirteen cEleven cNine cSeven cFive cThree cCos)
    (radialTermsThirteenDim_bdd cThirteen cEleven cNine cSeven cFive cThree cCos)
    (radialLadderThirteenDim_vanish cThirteen cEleven cNine cSeven cFive cThree cCos)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)
    hL hK_comp hK_cube hK_avoid

/-- **Measurable Set Upper Density Bound in `ℝ¹³` from a Certified Dual Profile**. -/
theorem upperCubeDensity_le_of_dualProfile
    {B : ℝ} (hB : 0 ≤ B)
    (cThirteen cEleven cNine cSeven cFive cThree cCos : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B cThirteen cEleven cNine cSeven cFive cThree cCos cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B cThirteen cEleven cNine cSeven cFive cThree cCos cuts t)
    {A : Set SpaceThirteen} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  TruthMines.Core.TorusSpectralDual.upperCubeDensity_le_of_radialDual
    rotFrameThirteenDim hB
    (radialTermsThirteenDim cThirteen cEleven cNine cSeven cFive cThree cCos)
    (radialTermsThirteenDim_bdd cThirteen cEleven cNine cSeven cFive cThree cCos)
    (radialLadderThirteenDim_vanish cThirteen cEleven cNine cSeven cFive cThree cCos)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)
    hA_meas hA_avoid

/-- **Supreme 13D Unit-Distance-Avoiding Density Bound (`m₁(ℝ¹³) ≤ B`) from a Certified Dual Profile**. -/
theorem unitDistanceSupremeDensity_le_of_dualProfile
    {B : ℝ} (hB : 0 ≤ B)
    (cThirteen cEleven cNine cSeven cFive cThree cCos : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B cThirteen cEleven cNine cSeven cFive cThree cCos cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B cThirteen cEleven cNine cSeven cFive cThree cCos cuts t) :
    unitDistanceSupremeDensity ≤ B :=
  TruthMines.Core.TorusSpectralDual.unitDistanceSupremeDensity_le_of_radialDual
    rotFrameThirteenDim hB
    (radialTermsThirteenDim cThirteen cEleven cNine cSeven cFive cThree cCos)
    (radialTermsThirteenDim_bdd cThirteen cEleven cNine cSeven cFive cThree cCos)
    (radialLadderThirteenDim_vanish cThirteen cEleven cNine cSeven cFive cThree cCos)
    cuts
    (by simpa [dualProfile_eq_radialDualProfile] using h_zero)
    (fun t ht => by simpa [dualProfile_eq_radialDualProfile] using h_pos t ht)

end

end TruthMines.UnitDistanceDensityThirteenDim
