module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TruthMines.Core.Geometry.EuclideanPeriodization

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimension-Generic Torus Parseval Autocorrelation, Scale-Derivative Transfer, and Spectral Dual

This module provides the dimension-parameterized (`d : ℕ`) Fourier-analytic dual framework for
compact unit-distance-avoiding sets in `ℝ^d`:

1. Multidimensional torus Fourier analysis on `UnitAddTorus (Fin d)`:
   spatial frequency vectors `freqVec L n = (2π / (L + 2)) • n ∈ ℝ^d`, character evaluation
   `re_mFourier_torusProj_scaled`, translation covariance `mFourierCoeff_translate`, and
   the Parseval autocorrelation identity `torus_autocorrelation_hasSum`.
2. Analytic transfer lemmas:
   * `tsum_scale_deriv_transfer` (over any index type `ι`), propagating vanishing radial
     Fourier series along differential relations `d/dρ φ(ρ t) = k * (ψ(ρ t) - φ(ρ t)) / ρ`
     on a thickened band `(1 - η, 1 + η)`.
   * `continuous_of_quadratic_quartic_bounds`, deducing global continuity at `0` from
     quadratic-quartic envelopes `1 - x²/a ≤ f x ≤ 1 - x²/a + x⁴/b`.
3. `PlanarRotationFrame d Ω` and `PlanarHypermetricCut`:
   any measure space `(Ω, volume)` with an isotropic planar frame `rot2D : Ω → ℝ → ℝ → Space d`
   averaging `cos ⟨ξ, rot2D p x₀ x₁⟩` to `kernel (‖ξ‖ * √(x₀² + x₁²))` induces:
   * isotropic torus correlation evaluation (`PlanarRotationFrame.isotropic_correlation_eq_tsum`),
   * band vanishing `∑' n, ‖f̂(n)‖² * kernel (ρ ‖ξ(n)‖) = 0` (`PlanarRotationFrame.kernel_band_eq_zero`),
   * spectral nonnegativity of arbitrary planar integer hypermetric cuts
     (`PlanarRotationFrame.planarHypermetricCut_spectral_nonneg` and
     `PlanarRotationFrame.planarHypermetricCutList_spectral_nonneg`).
4. General spectral dual volume and density bounds (`d : ℕ`):
   * `compact_volume_le_of_spectralDual` for any bounded radial profile `H : ℝ → ℝ`,
   * `radialDualProfile`, `abs_radialDualProfile_le`, `compact_volume_le_of_radialDual`,
     `upperCubeDensity_le_of_radialDual`, and `unitDistanceSupremeDensity_le_of_radialDual`.
-/

@[expose] public section

namespace TruthMines.Core.Geometry.TorusSpectralDual

noncomputable section

open scoped ComplexConjugate ENNReal TruthMines.Core.Geometry.EuclideanPeriodization
open MeasureTheory Set Filter Topology TruthMines.Core.Geometry.EuclideanPeriodization

/-! ## Multidimensional Torus Fourier Modes and Parseval Autocorrelation -/

/-- Spatial frequency vector `ξ(L, n) = (2π / (L + 2)) * n ∈ ℝ^d` associated to the torus Fourier
mode `n : Fin d → ℤ` at period `L + 2`. -/
def freqVec {d : ℕ} (L : ℝ) (n : Fin d → ℤ) : Space d :=
  WithLp.toLp 2 (fun i : Fin d => (2 * Real.pi / (L + 2)) * (n i : ℝ))

theorem freqVec_zero {d : ℕ} (L : ℝ) : freqVec (d := d) L 0 = 0 := by
  ext i
  simp [freqVec]

theorem freqVec_ne_zero {d : ℕ} {L : ℝ} (hL : 0 < L) {n : Fin d → ℤ} (hn : n ≠ 0) :
    freqVec L n ≠ 0 := by
  have hP : 0 < L + 2 := by linarith
  have hc : 2 * Real.pi / (L + 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hP.ne'
  intro hzero
  apply hn
  ext i
  have hi : (2 * Real.pi / (L + 2)) * (n i : ℝ) = 0 := by
    simpa [freqVec] using congr_arg (fun v : Space d => v i) hzero
  have hni : (n i : ℝ) = 0 := (mul_eq_zero.mp hi).resolve_left hc
  exact_mod_cast hni

theorem norm_freqVec_pos {d : ℕ} {L : ℝ} (hL : 0 < L) {n : Fin d → ℤ} (hn : n ≠ 0) :
    0 < ‖freqVec L n‖ :=
  norm_pos_iff.mpr (freqVec_ne_zero hL hn)

/-- The torus character `mFourier n` at `torusProj ((L + 2)⁻¹ • h)` equals
`exp (i ⟨freqVec L n, h⟩)`. -/
theorem mFourier_torusProj_scaled {d : ℕ} (L : ℝ) (n : Fin d → ℤ) (h : Space d) :
    UnitAddTorus.mFourier n (torusProj ((L + 2)⁻¹ • h)) =
      Complex.exp (↑(inner ℝ (freqVec L n) h) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusProj_apply,
    PiLp.smul_apply, smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one,
    ← Complex.exp_sum]
  rw [PiLp.inner_apply]
  congr 1
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  dsimp only [freqVec]
  push_cast
  ring

/-- Real part of the torus character `mFourier n` at `torusProj ((L + 2)⁻¹ • h)` equals
`cos ⟨freqVec L n, h⟩`. -/
theorem re_mFourier_torusProj_scaled {d : ℕ} (L : ℝ) (n : Fin d → ℤ) (h : Space d) :
    (UnitAddTorus.mFourier n (torusProj ((L + 2)⁻¹ • h))).re =
      Real.cos (inner ℝ (freqVec L n) h) := by
  rw [mFourier_torusProj_scaled, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

/-- Measure-preserving right translation on `UnitAddTorus (Fin d)`. -/
theorem measurePreserving_torus_add_right {d : ℕ} (w : UnitAddTorus (Fin d)) :
    MeasurePreserving (fun u : UnitAddTorus (Fin d) => u + w) volume volume := by
  have hfun : (fun u : UnitAddTorus (Fin d) => u + w) = fun u i => u i + w i := rfl
  rw [hfun]
  exact measurePreserving_pi _ _ fun i =>
    measurePreserving_add_right (volume : Measure UnitAddCircle) (w i)

/-- Fourier coefficient of a translated function on `UnitAddTorus (Fin d)`. -/
theorem mFourierCoeff_translate {d : ℕ} (f : UnitAddTorus (Fin d) → ℂ)
    (w : UnitAddTorus (Fin d)) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun u => f (u + w)) n =
      UnitAddTorus.mFourier n w * UnitAddTorus.mFourierCoeff f n := by
  unfold UnitAddTorus.mFourierCoeff
  have hmp := measurePreserving_torus_add_right w
  have hemb : MeasurableEmbedding (fun u : UnitAddTorus (Fin d) => u + w) :=
    (Homeomorph.addRight w).measurableEmbedding
  have hcomp := hmp.integral_comp hemb (fun v : UnitAddTorus (Fin d) =>
    UnitAddTorus.mFourier (-n) (v - w) • f v)
  simp only [add_sub_cancel_right] at hcomp
  rw [hcomp]
  have hchar : ∀ v : UnitAddTorus (Fin d),
      UnitAddTorus.mFourier (-n) (v - w) • f v =
        UnitAddTorus.mFourier n w * (UnitAddTorus.mFourier (-n) v • f v) := by
    intro v
    have h1 : v = (v - w) + w := (sub_add_cancel v w).symm
    have h2 : UnitAddTorus.mFourier (-n) v =
        UnitAddTorus.mFourier (-n) (v - w) * UnitAddTorus.mFourier (-n) w := by
      conv_lhs => rw [h1]
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp_rw [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
    have h3 : UnitAddTorus.mFourier n w * UnitAddTorus.mFourier (-n) w = 1 := by
      rw [← UnitAddTorus.mFourier_add, add_neg_cancel, UnitAddTorus.mFourier_zero]
      rfl
    simp only [smul_eq_mul]
    calc UnitAddTorus.mFourier (-n) (v - w) * f v
      _ = UnitAddTorus.mFourier (-n) (v - w) *
            (UnitAddTorus.mFourier (-n) w * UnitAddTorus.mFourier n w) * f v := by
          rw [mul_comm (UnitAddTorus.mFourier (-n) w), h3, mul_one]
      _ = UnitAddTorus.mFourier n w * (UnitAddTorus.mFourier (-n) v * f v) := by
          rw [h2]; ring
  simp_rw [hchar]
  exact MeasureTheory.integral_const_mul (UnitAddTorus.mFourier n w) _

/-- **Torus Parseval Autocorrelation Formula on `(ℝ / ℤ)^d`**. -/
theorem torus_autocorrelation_hasSum {d : ℕ} (L : ℝ) {S : Set (UnitAddTorus (Fin d))}
    (hS : MeasurableSet S) (h : Space d) :
    HasSum
      (fun n : Fin d → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
          Real.cos (inner ℝ (freqVec L n) h))
      (∫ u : UnitAddTorus (Fin d),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • h))) := by
  let w : UnitAddTorus (Fin d) := torusProj ((L + 2)⁻¹ • h)
  let fC : UnitAddTorus (Fin d) → ℂ := S.indicator (fun _ => (1 : ℂ))
  let gC : UnitAddTorus (Fin d) → ℂ := fun u => fC (u + w)
  have hf_mem : MemLp fC 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top volume S))
  have hg_mem : MemLp gC 2 (volume : Measure (UnitAddTorus (Fin d))) := by
    have hSw : MeasurableSet ((fun u => u + w) ⁻¹' S) :=
      hS.preimage (continuous_id.add continuous_const).measurable
    have hEq : gC = ((fun u => u + w) ⁻¹' S).indicator (fun _ => (1 : ℂ)) := rfl
    rw [hEq]
    exact memLp_indicator_const 2 hSw.nullMeasurableSet (1 : ℂ)
      (Or.inr (measure_ne_top volume _))
  let fL2 := hf_mem.toLp fC
  let gL2 := hg_mem.toLp gC
  have hcf : ∀ n, UnitAddTorus.mFourierCoeff (⇑fL2) n = UnitAddTorus.mFourierCoeff fC n := by
    intro n; unfold UnitAddTorus.mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hf_mem.coeFn_toLp] with u hu; rw [hu]
  have hcg : ∀ n, UnitAddTorus.mFourierCoeff (⇑gL2) n = UnitAddTorus.mFourierCoeff gC n := by
    intro n; unfold UnitAddTorus.mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hg_mem.coeFn_toLp] with u hu; rw [hu]
  have hparseval := RCLike.hasSum_re ℂ (UnitAddTorus.hasSum_prod_mFourierCoeff fL2 gL2)
  have hint_int : Integrable (fun u : UnitAddTorus (Fin d) => conj (fL2 u) * gL2 u) volume := by
    simpa only [RCLike.inner_apply, mul_comm] using
      (L2.integrable_inner fL2 gL2 : Integrable (fun u => inner ℂ (fL2 u) (gL2 u)) volume)
  rw [← integral_re hint_int] at hparseval
  have hterm : ∀ n : Fin d → ℤ,
      RCLike.re (conj (UnitAddTorus.mFourierCoeff (⇑fL2) n) *
          UnitAddTorus.mFourierCoeff (⇑gL2) n) =
        ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 * Real.cos (inner ℝ (freqVec L n) h) := by
    intro n
    rw [hcf n, hcg n, mFourierCoeff_translate fC w n]
    have hmul :
        conj (UnitAddTorus.mFourierCoeff fC n) *
          (UnitAddTorus.mFourier n w * UnitAddTorus.mFourierCoeff fC n) =
        (↑(‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2) : ℂ) * UnitAddTorus.mFourier n w := by
      calc conj (UnitAddTorus.mFourierCoeff fC n) *
              (UnitAddTorus.mFourier n w * UnitAddTorus.mFourierCoeff fC n)
        _ = (UnitAddTorus.mFourierCoeff fC n * conj (UnitAddTorus.mFourierCoeff fC n)) *
              UnitAddTorus.mFourier n w := by ring
        _ = (↑(‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2) : ℂ) * UnitAddTorus.mFourier n w := by
              rw [Complex.mul_conj']; push_cast; rfl
    rw [hmul]
    change ((↑(‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2) : ℂ) * UnitAddTorus.mFourier n w).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_mFourier_torusProj_scaled L n h]
  have hint_eq :
      (∫ u : UnitAddTorus (Fin d), RCLike.re (conj (fL2 u) * gL2 u)) =
        ∫ u : UnitAddTorus (Fin d),
          S.indicator (fun _ => (1 : ℝ)) u *
            S.indicator (fun _ => (1 : ℝ)) (u + w) := by
    refine integral_congr_ae ?_
    filter_upwards [hf_mem.coeFn_toLp, hg_mem.coeFn_toLp] with u hfu hgu
    rw [hfu, hgu]
    change ((conj (fC u) * gC u).re) = _
    dsimp only [fC, gC]
    by_cases hu1 : u ∈ S <;> by_cases hu2 : u + w ∈ S <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hu1, hu2]
  rw [hint_eq] at hparseval
  exact hparseval.congr_fun fun n => (hterm n).symm

theorem mFourierCoeff_indicator_zero {d : ℕ} {S : Set (UnitAddTorus (Fin d))} :
    UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) 0 =
      ((∫ u : UnitAddTorus (Fin d), S.indicator (fun _ => (1 : ℝ)) u : ℝ) : ℂ) := by
  unfold UnitAddTorus.mFourierCoeff
  simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul]
  have heq : (fun u : UnitAddTorus (Fin d) => S.indicator (fun _ => (1 : ℂ)) u) =
      fun u => ((S.indicator (fun _ => (1 : ℝ)) u : ℝ) : ℂ) := by
    ext u; by_cases hu : u ∈ S <;> simp [hu]
  rw [heq]; exact integral_ofReal

theorem hasSum_sq_mFourierCoeff_indicator {d : ℕ} {S : Set (UnitAddTorus (Fin d))}
    (hS : MeasurableSet S) :
    HasSum
      (fun n : Fin d → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2)
      (∫ u : UnitAddTorus (Fin d), S.indicator (fun _ => (1 : ℝ)) u) := by
  let fC : UnitAddTorus (Fin d) → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hf_mem : MemLp fC 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top volume S))
  let fL2 := hf_mem.toLp fC
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff fL2
  have hcf : ∀ n, ‖UnitAddTorus.mFourierCoeff (⇑fL2) n‖ ^ 2 =
      ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 := by
    intro n; congr 2; unfold UnitAddTorus.mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hf_mem.coeFn_toLp] with u hu; rw [hu]
  have hint : (∫ u : UnitAddTorus (Fin d), ‖fL2 u‖ ^ 2) =
      ∫ u : UnitAddTorus (Fin d), S.indicator (fun _ => (1 : ℝ)) u := by
    refine integral_congr_ae ?_
    filter_upwards [hf_mem.coeFn_toLp] with u hu
    rw [hu]; dsimp only [fC]; by_cases hm : u ∈ S <;> simp [hm]
  rw [hint] at hparseval
  exact hparseval.congr_fun fun n => (hcf n).symm

/-! ## Reusable Radial Scale-Derivative Transfer and Continuity Helpers -/

/-- **Radial Scale-Derivative Transfer along the Spherical Bessel Ladder**:
For any index type `ι`, nonnegative summable weights `w_n : ι → ℝ`, frequencies `t_n : ι → ℝ`,
and continuous `φ, ψ : ℝ → ℝ` bounded in absolute value by `1` satisfying
`d/dρ φ(ρ t) = k * (ψ(ρ t) - φ(ρ t)) / ρ` (`ρ ≠ 0`, `k ≠ 0`), vanishing of
`∑' n, w_n n * φ (ρ * t_n n)` on `(1 - η, 1 + η)` (`η < 1 / 2`) transfers to vanishing of
`∑' n, w_n n * ψ (ρ₀ * t_n n)` at every `ρ₀ ∈ (1 - η, 1 + η)`. -/
theorem tsum_scale_deriv_transfer {ι : Type*}
    {w_n : ι → ℝ} (hw_nn : ∀ n, 0 ≤ w_n n) (hw_sum : Summable w_n)
    (t_n : ι → ℝ)
    {φ ψ : ℝ → ℝ} {k : ℝ} (hk : k ≠ 0)
    (hφ_bdd : ∀ x, |φ x| ≤ 1) (hψ_bdd : ∀ x, |ψ x| ≤ 1)
    (hφ_cont : Continuous φ) (hψ_cont : Continuous ψ)
    (h_deriv : ∀ (t : ℝ) {ρ : ℝ}, ρ ≠ 0 →
      HasDerivAt (fun s : ℝ => φ (s * t)) (k * (ψ (ρ * t) - φ (ρ * t)) / ρ) ρ)
    {η : ℝ} (hη_lt : η < 1 / 2)
    (h_zero : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η), (∑' n : ι, w_n n * φ (ρ * t_n n)) = 0)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Ioo (1 - η) (1 + η)) :
    (∑' n : ι, w_n n * ψ (ρ₀ * t_n n)) = 0 := by
  have hρ₀_half : 1 / 2 < ρ₀ := by linarith [hρ₀.1, hη_lt]
  have hρ₀_pos : 0 < ρ₀ := by linarith
  let δ₀ : ℝ := (1 + η - ρ₀) / 2
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; linarith [hρ₀.2]
  let 𝓕 : Filter ℝ := nhdsWithin 0 (Set.Ioo 0 δ₀)
  have h𝓕_neBot : 𝓕.NeBot := by
    have hmem : (0 : ℝ) ∈ closure (Set.Ioo 0 δ₀) := by
      rw [closure_Ioo hδ₀_pos.ne]; exact ⟨le_rfl, hδ₀_pos.le⟩
    exact mem_closure_iff_nhdsWithin_neBot.mp hmem
  let M : ℝ := 4 * |k|
  have hdq_le : ∀ (t : ℝ) {ε : ℝ}, 0 < ε →
      |(φ ((ρ₀ + ε) * t) - φ (ρ₀ * t)) / ε| ≤ M := by
    intro t ε hε
    have hle_end : ρ₀ ≤ ρ₀ + ε := by linarith
    let g : ℝ → ℝ := fun s => k * (ψ (s * t) - φ (s * t)) / s
    have hg_cont : ContinuousOn g (Set.uIcc ρ₀ (ρ₀ + ε)) := by
      rw [Set.uIcc_of_le hle_end]
      intro s hs
      have hs_ne : s ≠ 0 := by linarith [hs.1]
      have hc1 : ContinuousAt (fun u : ℝ => k * (ψ (u * t) - φ (u * t))) s :=
        (continuous_const.mul ((hψ_cont.comp (continuous_id.mul continuous_const)).sub
          (hφ_cont.comp (continuous_id.mul continuous_const)))).continuousAt
      exact (hc1.div continuousAt_id hs_ne).continuousWithinAt
    have hd : ∀ s ∈ Set.uIcc ρ₀ (ρ₀ + ε), HasDerivAt (fun u : ℝ => φ (u * t)) (g s) s := by
      rw [Set.uIcc_of_le hle_end]
      intro s hs
      exact h_deriv t (by linarith [hs.1])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg_cont.intervalIntegrable)
    have hnorm_int : |φ ((ρ₀ + ε) * t) - φ (ρ₀ * t)| ≤ M * |(ρ₀ + ε) - ρ₀| := by
      rw [← hftc, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [Set.uIoc_of_le hle_end] at hs
      have hs_half : 1 / 2 ≤ s := le_trans hρ₀_half.le hs.1.le
      have hs_pos : 0 < s := by linarith
      rw [Real.norm_eq_abs]
      dsimp only [g, M]
      rw [abs_div, abs_mul, abs_of_pos hs_pos]
      have hsub2 : |ψ (s * t) - φ (s * t)| ≤ 2 := by
        calc |ψ (s * t) - φ (s * t)|
          _ ≤ |ψ (s * t)| + |φ (s * t)| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (hψ_bdd _) (hφ_bdd _)
          _ = 2 := by norm_num
      rw [div_le_iff₀ hs_pos]
      nlinarith [abs_nonneg k]
    have habs_eps : |(ρ₀ + ε) - ρ₀| = ε := by
      rw [show (ρ₀ + ε) - ρ₀ = ε by ring, abs_of_pos hε]
    rw [habs_eps] at hnorm_int
    rw [abs_div, abs_of_pos hε]
    exact (div_le_iff₀ hε).mpr hnorm_int
  let dq : ℝ → ι → ℝ := fun ε n =>
    w_n n * ((φ ((ρ₀ + ε) * t_n n) - φ (ρ₀ * t_n n)) / ε)
  let lim_fn : ι → ℝ := fun n =>
    w_n n * (k * (ψ (ρ₀ * t_n n) - φ (ρ₀ * t_n n)) / ρ₀)
  have h_dom_sum : Summable (fun n : ι => M * w_n n) := hw_sum.mul_left M
  have h_pt_tend : ∀ n : ι, Tendsto (fun ε => dq ε n) 𝓕 (nhds (lim_fn n)) := by
    intro n
    have hder := h_deriv (t_n n) hρ₀_pos.ne'
    have hslope : Tendsto
        (fun ε : ℝ => (φ ((ρ₀ + ε) * t_n n) - φ (ρ₀ * t_n n)) / ε)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds (k * (ψ (ρ₀ * t_n n) - φ (ρ₀ * t_n n)) / ρ₀)) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hder.tendsto_slope_zero
    have hsub : Set.Ioo (0 : ℝ) δ₀ ⊆ {(0 : ℝ)}ᶜ := fun _ hx => hx.1.ne'
    exact tendsto_const_nhds.mul (hslope.mono_left (nhdsWithin_mono 0 hsub))
  have h_ev_bdd : ∀ᶠ ε in 𝓕, ∀ n : ι, ‖dq ε n‖ ≤ M * w_n n := by
    filter_upwards [self_mem_nhdsWithin] with ε hε n
    dsimp only [dq]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n), mul_comm M (w_n n)]
    exact mul_le_mul_of_nonneg_left (hdq_le (t_n n) hε.1) (hw_nn n)
  have htend_tsum := tendsto_tsum_of_dominated_convergence h_dom_sum h_pt_tend h_ev_bdd
  have hev_zero : (fun ε : ℝ => ∑' n : ι, dq ε n) =ᶠ[𝓕] fun _ => (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hρε : ρ₀ + ε ∈ Set.Ioo (1 - η) (1 + η) := by
      refine ⟨by linarith [hρ₀.1, hε.1], ?_⟩
      have : ε < (1 + η - ρ₀) / 2 := hε.2
      linarith [hρ₀.2]
    have hsum1 : Summable (fun n : ι => w_n n * φ ((ρ₀ + ε) * t_n n)) := by
      refine Summable.of_norm_bounded hw_sum fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
      exact mul_le_of_le_one_right (hw_nn n) (hφ_bdd _)
    have hsum0 : Summable (fun n : ι => w_n n * φ (ρ₀ * t_n n)) := by
      refine Summable.of_norm_bounded hw_sum fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
      exact mul_le_of_le_one_right (hw_nn n) (hφ_bdd _)
    have hdq_eq : (fun n : ι => dq ε n) =
        fun n => ε⁻¹ * (w_n n * φ ((ρ₀ + ε) * t_n n) - w_n n * φ (ρ₀ * t_n n)) := by
      ext n; dsimp only [dq]; ring
    rw [hdq_eq, tsum_mul_left, Summable.tsum_sub hsum1 hsum0,
      h_zero (ρ₀ + ε) hρε, h_zero ρ₀ hρ₀, sub_zero, mul_zero]
  have htend0 : Tendsto (fun ε : ℝ => ∑' n : ι, dq ε n) 𝓕 (nhds 0) :=
    tendsto_const_nhds.congr' hev_zero.symm
  have hlim_zero : (∑' n : ι, lim_fn n) = 0 :=
    tendsto_nhds_unique htend_tsum htend0
  have hsum_ψ : Summable (fun n : ι => w_n n * ψ (ρ₀ * t_n n)) := by
    refine Summable.of_norm_bounded hw_sum fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
    exact mul_le_of_le_one_right (hw_nn n) (hψ_bdd _)
  have hsum_φ : Summable (fun n : ι => w_n n * φ (ρ₀ * t_n n)) := by
    refine Summable.of_norm_bounded hw_sum fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
    exact mul_le_of_le_one_right (hw_nn n) (hφ_bdd _)
  have hfactor : (fun n : ι => lim_fn n) =
      fun n => (k / ρ₀) * (w_n n * ψ (ρ₀ * t_n n) - w_n n * φ (ρ₀ * t_n n)) := by
    ext n; dsimp only [lim_fn]; ring
  rw [hfactor, tsum_mul_left, Summable.tsum_sub hsum_ψ hsum_φ, h_zero ρ₀ hρ₀, sub_zero] at hlim_zero
  exact (mul_eq_zero.mp hlim_zero).resolve_left (div_ne_zero hk hρ₀_pos.ne')

/-- Band-level wrapper for `tsum_scale_deriv_transfer`. -/
theorem tsum_scale_deriv_transfer_band {ι : Type*}
    {w_n : ι → ℝ} (hw_nn : ∀ n, 0 ≤ w_n n) (hw_sum : Summable w_n)
    (t_n : ι → ℝ)
    {φ ψ : ℝ → ℝ} {k : ℝ} (hk : k ≠ 0)
    (hφ_bdd : ∀ x, |φ x| ≤ 1) (hψ_bdd : ∀ x, |ψ x| ≤ 1)
    (hφ_cont : Continuous φ) (hψ_cont : Continuous ψ)
    (h_deriv : ∀ (t : ℝ) {ρ : ℝ}, ρ ≠ 0 →
      HasDerivAt (fun s : ℝ => φ (s * t)) (k * (ψ (ρ * t) - φ (ρ * t)) / ρ) ρ)
    {η : ℝ} (hη_lt : η < 1 / 2)
    (h_zero : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η), (∑' n : ι, w_n n * φ (ρ * t_n n)) = 0) :
    ∀ ρ ∈ Set.Ioo (1 - η) (1 + η), (∑' n : ι, w_n n * ψ (ρ * t_n n)) = 0 :=
  fun _ hρ =>
    tsum_scale_deriv_transfer hw_nn hw_sum t_n hk hφ_bdd hψ_bdd
      hφ_cont hψ_cont h_deriv hη_lt h_zero hρ

/-- Global continuity of a spherical Bessel radial profile `f : ℝ → ℝ` with `f 0 = 1`,
quadratic-quartic bounds `1 - x² / a ≤ f x ≤ 1 - x² / a + x⁴ / b` (`a, b > 0`), and
continuity away from `0`. -/
theorem continuous_of_quadratic_quartic_bounds {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hf0 : f 0 = 1)
    (hbounds : ∀ x : ℝ, 1 - x ^ 2 / a ≤ f x ∧ f x ≤ 1 - x ^ 2 / a + x ^ 4 / b)
    (hcont_ne : ∀ {x : ℝ}, x ≠ 0 → ContinuousAt f x) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx0 : x₀ = 0
  · subst hx0
    rw [Metric.continuousAt_iff]
    intro ε hε
    let c : ℝ := min a b
    have hc_pos : 0 < c := lt_min ha hb
    have hcε_pos : 0 < c * ε := mul_pos hc_pos hε
    refine ⟨min 1 (Real.sqrt (c * ε)), lt_min zero_lt_one (Real.sqrt_pos.mpr hcε_pos), ?_⟩
    intro x hx
    rw [Real.dist_eq, sub_zero] at hx
    rw [Real.dist_eq, hf0]
    have hx1 : |x| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
    have hx2 : |x| < Real.sqrt (c * ε) := lt_of_lt_of_le hx (min_le_right _ _)
    have hsq_lt : x ^ 2 < c * ε := by
      have hsq := sq_lt_sq.mpr
        (by rwa [abs_of_pos (Real.sqrt_pos.mpr hcε_pos)] : |x| < |Real.sqrt (c * ε)|)
      rwa [Real.sq_sqrt hcε_pos.le] at hsq
    have hx2_le_one : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x, hx1]
    have hx4_le : x ^ 4 ≤ x ^ 2 := by
      calc x ^ 4 = x ^ 2 * x ^ 2 := by ring
        _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hx2_le_one (sq_nonneg x)
        _ = x ^ 2 := mul_one _
    have hdiv_a : x ^ 2 / a < ε := by
      rw [div_lt_iff₀ ha]
      have hca : c * ε ≤ a * ε := mul_le_mul_of_nonneg_right (min_le_left a b) hε.le
      linarith
    have hdiv_b : x ^ 4 / b < ε := by
      have hx2_b : x ^ 2 / b < ε := by
        rw [div_lt_iff₀ hb]
        have hcb : c * ε ≤ b * ε := mul_le_mul_of_nonneg_right (min_le_right a b) hε.le
        linarith
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right hx4_le hb.le) hx2_b
    have hdiv_a_nn : 0 ≤ x ^ 2 / a := div_nonneg (sq_nonneg x) ha.le
    have hbx := hbounds x
    rw [abs_lt]
    constructor <;> linarith [hbx.1, hbx.2]
  · exact hcont_ne hx0

/-! ## Isotropic Planar Rotation Frames and Integer Hypermetric Cuts -/

/-- A measure-theoretic planar rotation frame `(domain, rot2D, kernel)` in `ℝ^d`:
a positive-finite-measure parameter domain `domain ⊆ Ω`, a measurable linear family of isometric
planar embeddings `rot2D p : ℝ² → ℝ^d`, and the resulting radial cosine-averaging kernel
`kernel : ℝ → ℝ` (`|kernel| ≤ 1`). -/
structure PlanarRotationFrame (d : ℕ) (Ω : Type*) [MeasureSpace Ω] where
  domain : Set Ω
  rot2D : Ω → ℝ → ℝ → Space d
  kernel : ℝ → ℝ
  measurableSet_domain : MeasurableSet domain
  volume_domain_lt_top : volume domain < ⊤
  volume_domain_toReal_pos : 0 < (volume domain).toReal
  measurable_rot2D : ∀ x0 x1 : ℝ, Measurable (fun p : Ω => rot2D p x0 x1)
  rot2D_sub : ∀ (p : Ω) (a0 a1 b0 b1 : ℝ),
    rot2D p (a0 - b0) (a1 - b1) = rot2D p a0 a1 - rot2D p b0 b1
  norm_rot2D : ∀ {p : Ω}, p ∈ domain → ∀ x0 x1 : ℝ,
    ‖rot2D p x0 x1‖ = Real.sqrt (x0 ^ 2 + x1 ^ 2)
  setIntegral_cos_inner : ∀ (ξ : Space d) (x0 x1 : ℝ),
    (∫ p in domain, Real.cos (inner ℝ ξ (rot2D p x0 x1))) =
      kernel (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume domain).toReal
  abs_kernel_le_one : ∀ t : ℝ, |kernel t| ≤ 1

/-- **Isotropic Plane-Frame Torus Correlation Formula**:
Integrating the torus autocorrelation over `p ∈ F.domain` for a planar displacement
`(x₀, x₁) ∈ ℝ²` yields
`(volume F.domain).toReal * ∑' n, ‖f̂(n)‖² * F.kernel (‖freqVec L n‖ * √(x₀² + x₁²))`. -/
theorem PlanarRotationFrame.isotropic_correlation_eq_tsum {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (F : PlanarRotationFrame d Ω) (L : ℝ) {S : Set (UnitAddTorus (Fin d))}
    (hS : MeasurableSet S) (x0 x1 : ℝ) :
    (∫ p in F.domain,
      ∫ u : UnitAddTorus (Fin d),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ))
            (u + torusProj ((L + 2)⁻¹ • F.rot2D p x0 x1))) =
      (volume F.domain).toReal *
        ∑' n : Fin d → ℤ,
          ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
            F.kernel (‖freqVec L n‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) := by
  let fC : UnitAddTorus (Fin d) → ℂ := S.indicator (fun _ => (1 : ℂ))
  let w_n : (Fin d → ℤ) → ℝ := fun n => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2
  have hw_sum : Summable w_n := (hasSum_sq_mFourierCoeff_indicator hS).summable
  let G : (Fin d → ℤ) → Ω → ℝ := fun n p =>
    w_n n * Real.cos (inner ℝ (freqVec L n) (F.rot2D p x0 x1))
  let g : Ω → ℝ := fun p =>
    ∫ u : UnitAddTorus (Fin d),
      S.indicator (fun _ => (1 : ℝ)) u *
        S.indicator (fun _ => (1 : ℝ))
          (u + torusProj ((L + 2)⁻¹ • F.rot2D p x0 x1))
  let μR : Measure Ω := volume.restrict F.domain
  have hμR_fin : IsFiniteMeasure μR := ⟨by simp [μR, F.volume_domain_lt_top]⟩
  have hG_meas : ∀ n : Fin d → ℤ, AEStronglyMeasurable (G n) μR := by
    intro n
    have hm : Measurable (G n) :=
      measurable_const.mul
        (Real.continuous_cos.measurable.comp
          ((continuous_const.inner continuous_id).measurable.comp (F.measurable_rot2D x0 x1)))
    exact hm.aestronglyMeasurable
  have h_bound : ∀ n : Fin d → ℤ, ∀ᵐ p ∂μR, ‖G n p‖ ≤ w_n n := by
    intro n
    refine Filter.Eventually.of_forall fun p => ?_
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
  have bound_summable : ∀ᵐ _ ∂μR, Summable w_n := Filter.Eventually.of_forall fun _ => hw_sum
  have bound_integrable : Integrable (fun _ : Ω => ∑' n, w_n n) μR :=
    integrable_const _
  have h_lim : ∀ᵐ p ∂μR, HasSum (fun n => G n p) (g p) :=
    Filter.Eventually.of_forall fun p => torus_autocorrelation_hasSum L hS (F.rot2D p x0 x1)
  have hhasSum :=
    MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun n _ => w_n n) hG_meas h_bound bound_summable bound_integrable h_lim
  have hterm_int : ∀ n : Fin d → ℤ,
      (∫ p, G n p ∂μR) =
        (volume F.domain).toReal *
          (w_n n * F.kernel (‖freqVec L n‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2))) := by
    intro n
    dsimp only [G, μR]
    rw [MeasureTheory.integral_const_mul, F.setIntegral_cos_inner (freqVec L n) x0 x1]
    ring
  simp_rw [hterm_int] at hhasSum
  rw [← hhasSum.tsum_eq, tsum_mul_left]

/-- **Thickened-Band Vanishing (Rung 0)**:
If `K ⊆ centeredCube d L` is compact and avoids distances in `(1 - η, 1 + η)` (`0 < L`, `η < 1 / 2`),
then `∑' n, ‖f̂(n)‖² * F.kernel (ρ * ‖freqVec L n‖) = 0` for every `ρ ∈ (1 - η, 1 + η)`. -/
theorem PlanarRotationFrame.kernel_band_eq_zero {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (F : PlanarRotationFrame d Ω) {L η : ℝ} (hL : 0 < L) (hη_lt : η < 1 / 2)
    {K : Set (Space d)} (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube d L)
    (hK_gap : ∀ ⦃x : Space d⦄, x ∈ K → ∀ ⦃y : Space d⦄, y ∈ K →
      dist x y ∉ Set.Ioo (1 - η) (1 + η))
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (1 - η) (1 + η)) :
    (∑' n : Fin d → ℤ,
      ‖UnitAddTorus.mFourierCoeff
        ((scaledTorusSet L K).indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
        F.kernel (ρ * ‖freqVec L n‖)) = 0 := by
  let S : Set (UnitAddTorus (Fin d)) := scaledTorusSet L K
  have hS_meas : MeasurableSet S := measurableSet_scaledTorusSet L hK_comp
  let fR : UnitAddTorus (Fin d) → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hρ_pos : 0 < ρ := by linarith [hρ.1, hη_lt]
  have hiso := F.isotropic_correlation_eq_tsum L hS_meas ρ 0
  have hsqrt : Real.sqrt (ρ ^ 2 + 0 ^ 2) = ρ := by
    have hsq : ρ ^ 2 + 0 ^ 2 = ρ ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hρ_pos.le]
  rw [hsqrt] at hiso
  have h_lhs_zero :
      (∫ p in F.domain,
        ∫ u : UnitAddTorus (Fin d),
          fR u * fR (u + torusProj ((L + 2)⁻¹ • F.rot2D p ρ 0))) = 0 := by
    have h0 : ∀ p ∈ F.domain,
        (∫ u : UnitAddTorus (Fin d),
          fR u * fR (u + torusProj ((L + 2)⁻¹ • F.rot2D p ρ 0))) = 0 := by
      intro p hp
      have hp_norm : ‖F.rot2D p ρ 0‖ ∈ Set.Ioo (1 - η) (1 + η) := by
        rw [F.norm_rot2D hp ρ 0, hsqrt]; exact hρ
      have hpt0 : ∀ u : UnitAddTorus (Fin d),
          fR u * fR (u + torusProj ((L + 2)⁻¹ • F.rot2D p ρ 0)) = 0 := by
        intro u; dsimp only [fR]
        by_cases hu : u ∈ S
        · have hnot : u + torusProj ((L + 2)⁻¹ • F.rot2D p ρ 0) ∉ S :=
            scaledTorusSet_disjoint_shift hL hη_lt hK_cube hK_gap hp_norm hu
          simp [hu, hnot]
        · simp [hu]
      simp [hpt0]
    rw [MeasureTheory.setIntegral_congr_fun F.measurableSet_domain h0]; simp
  rw [h_lhs_zero] at hiso
  have hzero := (mul_eq_zero.mp hiso.symm).resolve_left F.volume_domain_toReal_pos.ne'
  convert hzero using 1
  refine tsum_congr fun n => ?_
  rw [mul_comm ρ]

/-- An integer hypermetric cut supported on a finite planar configuration `pts : Fin arity → ℝ × ℝ`
with integer weights `b : Fin arity → ℤ` and nonnegative dual multiplier `weight ≥ 0`, representing
the universal Boolean inequality `(1 / 2) * S * (S - 1) ≥ 0` (`S = ∑_{x_i = 1} b_i ∈ ℤ`). -/
structure PlanarHypermetricCut where
  arity : ℕ
  pts : Fin arity → ℝ × ℝ
  b : Fin arity → ℤ
  weight : ℝ
  weight_nonneg : 0 ≤ weight

/-- Quadratic matrix entry `Q_{i, j}` of `(1 / 2) * S * (S - 1)` on `{0, 1}^arity`. -/
def PlanarHypermetricCut.coeff (C : PlanarHypermetricCut) (i j : Fin C.arity) : ℝ :=
  if i = j then ((C.b i : ℝ) ^ 2 - (C.b i : ℝ)) / 2
  else ((C.b i : ℝ) * (C.b j : ℝ)) / 2

/-- Pairwise planar distance `√((x_j - x_i)² + (y_j - y_i)²)`. -/
def PlanarHypermetricCut.pairDist (C : PlanarHypermetricCut) (i j : Fin C.arity) : ℝ :=
  Real.sqrt (((C.pts j).1 - (C.pts i).1) ^ 2 + ((C.pts j).2 - (C.pts i).2) ^ 2)

/-- Radial spectral response `∑_{i, j} Q_{i, j} * ω (pairDist i j * t)` at frequency `t` with
respect to an arbitrary spherical kernel `ω : ℝ → ℝ`. -/
def PlanarHypermetricCut.responseOf (C : PlanarHypermetricCut) (ω : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity, C.coeff i j * ω (C.pairDist i j * t)

/-- Universal pointwise Boolean validity of `(1 / 2) * S * (S - 1) ≥ 0` on `{0, 1}^arity`. -/
theorem PlanarHypermetricCut.pointwise_nonneg (C : PlanarHypermetricCut)
    (x : Fin C.arity → ℝ) (hx : ∀ i, x i = 0 ∨ x i = 1) :
    0 ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity, C.coeff i j * (x i * x j) := by
  classical
  let S_int : ℤ := ∑ i : Fin C.arity, if x i = 1 then C.b i else 0
  have hS_nonneg : (0 : ℤ) ≤ S_int * (S_int - 1) := by
    rcases le_or_gt 1 S_int with h | h
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hS_real : (S_int : ℝ) = ∑ i : Fin C.arity, (C.b i : ℝ) * x i := by
    dsimp only [S_int]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hx i with h0 | h1
    · simp [h0]
    · simp [h1]
  have hx_sq : ∀ i : Fin C.arity, x i * x i = x i := by
    intro i
    rcases hx i with h0 | h1
    · simp [h0]
    · simp [h1]
  have hexpand :
      (∑ i : Fin C.arity, ∑ j : Fin C.arity, C.coeff i j * (x i * x j)) =
        ((S_int : ℝ) * ((S_int : ℝ) - 1)) / 2 := by
    have hsq_sum : (S_int : ℝ) * (S_int : ℝ) =
        ∑ i : Fin C.arity, ∑ j : Fin C.arity, ((C.b i : ℝ) * (C.b j : ℝ)) * (x i * x j) := by
      rw [hS_real, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hlin_sum : (S_int : ℝ) =
        ∑ i : Fin C.arity, ∑ j : Fin C.arity,
          if i = j then (C.b i : ℝ) * (x i * x j) else 0 := by
      rw [hS_real]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, hx_sq i]
    rw [sub_eq_add_neg, mul_add, mul_neg, mul_one, hsq_sum, hlin_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold PlanarHypermetricCut.coeff
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; ring
    · simp only [hij, ite_false]; ring
  rw [hexpand]
  have hcast : (0 : ℝ) ≤ (S_int : ℝ) * ((S_int : ℝ) - 1) := by exact_mod_cast hS_nonneg
  linarith

theorem PlanarHypermetricCut.abs_responseOf_le (C : PlanarHypermetricCut)
    {ω : ℝ → ℝ} (hω : ∀ x, |ω x| ≤ 1) (t : ℝ) :
    |C.responseOf ω t| ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j| := by
  unfold PlanarHypermetricCut.responseOf
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hω _)

theorem PlanarHypermetricCut.abs_weighted_sum_le (cuts : List PlanarHypermetricCut)
    {ω : ℝ → ℝ} (hω : ∀ x, |ω x| ≤ 1) (t : ℝ) :
    |(cuts.map fun C => C.weight * C.responseOf ω t).sum| ≤
      (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum := by
  induction cuts with
  | nil => simp
  | cons C cs ih =>
    simp only [List.map_cons, List.sum_cons]
    calc |C.weight * C.responseOf ω t + (cs.map fun D => D.weight * D.responseOf ω t).sum|
      _ ≤ |C.weight * C.responseOf ω t| + |(cs.map fun D => D.weight * D.responseOf ω t).sum| :=
          abs_add_le _ _
      _ ≤ C.weight * (∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|) +
            (cs.map fun D => D.weight * ∑ i : Fin D.arity, ∑ j : Fin D.arity, |D.coeff i j|).sum := by
          refine add_le_add ?_ ih
          rw [abs_mul, abs_of_nonneg C.weight_nonneg]
          exact mul_le_mul_of_nonneg_left (C.abs_responseOf_le hω t) C.weight_nonneg

/-- Spectral nonnegativity of any planar integer hypermetric cut averaged over
`(p, u) ∈ F.domain × UnitAddTorus (Fin d)`. -/
theorem PlanarRotationFrame.planarHypermetricCut_spectral_nonneg {d : ℕ} {Ω : Type*}
    [MeasureSpace Ω] (F : PlanarRotationFrame d Ω) (L : ℝ) {S : Set (UnitAddTorus (Fin d))}
    (hS : MeasurableSet S) (C : PlanarHypermetricCut) :
    0 ≤ ∑' n : Fin d → ℤ,
      ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
        C.responseOf F.kernel ‖freqVec L n‖ := by
  let fR : UnitAddTorus (Fin d) → ℝ := S.indicator (fun _ => (1 : ℝ))
  let fC : UnitAddTorus (Fin d) → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hfR_meas : Measurable fR := measurable_const.indicator hS
  have htorus_nonneg : ∀ p ∈ F.domain,
      0 ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity,
        C.coeff i j *
          ∫ u : UnitAddTorus (Fin d),
            fR u * fR (u + torusProj ((L + 2)⁻¹ •
              F.rot2D p ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2))) := by
    intro p _
    have hpt : ∀ u : UnitAddTorus (Fin d),
        0 ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity,
          C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts i).1 (C.pts i).2)) *
              fR (u + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts j).1 (C.pts j).2))) := by
      intro u
      refine C.pointwise_nonneg
        (fun i => fR (u + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts i).1 (C.pts i).2))) ?_
      intro i; dsimp only [fR]
      by_cases hm : u + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts i).1 (C.pts i).2) ∈ S
      · exact Or.inr (Set.indicator_of_mem hm _)
      · exact Or.inl (Set.indicator_of_notMem hm _)
    have hint_pair : ∀ i j : Fin C.arity,
        Integrable (fun u : UnitAddTorus (Fin d) =>
          C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts i).1 (C.pts i).2)) *
              fR (u + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts j).1 (C.pts j).2)))) volume := by
      intro i j
      have hm1 : Measurable (fun u =>
          fR (u + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts i).1 (C.pts i).2))) :=
        hfR_meas.comp (continuous_id.add continuous_const).measurable
      have hm2 : Measurable (fun u =>
          fR (u + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts j).1 (C.pts j).2))) :=
        hfR_meas.comp (continuous_id.add continuous_const).measurable
      refine Integrable.of_bound (measurable_const.mul (hm1.mul hm2)).aestronglyMeasurable
        |C.coeff i j| (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hb1 : |fR (u + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts i).1 (C.pts i).2))| ≤ 1 := by
        dsimp only [fR]
        by_cases h1 : u + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts i).1 (C.pts i).2) ∈ S <;>
          simp [h1]
      have hb2 : |fR (u + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts j).1 (C.pts j).2))| ≤ 1 := by
        dsimp only [fR]
        by_cases h2 : u + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts j).1 (C.pts j).2) ∈ S <;>
          simp [h2]
      have hb12 : |fR (u + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts i).1 (C.pts i).2)) *
          fR (u + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts j).1 (C.pts j).2))| ≤ 1 := by
        rw [abs_mul]
        nlinarith [abs_nonneg (fR (u + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts i).1 (C.pts i).2)))]
      exact mul_le_of_le_one_right (abs_nonneg _) hb12
    have hint_outer : ∀ i : Fin C.arity,
        Integrable (fun u : UnitAddTorus (Fin d) =>
          ∑ j : Fin C.arity, C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts i).1 (C.pts i).2)) *
              fR (u + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts j).1 (C.pts j).2)))) volume :=
      fun i => integrable_finsetSum _ fun j _ => hint_pair i j
    have h0 : 0 ≤ ∫ u : UnitAddTorus (Fin d),
        ∑ i : Fin C.arity, ∑ j : Fin C.arity,
          C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts i).1 (C.pts i).2)) *
              fR (u + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts j).1 (C.pts j).2))) :=
      integral_nonneg hpt
    rw [integral_finsetSum _ fun i _ => hint_outer i] at h0
    have hshift : ∀ i j : Fin C.arity,
        (∫ u : UnitAddTorus (Fin d),
          C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts i).1 (C.pts i).2)) *
              fR (u + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts j).1 (C.pts j).2)))) =
        C.coeff i j *
          ∫ v : UnitAddTorus (Fin d),
            fR v * fR (v + torusProj ((L + 2)⁻¹ •
              F.rot2D p ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2))) := by
      intro i j
      rw [integral_const_mul]
      congr 1
      let wi : UnitAddTorus (Fin d) :=
        torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts i).1 (C.pts i).2)
      have hmp := measurePreserving_torus_add_right wi
      have hemb : MeasurableEmbedding (fun u : UnitAddTorus (Fin d) => u + wi) :=
        (Homeomorph.addRight wi).measurableEmbedding
      have hdiff : ∀ v : UnitAddTorus (Fin d),
          (v - wi) + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts j).1 (C.pts j).2) =
            v + torusProj ((L + 2)⁻¹ •
              F.rot2D p ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2)) := by
        intro v
        have hlin : F.rot2D p ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2) =
            F.rot2D p (C.pts j).1 (C.pts j).2 - F.rot2D p (C.pts i).1 (C.pts i).2 :=
          F.rot2D_sub p (C.pts j).1 (C.pts j).2 (C.pts i).1 (C.pts i).2
        rw [hlin, smul_sub, torusProj_sub]
        dsimp only [wi]; abel
      have hcomp := hmp.integral_comp hemb (fun v : UnitAddTorus (Fin d) =>
        fR v * fR ((v - wi) + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts j).1 (C.pts j).2)))
      have hcomp' :
          (∫ x : UnitAddTorus (Fin d),
            fR (x + wi) * fR (x + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts j).1 (C.pts j).2))) =
          ∫ y : UnitAddTorus (Fin d),
            fR y * fR ((y - wi) + torusProj ((L + 2)⁻¹ • F.rot2D p (C.pts j).1 (C.pts j).2)) := by
        convert hcomp using 2; ext x; rw [add_sub_cancel_right]
      dsimp only [wi] at hcomp' hdiff
      rw [hcomp']; simp_rw [hdiff]
    refine h0.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint_pair i j]
    exact Finset.sum_congr rfl fun j _ => hshift i j
  have hint_p_pair : ∀ i j : Fin C.arity,
      IntegrableOn (fun p : Ω =>
        C.coeff i j *
          ∫ u : UnitAddTorus (Fin d),
            fR u * fR (u + torusProj ((L + 2)⁻¹ •
              F.rot2D p ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2))))
        F.domain volume := by
    intro i j
    let μR : Measure Ω := volume.restrict F.domain
    have hμR_fin : IsFiniteMeasure μR := ⟨by simp [μR, F.volume_domain_lt_top]⟩
    let Φ : Ω × UnitAddTorus (Fin d) → ℝ := fun pu =>
      fR pu.2 * fR (pu.2 + torusProj ((L + 2)⁻¹ •
        F.rot2D pu.1 ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2)))
    have hΦ_meas : Measurable Φ := by
      have hm_shift : Measurable (fun pu : Ω × UnitAddTorus (Fin d) =>
          pu.2 + torusProj ((L + 2)⁻¹ •
            F.rot2D pu.1 ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2))) :=
        measurable_snd.add
          ((continuous_torusProj d).measurable.comp
            ((continuous_const_smul ((L + 2)⁻¹)).measurable.comp
              ((F.measurable_rot2D _ _).comp measurable_fst)))
      exact (hfR_meas.comp measurable_snd).mul (hfR_meas.comp hm_shift)
    have hΦ_int : Integrable Φ (μR.prod volume) := by
      refine Integrable.of_bound hΦ_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun pu => ?_)
      dsimp only [Φ, fR]
      by_cases h1 : pu.2 ∈ S <;>
        by_cases h2 : pu.2 + torusProj ((L + 2)⁻¹ •
          F.rot2D pu.1 ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2)) ∈ S <;>
        simp [h1, h2]
    exact (hΦ_int.integral_prod_left).const_mul (C.coeff i j)
  have hint_p_outer : ∀ i : Fin C.arity,
      IntegrableOn (fun p : Ω =>
        ∑ j : Fin C.arity, C.coeff i j *
          ∫ u : UnitAddTorus (Fin d),
            fR u * fR (u + torusProj ((L + 2)⁻¹ •
              F.rot2D p ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2))))
        F.domain volume :=
    fun i => integrable_finsetSum _ fun j _ => hint_p_pair i j
  have hQ0 := setIntegral_nonneg (μ := volume) F.measurableSet_domain htorus_nonneg
  rw [integral_finsetSum _ fun i _ => hint_p_outer i] at hQ0
  have hQ_eval :
      (∑ i : Fin C.arity,
        ∫ p in F.domain,
          ∑ j : Fin C.arity, C.coeff i j *
            ∫ u : UnitAddTorus (Fin d),
              fR u * fR (u + torusProj ((L + 2)⁻¹ •
                F.rot2D p ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2)))) =
      (volume F.domain).toReal *
        ∑' n : Fin d → ℤ,
          ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 * C.responseOf F.kernel ‖freqVec L n‖ := by
    have hw_sum : Summable (fun n : Fin d → ℤ => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2) :=
      (hasSum_sq_mFourierCoeff_indicator hS).summable
    have hpair_sum : ∀ i j : Fin C.arity,
        Summable (fun n : Fin d → ℤ =>
          C.coeff i j * (‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
            F.kernel (‖freqVec L n‖ * C.pairDist i j))) := by
      intro i j
      refine Summable.mul_left (C.coeff i j) ?_
      refine Summable.of_norm_bounded hw_sum fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) (F.abs_kernel_le_one _)
    calc (∑ i : Fin C.arity,
          ∫ p in F.domain,
            ∑ j : Fin C.arity, C.coeff i j *
              ∫ u : UnitAddTorus (Fin d),
                fR u * fR (u + torusProj ((L + 2)⁻¹ •
                  F.rot2D p ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2))))
      _ = ∑ i : Fin C.arity, ∑ j : Fin C.arity,
            C.coeff i j *
              ∫ p in F.domain, ∫ u : UnitAddTorus (Fin d),
                fR u * fR (u + torusProj ((L + 2)⁻¹ •
                  F.rot2D p ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => hint_p_pair i j]
          exact Finset.sum_congr rfl fun j _ => integral_const_mul (C.coeff i j) _
      _ = (volume F.domain).toReal *
            ∑ i : Fin C.arity, ∑ j : Fin C.arity,
              ∑' n : Fin d → ℤ,
                C.coeff i j * (‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
                  F.kernel (‖freqVec L n‖ * C.pairDist i j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [fR, fC]
          rw [F.isotropic_correlation_eq_tsum L hS
            ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2)]
          unfold PlanarHypermetricCut.pairDist
          have hmul_eq :
              C.coeff i j *
                ((volume F.domain).toReal *
                  ∑' (n : Fin d → ℤ),
                    ‖UnitAddTorus.mFourierCoeff (S.indicator fun _ => (1 : ℂ)) n‖ ^ 2 *
                      F.kernel (‖freqVec L n‖ *
                        Real.sqrt (((C.pts j).1 - (C.pts i).1) ^ 2 +
                          ((C.pts j).2 - (C.pts i).2) ^ 2))) =
              (volume F.domain).toReal *
                (C.coeff i j *
                  ∑' (n : Fin d → ℤ),
                    ‖UnitAddTorus.mFourierCoeff (S.indicator fun _ => (1 : ℂ)) n‖ ^ 2 *
                      F.kernel (‖freqVec L n‖ *
                        Real.sqrt (((C.pts j).1 - (C.pts i).1) ^ 2 +
                          ((C.pts j).2 - (C.pts i).2) ^ 2))) := by
            ring
          rw [hmul_eq]; congr 1; rw [← tsum_mul_left]
      _ = (volume F.domain).toReal *
            ∑' n : Fin d → ℤ,
              ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 * C.responseOf F.kernel ‖freqVec L n‖ := by
          congr 1
          have hinner_tsum : ∀ i : Fin C.arity,
              (∑ j : Fin C.arity,
                ∑' n : Fin d → ℤ,
                  C.coeff i j * (‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
                    F.kernel (‖freqVec L n‖ * C.pairDist i j))) =
              ∑' n : Fin d → ℤ,
                ∑ j : Fin C.arity,
                  C.coeff i j * (‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
                    F.kernel (‖freqVec L n‖ * C.pairDist i j)) :=
            fun i => (Summable.tsum_finsetSum fun j _ => hpair_sum i j).symm
          simp_rw [hinner_tsum]
          rw [← Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => hpair_sum i j]
          refine tsum_congr fun n => ?_
          unfold PlanarHypermetricCut.responseOf
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [fC]
          rw [mul_comm (C.pairDist i j) ‖freqVec L n‖]
          ring
  rw [hQ_eval] at hQ0
  exact nonneg_of_mul_nonneg_right hQ0 F.volume_domain_toReal_pos

/-- Spectral nonnegativity for a nonnegative-weighted list of planar integer hypermetric cuts. -/
theorem PlanarRotationFrame.planarHypermetricCutList_spectral_nonneg {d : ℕ} {Ω : Type*}
    [MeasureSpace Ω] (F : PlanarRotationFrame d Ω) (L : ℝ) {S : Set (UnitAddTorus (Fin d))}
    (hS : MeasurableSet S) (cuts : List PlanarHypermetricCut) :
    0 ≤ ∑' n : Fin d → ℤ,
      ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
        (cuts.map fun C => C.weight * C.responseOf F.kernel ‖freqVec L n‖).sum := by
  let w_n : (Fin d → ℤ) → ℝ := fun n =>
    ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2
  have hw_nn : ∀ n, 0 ≤ w_n n := fun _ => sq_nonneg _
  have hw_sum : Summable w_n := (hasSum_sq_mFourierCoeff_indicator hS).summable
  induction cuts with
  | nil => simp
  | cons C rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hMC : Summable (fun n : Fin d → ℤ =>
        w_n n * (C.weight * C.responseOf F.kernel ‖freqVec L n‖)) := by
      let BC : ℝ := C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|
      refine Summable.of_norm_bounded (hw_sum.mul_right BC) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n), abs_mul,
        abs_of_nonneg C.weight_nonneg]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (C.abs_responseOf_le F.abs_kernel_le_one _) C.weight_nonneg)
        (hw_nn n)
    have hMrest : Summable (fun n : Fin d → ℤ =>
        w_n n * (rest.map fun D => D.weight * D.responseOf F.kernel ‖freqVec L n‖).sum) := by
      let Brest : ℝ :=
        (rest.map fun D => D.weight * ∑ i : Fin D.arity, ∑ j : Fin D.arity, |D.coeff i j|).sum
      refine Summable.of_norm_bounded (hw_sum.mul_right Brest) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
      exact mul_le_mul_of_nonneg_left
        (PlanarHypermetricCut.abs_weighted_sum_le rest F.abs_kernel_le_one _) (hw_nn n)
    have hsplit : (fun n : Fin d → ℤ =>
        w_n n * (C.weight * C.responseOf F.kernel ‖freqVec L n‖ +
          (rest.map fun D => D.weight * D.responseOf F.kernel ‖freqVec L n‖).sum)) =
        fun n => w_n n * (C.weight * C.responseOf F.kernel ‖freqVec L n‖) +
          w_n n * (rest.map fun D => D.weight * D.responseOf F.kernel ‖freqVec L n‖).sum := by
      ext n; ring
    change 0 ≤ ∑' n : Fin d → ℤ,
      w_n n * (C.weight * C.responseOf F.kernel ‖freqVec L n‖ +
        (rest.map fun D => D.weight * D.responseOf F.kernel ‖freqVec L n‖).sum)
    rw [hsplit, Summable.tsum_add hMC hMrest]
    have hC0 : 0 ≤ ∑' n : Fin d → ℤ, w_n n * (C.weight * C.responseOf F.kernel ‖freqVec L n‖) := by
      have hmul : (fun n : Fin d → ℤ => w_n n * (C.weight * C.responseOf F.kernel ‖freqVec L n‖)) =
          fun n => C.weight * (w_n n * C.responseOf F.kernel ‖freqVec L n‖) := by ext n; ring
      rw [hmul, tsum_mul_left]
      exact mul_nonneg C.weight_nonneg (F.planarHypermetricCut_spectral_nonneg L hS C)
    exact add_nonneg hC0 ih

/-! ## Isotropic Full-Space Rotation Frames and Quadratic Spectral Cuts -/

/-- A measure-theoretic full-space rotation frame `(domain, rotMap, kernel)` in `ℝ^d`:
a positive-finite-measure parameter domain `domain ⊆ Ω`, a measurable family of linear-isometric
rotations `rotMap q : ℝ^d → ℝ^d`, and the resulting radial cosine-averaging kernel
`kernel : ℝ → ℝ` (`|kernel| ≤ 1`). -/
structure IsotropicRotationFrame (d : ℕ) (Ω : Type*) [MeasureSpace Ω] where
  domain : Set Ω
  rotMap : Ω → Space d → Space d
  kernel : ℝ → ℝ
  measurableSet_domain : MeasurableSet domain
  volume_domain_lt_top : volume domain < ⊤
  volume_domain_toReal_pos : 0 < (volume domain).toReal
  measurable_rotMap : ∀ v : Space d, Measurable (fun q : Ω => rotMap q v)
  rotMap_sub : ∀ {q : Ω}, q ∈ domain → ∀ x y : Space d, rotMap q (x - y) = rotMap q x - rotMap q y
  norm_rotMap : ∀ {q : Ω}, q ∈ domain → ∀ v : Space d, ‖rotMap q v‖ = ‖v‖
  setIntegral_cos_inner : ∀ (ξ v : Space d),
    (∫ q in domain, Real.cos (inner ℝ ξ (rotMap q v))) =
      kernel (‖ξ‖ * ‖v‖) * (volume domain).toReal
  abs_kernel_le_one : ∀ t : ℝ, |kernel t| ≤ 1

/-- **Isotropic Rotation-Frame Torus Correlation Formula**:
Integrating the torus autocorrelation over `q ∈ F.domain` yields
`(volume F.domain).toReal * ∑' n, ‖f̂(n)‖² * F.kernel (‖freqVec L n‖ * ‖h‖)`. -/
theorem IsotropicRotationFrame.isotropic_correlation_eq_tsum {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (F : IsotropicRotationFrame d Ω) (L : ℝ) {S : Set (UnitAddTorus (Fin d))}
    (hS : MeasurableSet S) (h : Space d) :
    (∫ q in F.domain,
      ∫ u : UnitAddTorus (Fin d),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ))
            (u + torusProj ((L + 2)⁻¹ • F.rotMap q h))) =
      (volume F.domain).toReal *
        ∑' n : Fin d → ℤ,
          ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
            F.kernel (‖freqVec L n‖ * ‖h‖) := by
  let fC : UnitAddTorus (Fin d) → ℂ := S.indicator (fun _ => (1 : ℂ))
  let w_n : (Fin d → ℤ) → ℝ := fun n => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2
  have hw_sum : Summable w_n := (hasSum_sq_mFourierCoeff_indicator hS).summable
  let G : (Fin d → ℤ) → Ω → ℝ := fun n q =>
    w_n n * Real.cos (inner ℝ (freqVec L n) (F.rotMap q h))
  let g : Ω → ℝ := fun q =>
    ∫ u : UnitAddTorus (Fin d),
      S.indicator (fun _ => (1 : ℝ)) u *
        S.indicator (fun _ => (1 : ℝ))
          (u + torusProj ((L + 2)⁻¹ • F.rotMap q h))
  let μR : Measure Ω := volume.restrict F.domain
  have hμR_fin : IsFiniteMeasure μR := ⟨by simp [μR, F.volume_domain_lt_top]⟩
  have hG_meas : ∀ n : Fin d → ℤ, AEStronglyMeasurable (G n) μR := by
    intro n
    have hm : Measurable (G n) :=
      measurable_const.mul
        (Real.continuous_cos.measurable.comp
          ((continuous_const.inner continuous_id).measurable.comp (F.measurable_rotMap h)))
    exact hm.aestronglyMeasurable
  have h_bound : ∀ n : Fin d → ℤ, ∀ᵐ q ∂μR, ‖G n q‖ ≤ w_n n := by
    intro n
    refine Filter.Eventually.of_forall fun q => ?_
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
  have bound_summable : ∀ᵐ _ ∂μR, Summable w_n := Filter.Eventually.of_forall fun _ => hw_sum
  have bound_integrable : Integrable (fun _ : Ω => ∑' n, w_n n) μR :=
    integrable_const _
  have h_lim : ∀ᵐ q ∂μR, HasSum (fun n => G n q) (g q) :=
    Filter.Eventually.of_forall fun q => torus_autocorrelation_hasSum L hS (F.rotMap q h)
  have hhasSum :=
    MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun n _ => w_n n) hG_meas h_bound bound_summable bound_integrable h_lim
  have hterm_int : ∀ n : Fin d → ℤ,
      (∫ q, G n q ∂μR) =
        (volume F.domain).toReal * (w_n n * F.kernel (‖freqVec L n‖ * ‖h‖)) := by
    intro n
    dsimp only [G, μR]
    rw [MeasureTheory.integral_const_mul, F.setIntegral_cos_inner (freqVec L n) h]
    ring
  simp_rw [hterm_int] at hhasSum
  rw [← hhasSum.tsum_eq, tsum_mul_left]

/-- **Thickened-Band Vanishing for `IsotropicRotationFrame`**:
If `K ⊆ centeredCube d L` is compact and avoids distances in `(1 - η, 1 + η)` (`0 < L`, `η < 1 / 2`),
and `e : Space d` has unit norm, then `∑' n, ‖f̂(n)‖² * F.kernel (ρ * ‖freqVec L n‖) = 0` for every
`ρ ∈ (1 - η, 1 + η)`. -/
theorem IsotropicRotationFrame.kernel_band_eq_zero {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (F : IsotropicRotationFrame d Ω) {e : Space d} (he : ‖e‖ = 1)
    {L η : ℝ} (hL : 0 < L) (hη_lt : η < 1 / 2)
    {K : Set (Space d)} (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube d L)
    (hK_gap : ∀ ⦃x : Space d⦄, x ∈ K → ∀ ⦃y : Space d⦄, y ∈ K →
      dist x y ∉ Set.Ioo (1 - η) (1 + η))
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (1 - η) (1 + η)) :
    (∑' n : Fin d → ℤ,
      ‖UnitAddTorus.mFourierCoeff
        ((scaledTorusSet L K).indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
        F.kernel (ρ * ‖freqVec L n‖)) = 0 := by
  let S : Set (UnitAddTorus (Fin d)) := scaledTorusSet L K
  have hS_meas : MeasurableSet S := measurableSet_scaledTorusSet L hK_comp
  let fR : UnitAddTorus (Fin d) → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hρ_pos : 0 < ρ := by linarith [hρ.1, hη_lt]
  let hvec : Space d := ρ • e
  have hh_norm : ‖hvec‖ = ρ := by
    dsimp only [hvec]
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hρ_pos]
  have hiso := F.isotropic_correlation_eq_tsum L hS_meas hvec
  rw [hh_norm] at hiso
  have h_lhs_zero :
      (∫ q in F.domain,
        ∫ u : UnitAddTorus (Fin d),
          fR u * fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q hvec))) = 0 := by
    have h0 : ∀ q ∈ F.domain,
        (∫ u : UnitAddTorus (Fin d),
          fR u * fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q hvec))) = 0 := by
      intro q hq
      have hq_norm : ‖F.rotMap q hvec‖ ∈ Set.Ioo (1 - η) (1 + η) := by
        rw [F.norm_rotMap hq hvec, hh_norm]; exact hρ
      have hpt0 : ∀ u : UnitAddTorus (Fin d),
          fR u * fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q hvec)) = 0 := by
        intro u; dsimp only [fR]
        by_cases hu : u ∈ S
        · have hnot : u + torusProj ((L + 2)⁻¹ • F.rotMap q hvec) ∉ S :=
            scaledTorusSet_disjoint_shift hL hη_lt hK_cube hK_gap hq_norm hu
          simp [hu, hnot]
        · simp [hu]
      simp [hpt0]
    rw [MeasureTheory.setIntegral_congr_fun F.measurableSet_domain h0]; simp
  rw [h_lhs_zero] at hiso
  have hzero := (mul_eq_zero.mp hiso.symm).resolve_left F.volume_domain_toReal_pos.ne'
  convert hzero using 1
  refine tsum_congr fun n => ?_
  rw [mul_comm ρ]

/-- **Spectral Nonnegativity of Pointwise-Nonnegative Quadratic Cuts under `IsotropicRotationFrame`**:
Whenever a finite configuration `pts : Fin m → Space d` with quadratic weights `coeff` satisfies
pointwise nonnegativity on every rotated-translated copy in `S`, its radial spectral sum is
nonnegative. -/
theorem IsotropicRotationFrame.quadric_spectral_nonneg {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (F : IsotropicRotationFrame d Ω) (L : ℝ) {S : Set (UnitAddTorus (Fin d))}
    (hS : MeasurableSet S) {m : ℕ} (pts : Fin m → Space d) (coeff : Fin m → Fin m → ℝ)
    (hpt : ∀ q ∈ F.domain, ∀ u : UnitAddTorus (Fin d),
      0 ≤ ∑ i : Fin m, ∑ j : Fin m,
        coeff i j *
          (S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts i))) *
            S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts j))))) :
    0 ≤ ∑' n : Fin d → ℤ,
      ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
        (∑ i : Fin m, ∑ j : Fin m, coeff i j * F.kernel (‖freqVec L n‖ * dist (pts i) (pts j))) := by
  let fR : UnitAddTorus (Fin d) → ℝ := S.indicator (fun _ => (1 : ℝ))
  let fC : UnitAddTorus (Fin d) → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hfR_meas : Measurable fR := measurable_const.indicator hS
  have htorus_nonneg : ∀ q ∈ F.domain,
      0 ≤ ∑ i : Fin m, ∑ j : Fin m,
        coeff i j *
          ∫ u : UnitAddTorus (Fin d),
            fR u * fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts j - pts i))) := by
    intro q hq
    have hint_pair : ∀ i j : Fin m,
        Integrable (fun u : UnitAddTorus (Fin d) =>
          coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts i))) *
              fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts j))))) volume := by
      intro i j
      have hm1 : Measurable (fun u => fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts i)))) :=
        hfR_meas.comp (continuous_id.add continuous_const).measurable
      have hm2 : Measurable (fun u => fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts j)))) :=
        hfR_meas.comp (continuous_id.add continuous_const).measurable
      refine Integrable.of_bound (measurable_const.mul (hm1.mul hm2)).aestronglyMeasurable
        |coeff i j| (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hb1 : |fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts i)))| ≤ 1 := by
        dsimp only [fR]
        by_cases h1 : u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts i)) ∈ S <;> simp [h1]
      have hb2 : |fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts j)))| ≤ 1 := by
        dsimp only [fR]
        by_cases h2 : u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts j)) ∈ S <;> simp [h2]
      have hb12 : |fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts i))) *
          fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts j)))| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg (fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts i))))]
      exact mul_le_of_le_one_right (abs_nonneg _) hb12
    have hint_outer : ∀ i : Fin m,
        Integrable (fun u : UnitAddTorus (Fin d) =>
          ∑ j : Fin m, coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts i))) *
              fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts j))))) volume :=
      fun i => integrable_finsetSum _ fun j _ => hint_pair i j
    have h0 : (0 : ℝ) ≤ ∫ u : UnitAddTorus (Fin d),
        ∑ i : Fin m, ∑ j : Fin m, coeff i j *
          (fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts i))) *
            fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts j)))) :=
      MeasureTheory.integral_nonneg (fun u => hpt q hq u)
    rw [integral_finsetSum _ fun i _ => hint_outer i] at h0
    have hshift : ∀ i j : Fin m,
        (∫ u : UnitAddTorus (Fin d),
          coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts i))) *
              fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts j))))) =
        coeff i j *
          ∫ v : UnitAddTorus (Fin d),
            fR v * fR (v + torusProj ((L + 2)⁻¹ • F.rotMap q (pts j - pts i))) := by
      intro i j
      rw [MeasureTheory.integral_const_mul]
      congr 1
      let wi : UnitAddTorus (Fin d) := torusProj ((L + 2)⁻¹ • F.rotMap q (pts i))
      have hmp := measurePreserving_torus_add_right wi
      have hemb : MeasurableEmbedding (fun u : UnitAddTorus (Fin d) => u + wi) :=
        (Homeomorph.addRight wi).measurableEmbedding
      have hdiff : ∀ v : UnitAddTorus (Fin d),
          (v - wi) + torusProj ((L + 2)⁻¹ • F.rotMap q (pts j)) =
            v + torusProj ((L + 2)⁻¹ • F.rotMap q (pts j - pts i)) := by
        intro v
        rw [F.rotMap_sub hq (pts j) (pts i), smul_sub, torusProj_sub]
        dsimp only [wi]; abel
      have hcomp := hmp.integral_comp hemb (fun v : UnitAddTorus (Fin d) =>
        fR v * fR ((v - wi) + torusProj ((L + 2)⁻¹ • F.rotMap q (pts j))))
      have hcomp' :
          (∫ x : UnitAddTorus (Fin d),
            fR (x + wi) * fR (x + torusProj ((L + 2)⁻¹ • F.rotMap q (pts j)))) =
          ∫ y : UnitAddTorus (Fin d),
            fR y * fR ((y - wi) + torusProj ((L + 2)⁻¹ • F.rotMap q (pts j))) := by
        convert hcomp using 2; ext x; rw [add_sub_cancel_right]
      dsimp only [wi] at hcomp' hdiff
      rw [hcomp']; simp_rw [hdiff]
    refine h0.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint_pair i j]
    exact Finset.sum_congr rfl fun j _ => hshift i j
  have hint_q_pair : ∀ i j : Fin m,
      IntegrableOn (fun q : Ω =>
        coeff i j *
          ∫ u : UnitAddTorus (Fin d),
            fR u * fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts j - pts i))))
        F.domain volume := by
    intro i j
    let μR : Measure Ω := volume.restrict F.domain
    have hμR_fin : IsFiniteMeasure μR := ⟨by simp [μR, F.volume_domain_lt_top]⟩
    let Φ : Ω × UnitAddTorus (Fin d) → ℝ := fun qu =>
      fR qu.2 * fR (qu.2 + torusProj ((L + 2)⁻¹ • F.rotMap qu.1 (pts j - pts i)))
    have hΦ_meas : Measurable Φ := by
      have hm_shift : Measurable (fun qu : Ω × UnitAddTorus (Fin d) =>
          qu.2 + torusProj ((L + 2)⁻¹ • F.rotMap qu.1 (pts j - pts i))) :=
        measurable_snd.add
          ((continuous_torusProj d).measurable.comp
            ((continuous_const_smul ((L + 2)⁻¹)).measurable.comp
              ((F.measurable_rotMap (pts j - pts i)).comp measurable_fst)))
      exact (hfR_meas.comp measurable_snd).mul (hfR_meas.comp hm_shift)
    have hΦ_int : Integrable Φ (μR.prod volume) := by
      refine Integrable.of_bound hΦ_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun qu => ?_)
      dsimp only [Φ, fR]
      by_cases h1 : qu.2 ∈ S <;>
        by_cases h2 : qu.2 + torusProj ((L + 2)⁻¹ • F.rotMap qu.1 (pts j - pts i)) ∈ S <;>
        simp [h1, h2]
    exact (hΦ_int.integral_prod_left).const_mul (coeff i j)
  have hint_q_outer : ∀ i : Fin m,
      IntegrableOn (fun q : Ω =>
        ∑ j : Fin m, coeff i j *
          ∫ u : UnitAddTorus (Fin d),
            fR u * fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts j - pts i))))
        F.domain volume :=
    fun i => integrable_finsetSum _ fun j _ => hint_q_pair i j
  have hQ0 := setIntegral_nonneg (μ := volume) F.measurableSet_domain htorus_nonneg
  rw [integral_finsetSum _ fun i _ => hint_q_outer i] at hQ0
  have hQ_eval :
      (∑ i : Fin m,
        ∫ q in F.domain,
          ∑ j : Fin m, coeff i j *
            ∫ u : UnitAddTorus (Fin d),
              fR u * fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts j - pts i)))) =
      (volume F.domain).toReal *
        ∑' n : Fin d → ℤ,
          ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
            (∑ i : Fin m, ∑ j : Fin m, coeff i j * F.kernel (‖freqVec L n‖ * dist (pts i) (pts j))) := by
    have hw_sum : Summable (fun n : Fin d → ℤ => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2) :=
      (hasSum_sq_mFourierCoeff_indicator hS).summable
    have hpair_sum : ∀ i j : Fin m,
        Summable (fun n : Fin d → ℤ =>
          coeff i j * (‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
            F.kernel (‖freqVec L n‖ * dist (pts i) (pts j)))) := by
      intro i j
      refine Summable.mul_left (coeff i j) ?_
      refine Summable.of_norm_bounded hw_sum fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) (F.abs_kernel_le_one _)
    calc (∑ i : Fin m,
          ∫ q in F.domain,
            ∑ j : Fin m, coeff i j *
              ∫ u : UnitAddTorus (Fin d),
                fR u * fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts j - pts i))))
      _ = ∑ i : Fin m, ∑ j : Fin m,
            coeff i j *
              ∫ q in F.domain, ∫ u : UnitAddTorus (Fin d),
                fR u * fR (u + torusProj ((L + 2)⁻¹ • F.rotMap q (pts j - pts i))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => hint_q_pair i j]
          exact Finset.sum_congr rfl fun j _ => integral_const_mul (coeff i j) _
      _ = (volume F.domain).toReal *
            ∑ i : Fin m, ∑ j : Fin m,
              ∑' n : Fin d → ℤ,
                coeff i j * (‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
                  F.kernel (‖freqVec L n‖ * dist (pts i) (pts j))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [fR, fC]
          rw [F.isotropic_correlation_eq_tsum L hS (pts j - pts i)]
          have hdist_eq : ‖pts j - pts i‖ = dist (pts i) (pts j) := by
            rw [← dist_eq_norm, dist_comm]
          rw [hdist_eq]
          have hmul_eq :
              coeff i j *
                ((volume F.domain).toReal *
                  ∑' (n : Fin d → ℤ),
                    ‖UnitAddTorus.mFourierCoeff (S.indicator fun _ => (1 : ℂ)) n‖ ^ 2 *
                      F.kernel (‖freqVec L n‖ * dist (pts i) (pts j))) =
              (volume F.domain).toReal *
                (coeff i j *
                  ∑' (n : Fin d → ℤ),
                    ‖UnitAddTorus.mFourierCoeff (S.indicator fun _ => (1 : ℂ)) n‖ ^ 2 *
                      F.kernel (‖freqVec L n‖ * dist (pts i) (pts j))) := by
            ring
          rw [hmul_eq]; congr 1; rw [← tsum_mul_left]
      _ = (volume F.domain).toReal *
            ∑' n : Fin d → ℤ,
              ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
                (∑ i : Fin m, ∑ j : Fin m,
                  coeff i j * F.kernel (‖freqVec L n‖ * dist (pts i) (pts j))) := by
          congr 1
          have hinner_tsum : ∀ i : Fin m,
              (∑ j : Fin m,
                ∑' n : Fin d → ℤ,
                  coeff i j * (‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
                    F.kernel (‖freqVec L n‖ * dist (pts i) (pts j)))) =
              ∑' n : Fin d → ℤ,
                ∑ j : Fin m,
                  coeff i j * (‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
                    F.kernel (‖freqVec L n‖ * dist (pts i) (pts j))) :=
            fun i => (Summable.tsum_finsetSum fun j _ => hpair_sum i j).symm
          simp_rw [hinner_tsum]
          rw [← Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => hpair_sum i j]
          refine tsum_congr fun n => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [fC]; ring
  rw [hQ_eval] at hQ0
  exact nonneg_of_mul_nonneg_right hQ0 F.volume_domain_toReal_pos

/-! ## General Spectral Dual and Radial Dual Density Bounds in `ℝ^d` -/

/-- **General Spectral Dual Compact Volume Bound in `ℝ^d`**:
If a bounded radial profile `H : ℝ → ℝ` satisfies `1 ≤ H 0`, `0 ≤ H t` for all `t > 0`, and
`∑' n, ‖f̂(n)‖² * H ‖freqVec L n‖ ≤ B * δ` for `S = scaledTorusSet L K` (`B ≥ 0`), then
`(volume K).toReal ≤ B * (L + 2) ^ d`. -/
theorem compact_volume_le_of_spectralDual {d : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {H : ℝ → ℝ} (hH_bdd : ∃ M : ℝ, ∀ t : ℝ, |H t| ≤ M)
    (h_zero : 1 ≤ H 0) (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ H t)
    {L : ℝ} (hL : 0 < L) {K : Set (Space d)}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube d L)
    (h_upper :
      (∑' n : Fin d → ℤ,
        ‖UnitAddTorus.mFourierCoeff
          ((scaledTorusSet L K).indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
          H ‖freqVec L n‖) ≤
      B * (∫ u : UnitAddTorus (Fin d),
        (scaledTorusSet L K).indicator (fun _ => (1 : ℝ)) u)) :
    (volume K).toReal ≤ B * (L + 2) ^ d := by
  let S : Set (UnitAddTorus (Fin d)) := scaledTorusSet L K
  have hS_meas : MeasurableSet S := measurableSet_scaledTorusSet L hK_comp
  let fR : UnitAddTorus (Fin d) → ℝ := S.indicator (fun _ => (1 : ℝ))
  let fC : UnitAddTorus (Fin d) → ℂ := S.indicator (fun _ => (1 : ℂ))
  let δ : ℝ := ∫ u : UnitAddTorus (Fin d), fR u
  have hδ_eq : δ = (volume K).toReal / (L + 2) ^ d :=
    integral_indicator_scaledTorusSet hL hK_comp hK_cube
  have hδ_nn : 0 ≤ δ := by
    rw [hδ_eq]; exact div_nonneg ENNReal.toReal_nonneg (pow_nonneg (by linarith) d)
  let w_n : (Fin d → ℤ) → ℝ := fun n => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2
  have hw_nn : ∀ n, 0 ≤ w_n n := fun _ => sq_nonneg _
  have hw_hasSum : HasSum w_n δ := hasSum_sq_mFourierCoeff_indicator hS_meas
  have hw_sum : Summable w_n := hw_hasSum.summable
  have hw_zero : w_n 0 = δ ^ 2 := by
    dsimp only [w_n, fC, fR, δ]
    rw [mFourierCoeff_indicator_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rcases hH_bdd with ⟨M, hM⟩
  have hsum_H : Summable (fun n : Fin d → ℤ => w_n n * H ‖freqVec L n‖) := by
    refine Summable.of_norm_bounded (hw_sum.mul_right M) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
    exact mul_le_mul_of_nonneg_left (hM _) (hw_nn n)
  have h_lower : δ ^ 2 ≤ ∑' n : Fin d → ℤ, w_n n * H ‖freqVec L n‖ := by
    have hterm_nn : ∀ n : Fin d → ℤ, 0 ≤ w_n n * H ‖freqVec L n‖ := by
      intro n
      by_cases hn : n = 0
      · subst hn
        rw [freqVec_zero, norm_zero]
        exact mul_nonneg (hw_nn 0) (zero_le_one.trans h_zero)
      · exact mul_nonneg (hw_nn n) (h_pos ‖freqVec L n‖ (norm_freqVec_pos hL hn))
    have h0_le := Summable.le_tsum hsum_H 0 (fun n _ => hterm_nn n)
    rw [freqVec_zero, norm_zero, hw_zero] at h0_le
    nlinarith [sq_nonneg δ, h_zero, h0_le]
  have hδ2_le : δ ^ 2 ≤ B * δ := h_lower.trans h_upper
  have hδ_le_B : δ ≤ B := by
    rcases eq_or_lt_of_le hδ_nn with h0 | hpos
    · rw [← h0]; exact hB
    · nlinarith
  have hPd : 0 < (L + 2) ^ d := pow_pos (by linarith) d
  rw [hδ_eq, div_le_iff₀ hPd] at hδ_le_B
  exact hδ_le_B

/-- General radial dual spectral profile combining an objective constant `B`, a list of
scalar-weighted radial basis terms `terms : List (ℝ × (ℝ → ℝ))`, and a list of planar integer
hypermetric cuts evaluated against a spherical kernel `ω : ℝ → ℝ`. -/
def radialDualProfile (B : ℝ) (terms : List (ℝ × (ℝ → ℝ)))
    (ω : ℝ → ℝ) (cuts : List PlanarHypermetricCut) (t : ℝ) : ℝ :=
  B + (terms.map fun p => p.1 * p.2 t).sum -
    (cuts.map fun C => C.weight * C.responseOf ω t).sum

theorem abs_radialDualProfile_le (B : ℝ) (terms : List (ℝ × (ℝ → ℝ)))
    (ω : ℝ → ℝ) (cuts : List PlanarHypermetricCut)
    (h_terms_bdd : ∀ p ∈ terms, ∀ x, |p.2 x| ≤ 1)
    (hω : ∀ x, |ω x| ≤ 1) (t : ℝ) :
    |radialDualProfile B terms ω cuts t| ≤
      |B| + (terms.map fun p => |p.1|).sum +
        (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum := by
  unfold radialDualProfile
  have hterms : |(terms.map fun p => p.1 * p.2 t).sum| ≤ (terms.map fun p => |p.1|).sum := by
    induction terms with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hp : |p.1 * p.2 t| ≤ |p.1| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (h_terms_bdd p (List.mem_cons_self ..) t)
      have hps : |(ps.map fun q => q.1 * q.2 t).sum| ≤ (ps.map fun q => |q.1|).sum :=
        ih (fun q hq => h_terms_bdd q (List.mem_cons_of_mem p hq))
      exact (abs_add_le _ _).trans (add_le_add hp hps)
  have hcuts := PlanarHypermetricCut.abs_weighted_sum_le cuts hω t
  calc |B + (terms.map fun p => p.1 * p.2 t).sum -
        (cuts.map fun C => C.weight * C.responseOf ω t).sum|
    _ ≤ |B + (terms.map fun p => p.1 * p.2 t).sum| +
          |(cuts.map fun C => C.weight * C.responseOf ω t).sum| := abs_sub _ _
    _ ≤ (|B| + |(terms.map fun p => p.1 * p.2 t).sum|) +
          |(cuts.map fun C => C.weight * C.responseOf ω t).sum| := by
        linarith [abs_add_le B (terms.map fun p => p.1 * p.2 t).sum]
    _ ≤ |B| + (terms.map fun p => |p.1|).sum +
          (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum := by
        linarith

private theorem tsum_terms_eq_zero {ι : Type*}
    {w_n t_n : ι → ℝ} (hw_nn : ∀ n, 0 ≤ w_n n) (hw_sum : Summable w_n)
    (terms : List (ℝ × (ℝ → ℝ)))
    (h_terms_bdd : ∀ p ∈ terms, ∀ x, |p.2 x| ≤ 1)
    (h_terms_zero : ∀ p ∈ terms, (∑' n : ι, w_n n * p.2 (t_n n)) = 0) :
    Summable (fun n : ι => w_n n * (terms.map fun p => p.1 * p.2 (t_n n)).sum) ∧
      (∑' n : ι, w_n n * (terms.map fun p => p.1 * p.2 (t_n n)).sum) = 0 := by
  induction terms with
  | nil =>
    refine ⟨by simp, by simp⟩
  | cons p ps ih =>
    have hp_bdd : ∀ x, |p.2 x| ≤ 1 := h_terms_bdd p (List.mem_cons_self ..)
    have hp_zero : (∑' n : ι, w_n n * p.2 (t_n n)) = 0 := h_terms_zero p (List.mem_cons_self ..)
    have ⟨hps_sum, hps_zero⟩ :=
      ih (fun q hq => h_terms_bdd q (List.mem_cons_of_mem p hq))
        (fun q hq => h_terms_zero q (List.mem_cons_of_mem p hq))
    have hp_sum : Summable (fun n : ι => w_n n * (p.1 * p.2 (t_n n))) := by
      refine Summable.of_norm_bounded (hw_sum.mul_right |p.1|) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n), abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg _) (hp_bdd _)) (hw_nn n)
    have hsplit : (fun n : ι =>
        w_n n * (((p :: ps).map fun q => q.1 * q.2 (t_n n)).sum)) =
        fun n => w_n n * (p.1 * p.2 (t_n n)) +
          w_n n * (ps.map fun q => q.1 * q.2 (t_n n)).sum := by
      ext n; simp only [List.map_cons, List.sum_cons]; ring
    rw [hsplit]
    refine ⟨hp_sum.add hps_sum, ?_⟩
    rw [Summable.tsum_add hp_sum hps_sum, hps_zero, add_zero]
    have hmul : (fun n : ι => w_n n * (p.1 * p.2 (t_n n))) =
        fun n => p.1 * (w_n n * p.2 (t_n n)) := by ext n; ring
    rw [hmul, tsum_mul_left, hp_zero, mul_zero]

/-- **Master Radial-Dual Compact Volume Bound in `ℝ^d`**:
Given any `PlanarRotationFrame d Ω`, bounded radial basis terms vanishing whenever the frame kernel
vanishes on a thickened band `(1 - η, 1 + η)`, and planar integer hypermetric cuts forming a
certified `radialDualProfile`, every compact unit-distance-avoiding `K ⊆ centeredCube d L` obeys
`(volume K).toReal ≤ B * (L + 2) ^ d`. -/
theorem compact_volume_le_of_radialDual {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (F : PlanarRotationFrame d Ω) {B : ℝ} (hB : 0 ≤ B)
    (terms : List (ℝ × (ℝ → ℝ)))
    (h_terms_bdd : ∀ p ∈ terms, ∀ x, |p.2 x| ≤ 1)
    (h_terms_zero : ∀ {w_n t_n : (Fin d → ℤ) → ℝ} {η : ℝ},
      (∀ n, 0 ≤ w_n n) → Summable w_n →
      0 < η → η < 1 / 2 →
      (∀ ρ ∈ Set.Ioo (1 - η) (1 + η), (∑' n : Fin d → ℤ, w_n n * F.kernel (ρ * t_n n)) = 0) →
      ∀ p ∈ terms, (∑' n : Fin d → ℤ, w_n n * p.2 (t_n n)) = 0)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ radialDualProfile B terms F.kernel cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ radialDualProfile B terms F.kernel cuts t)
    {L : ℝ} (hL : 0 < L) {K : Set (Space d)}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube d L)
    (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ B * (L + 2) ^ d := by
  refine compact_volume_le_of_spectralDual hB
    ⟨|B| + (terms.map fun p => |p.1|).sum +
        (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum,
      abs_radialDualProfile_le B terms F.kernel cuts h_terms_bdd F.abs_kernel_le_one⟩
    h_zero h_pos hL hK_comp hK_cube ?_
  obtain ⟨η, hη_pos, hη_lt, hK_gap⟩ := exists_thickened_unit_distance_gap hK_comp hK_avoid
  let S : Set (UnitAddTorus (Fin d)) := scaledTorusSet L K
  have hS_meas : MeasurableSet S := measurableSet_scaledTorusSet L hK_comp
  let fR : UnitAddTorus (Fin d) → ℝ := S.indicator (fun _ => (1 : ℝ))
  let fC : UnitAddTorus (Fin d) → ℂ := S.indicator (fun _ => (1 : ℂ))
  let δ : ℝ := ∫ u : UnitAddTorus (Fin d), fR u
  let w_n : (Fin d → ℤ) → ℝ := fun n => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2
  have hw_nn : ∀ n, 0 ≤ w_n n := fun _ => sq_nonneg _
  have hw_hasSum : HasSum w_n δ := hasSum_sq_mFourierCoeff_indicator hS_meas
  have hw_sum : Summable w_n := hw_hasSum.summable
  let t_n : (Fin d → ℤ) → ℝ := fun n => ‖freqVec L n‖
  have h_band : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : Fin d → ℤ, w_n n * F.kernel (ρ * t_n n)) = 0 :=
    fun _ hρ => F.kernel_band_eq_zero hL hη_lt hK_comp hK_cube hK_gap hρ
  have h_each_zero := h_terms_zero hw_nn hw_sum hη_pos hη_lt h_band
  have ⟨hsum_terms, hterms_zero⟩ :=
    tsum_terms_eq_zero hw_nn hw_sum terms h_terms_bdd h_each_zero
  have hsum_B : Summable (fun n : Fin d → ℤ => w_n n * B) := hw_sum.mul_right B
  have hsum_cuts : Summable (fun n : Fin d → ℤ =>
      w_n n * (cuts.map fun C => C.weight * C.responseOf F.kernel (t_n n)).sum) := by
    let Bc : ℝ :=
      (cuts.map fun D => D.weight * ∑ i : Fin D.arity, ∑ j : Fin D.arity, |D.coeff i j|).sum
    refine Summable.of_norm_bounded (hw_sum.mul_right Bc) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
    exact mul_le_mul_of_nonneg_left
      (PlanarHypermetricCut.abs_weighted_sum_le cuts F.abs_kernel_le_one _) (hw_nn n)
  have hexpand : (fun n : Fin d → ℤ =>
      w_n n * radialDualProfile B terms F.kernel cuts (t_n n)) =
      fun n => (w_n n * B + w_n n * (terms.map fun p => p.1 * p.2 (t_n n)).sum) -
        w_n n * (cuts.map fun C => C.weight * C.responseOf F.kernel (t_n n)).sum := by
    ext n; unfold radialDualProfile; ring
  change (∑' n : Fin d → ℤ, w_n n * radialDualProfile B terms F.kernel cuts (t_n n)) ≤ B * δ
  rw [hexpand, Summable.tsum_sub (hsum_B.add hsum_terms) hsum_cuts,
    Summable.tsum_add hsum_B hsum_terms, hterms_zero, add_zero]
  have hB_eval : (∑' n : Fin d → ℤ, w_n n * B) = B * δ := by
    have : (fun n : Fin d → ℤ => w_n n * B) = fun n => B * w_n n := by ext n; ring
    rw [this, tsum_mul_left, hw_hasSum.tsum_eq]
  rw [hB_eval]
  have hcuts_nn : 0 ≤ ∑' n : Fin d → ℤ,
      w_n n * (cuts.map fun C => C.weight * C.responseOf F.kernel (t_n n)).sum :=
    F.planarHypermetricCutList_spectral_nonneg L hS_meas cuts
  linarith

/-- **Measurable Set Upper Density Bound in `ℝ^d` from a Certified Radial Dual Profile**. -/
theorem upperCubeDensity_le_of_radialDual {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (F : PlanarRotationFrame d Ω) {B : ℝ} (hB : 0 ≤ B)
    (terms : List (ℝ × (ℝ → ℝ)))
    (h_terms_bdd : ∀ p ∈ terms, ∀ x, |p.2 x| ≤ 1)
    (h_terms_zero : ∀ {w_n t_n : (Fin d → ℤ) → ℝ} {η : ℝ},
      (∀ n, 0 ≤ w_n n) → Summable w_n →
      0 < η → η < 1 / 2 →
      (∀ ρ ∈ Set.Ioo (1 - η) (1 + η), (∑' n : Fin d → ℤ, w_n n * F.kernel (ρ * t_n n)) = 0) →
      ∀ p ∈ terms, (∑' n : Fin d → ℤ, w_n n * p.2 (t_n n)) = 0)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ radialDualProfile B terms F.kernel cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ radialDualProfile B terms F.kernel cuts t)
    {A : Set (Space d)} (hA_meas : NullMeasurableSet A volume)
    (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  upperCubeDensity_le_of_compact_volume_bound
    (fun hL _ hK_comp hK_cube hK_avoid =>
      compact_volume_le_of_radialDual F hB terms h_terms_bdd h_terms_zero cuts
        h_zero h_pos hL hK_comp hK_cube hK_avoid)
    hA_meas hA_avoid

/-- **Supreme `d`-Dimensional Unit-Distance-Avoiding Density Bound (`m₁(ℝ^d) ≤ B`) from a
Certified Radial Dual Profile**. -/
theorem unitDistanceSupremeDensity_le_of_radialDual {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (F : PlanarRotationFrame d Ω) {B : ℝ} (hB : 0 ≤ B)
    (terms : List (ℝ × (ℝ → ℝ)))
    (h_terms_bdd : ∀ p ∈ terms, ∀ x, |p.2 x| ≤ 1)
    (h_terms_zero : ∀ {w_n t_n : (Fin d → ℤ) → ℝ} {η : ℝ},
      (∀ n, 0 ≤ w_n n) → Summable w_n →
      0 < η → η < 1 / 2 →
      (∀ ρ ∈ Set.Ioo (1 - η) (1 + η), (∑' n : Fin d → ℤ, w_n n * F.kernel (ρ * t_n n)) = 0) →
      ∀ p ∈ terms, (∑' n : Fin d → ℤ, w_n n * p.2 (t_n n)) = 0)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ radialDualProfile B terms F.kernel cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ radialDualProfile B terms F.kernel cuts t) :
    unitDistanceSupremeDensity d ≤ B :=
  unitDistanceSupremeDensity_le_of_compact_volume_bound
    (fun hL _ hK_comp hK_cube hK_avoid =>
      compact_volume_le_of_radialDual F hB terms h_terms_bdd h_terms_zero cuts
        h_zero h_pos hL hK_comp hK_cube hK_avoid)

end

end TruthMines.Core.Geometry.TorusSpectralDual
