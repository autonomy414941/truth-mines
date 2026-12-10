import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TruthMines.UnitDistanceDensity11D.Periodization
import TruthMines.UnitDistanceDensity11D.RotationalAverage

/-!
# Torus Parseval Identity, Three-Rung Radial-Derivative Ladder, and Hypermetric Dual Synthesis in `ℝ¹¹`

For a compact unit-distance-avoiding set `K ⊆ centeredCube L` (`L > 0`) embedded into
`S = scaledTorusSet L K ⊆ UnitAddTorus (Fin 11)` with density `δ = (volume K).toReal / (L + 2)⁷`:

1. Multidimensional torus Parseval (`UnitAddTorus.hasSum_prod_mFourierCoeff`) gives
   `∫ u, f_ℝ u * f_ℝ (u + torusProj ((L + 2)⁻¹ • h)) = ∑' n, ‖f̂(n)‖² cos ⟨ξ(n), h⟩`,
   where `ξ(n) = (2π / (L + 2)) • n ∈ ℝ¹¹`.
2. Integrating over `p ∈ rotDomain ⊆ B⁷ × B⁷` via `setIntegral_rotDomain_cos_inner` gives the
   isotropic planar-frame correlation formula with kernel `omega11`.
3. Because `K` avoids all distances in `(1 - η, 1 + η)`, `∑' n, ‖f̂(n)‖² omega11 (ρ ‖ξ(n)‖) = 0` for
   all `ρ ∈ (1 - η, 1 + η)`. Repeated application of the scale-derivative transfer theorem
   `tsum_scale_deriv_eq_zero` descends the spherical Bessel ladder
   `omega11 → omega5 → Real.sinc → Real.cos`, proving that at `ρ = 1`:
   * `∑' n, ‖f̂(n)‖² omega11 ‖ξ(n)‖ = 0`,
   * `∑' n, ‖f̂(n)‖² omega5 ‖ξ(n)‖ = 0`,
   * `∑' n, ‖f̂(n)‖² Real.sinc ‖ξ(n)‖ = 0`,
   * `∑' n, ‖f̂(n)‖² Real.cos ‖ξ(n)‖ = 0`.
4. Every integer hypermetric configuration `(pts, b)` in `ℝ²` satisfies `S(S - 1) / 2 ≥ 0`
   pointwise on `{0, 1}`-valued indicators, yielding nonnegative spectral response against `‖f̂(n)‖²`
   and proving `unitDistanceSupremeDensity ≤ B` from any certified nonnegative `dualProfile`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity11D

noncomputable section

open scoped ComplexConjugate ENNReal
open MeasureTheory Set Filter Topology

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Spatial frequency vector `ξ(L, n) = (2π / (L + 2)) * n ∈ ℝ¹¹` associated to the torus Fourier
mode `n : Fin 11 → ℤ` at period `L + 2`. -/
def freqVec (L : ℝ) (n : Fin 11 → ℤ) : Space11 :=
  WithLp.toLp 2 (fun i : Fin 11 => (2 * Real.pi / (L + 2)) * (n i : ℝ))

theorem freqVec_zero (L : ℝ) : freqVec L 0 = 0 := by
  ext i
  simp [freqVec]

theorem freqVec_ne_zero {L : ℝ} (hL : 0 < L) {n : Fin 11 → ℤ} (hn : n ≠ 0) :
    freqVec L n ≠ 0 := by
  have hP : 0 < L + 2 := by linarith
  have hc : 2 * Real.pi / (L + 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hP.ne'
  intro hzero
  apply hn
  ext i
  have hi : (2 * Real.pi / (L + 2)) * (n i : ℝ) = 0 := by
    simpa [freqVec] using congr_arg (fun v : Space11 => v i) hzero
  have hni : (n i : ℝ) = 0 := (mul_eq_zero.mp hi).resolve_left hc
  exact_mod_cast hni

theorem norm_freqVec_pos {L : ℝ} (hL : 0 < L) {n : Fin 11 → ℤ} (hn : n ≠ 0) :
    0 < ‖freqVec L n‖ :=
  norm_pos_iff.mpr (freqVec_ne_zero hL hn)

/-- Real part of the torus character `mFourier n` at `torusProj ((L + 2)⁻¹ • h)` equals
`cos ⟨freqVec L n, h⟩`. -/
theorem re_mFourier_torusProj_scaled (L : ℝ) (n : Fin 11 → ℤ) (h : Space11) :
    (UnitAddTorus.mFourier n (torusProj ((L + 2)⁻¹ • h))).re =
      Real.cos (inner ℝ (freqVec L n) h) := by
  have hm :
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
  rw [hm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

/-- Measure-preserving right translation on `UnitAddTorus (Fin 11)`. -/
theorem measurePreserving_torus_add_right (w : UnitAddTorus (Fin 11)) :
    MeasurePreserving (fun u : UnitAddTorus (Fin 11) => u + w) volume volume := by
  have hfun : (fun u : UnitAddTorus (Fin 11) => u + w) = fun u i => u i + w i := rfl
  rw [hfun]
  exact measurePreserving_pi _ _ fun i =>
    measurePreserving_add_right (volume : Measure UnitAddCircle) (w i)

/-- Fourier coefficient of a translated `L²` function on `UnitAddTorus (Fin 11)`. -/
theorem mFourierCoeff_translate (f : UnitAddTorus (Fin 11) → ℂ)
    (w : UnitAddTorus (Fin 11)) (n : Fin 11 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun u => f (u + w)) n =
      UnitAddTorus.mFourier n w * UnitAddTorus.mFourierCoeff f n := by
  unfold UnitAddTorus.mFourierCoeff
  have hmp := measurePreserving_torus_add_right w
  have hemb : MeasurableEmbedding (fun u : UnitAddTorus (Fin 11) => u + w) :=
    (Homeomorph.addRight w).measurableEmbedding
  have hcomp := hmp.integral_comp hemb (fun v : UnitAddTorus (Fin 11) =>
    UnitAddTorus.mFourier (-n) (v - w) • f v)
  simp only [add_sub_cancel_right] at hcomp
  rw [hcomp]
  have hchar : ∀ v : UnitAddTorus (Fin 11),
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

/-- **Torus Parseval Autocorrelation Formula on `(ℝ / ℤ)⁷`**. -/
theorem torus_autocorrelation_hasSum (L : ℝ) {S : Set (UnitAddTorus (Fin 11))}
    (hS : MeasurableSet S) (h : Space11) :
    HasSum
      (fun n : Fin 11 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
          Real.cos (inner ℝ (freqVec L n) h))
      (∫ u : UnitAddTorus (Fin 11),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • h))) := by
  let w : UnitAddTorus (Fin 11) := torusProj ((L + 2)⁻¹ • h)
  let fC : UnitAddTorus (Fin 11) → ℂ := S.indicator (fun _ => (1 : ℂ))
  let gC : UnitAddTorus (Fin 11) → ℂ := fun u => fC (u + w)
  have hf_mem : MemLp fC 2 (volume : Measure (UnitAddTorus (Fin 11))) :=
    memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top volume S))
  have hg_mem : MemLp gC 2 (volume : Measure (UnitAddTorus (Fin 11))) := by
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
  have hint_int : Integrable (fun u : UnitAddTorus (Fin 11) => conj (fL2 u) * gL2 u) volume := by
    simpa only [RCLike.inner_apply, mul_comm] using
      (L2.integrable_inner fL2 gL2 : Integrable (fun u => inner ℂ (fL2 u) (gL2 u)) volume)
  rw [← integral_re hint_int] at hparseval
  have hterm : ∀ n : Fin 11 → ℤ,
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
      (∫ u : UnitAddTorus (Fin 11), RCLike.re (conj (fL2 u) * gL2 u)) =
        ∫ u : UnitAddTorus (Fin 11),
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

theorem mFourierCoeff_indicator_zero {S : Set (UnitAddTorus (Fin 11))} :
    UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) 0 =
      ((∫ u : UnitAddTorus (Fin 11), S.indicator (fun _ => (1 : ℝ)) u : ℝ) : ℂ) := by
  unfold UnitAddTorus.mFourierCoeff
  simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul]
  have heq : (fun u : UnitAddTorus (Fin 11) => S.indicator (fun _ => (1 : ℂ)) u) =
      fun u => ((S.indicator (fun _ => (1 : ℝ)) u : ℝ) : ℂ) := by
    ext u; by_cases hu : u ∈ S <;> simp [hu]
  rw [heq]; exact integral_ofReal

theorem hasSum_sq_mFourierCoeff_indicator {S : Set (UnitAddTorus (Fin 11))} (hS : MeasurableSet S) :
    HasSum
      (fun n : Fin 11 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2)
      (∫ u : UnitAddTorus (Fin 11), S.indicator (fun _ => (1 : ℝ)) u) := by
  let fC : UnitAddTorus (Fin 11) → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hf_mem : MemLp fC 2 (volume : Measure (UnitAddTorus (Fin 11))) :=
    memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top volume S))
  let fL2 := hf_mem.toLp fC
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff fL2
  have hcf : ∀ n, ‖UnitAddTorus.mFourierCoeff (⇑fL2) n‖ ^ 2 =
      ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 := by
    intro n; congr 2; unfold UnitAddTorus.mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hf_mem.coeFn_toLp] with u hu; rw [hu]
  have hint : (∫ u : UnitAddTorus (Fin 11), ‖fL2 u‖ ^ 2) =
      ∫ u : UnitAddTorus (Fin 11), S.indicator (fun _ => (1 : ℝ)) u := by
    refine integral_congr_ae ?_
    filter_upwards [hf_mem.coeFn_toLp] with u hu
    rw [hu]; dsimp only [fC]; by_cases hm : u ∈ S <;> simp [hm]
  rw [hint] at hparseval
  exact hparseval.congr_fun fun n => (hcf n).symm

/-- **Isotropic Plane-Frame Torus Correlation Formula**:
Integrating the torus autocorrelation over `p ∈ rotDomain ⊆ B⁷ × B⁷` for a planar displacement
`(x₀, x₁) ∈ ℝ²` yields `(volume rotDomain).toReal * ∑' n, ‖f̂(n)‖² * omega11 (‖freqVec L n‖ * √(x₀² + x₁²))`. -/
theorem isotropic_rot2D_correlation_eq_tsum (L : ℝ) {S : Set (UnitAddTorus (Fin 11))}
    (hS : MeasurableSet S) (x0 x1 : ℝ) :
    (∫ p in rotDomain,
      ∫ u : UnitAddTorus (Fin 11),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ))
            (u + torusProj ((L + 2)⁻¹ • rot2D p x0 x1))) =
      (volume rotDomain).toReal *
        ∑' n : Fin 11 → ℤ,
          ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
            omega11 (‖freqVec L n‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) := by
  let fC : UnitAddTorus (Fin 11) → ℂ := S.indicator (fun _ => (1 : ℂ))
  let w_n : (Fin 11 → ℤ) → ℝ := fun n => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2
  have hw_sum : Summable w_n := (hasSum_sq_mFourierCoeff_indicator hS).summable
  let F : (Fin 11 → ℤ) → Space11 × Space11 → ℝ := fun n p =>
    w_n n * Real.cos (inner ℝ (freqVec L n) (rot2D p x0 x1))
  let g : Space11 × Space11 → ℝ := fun p =>
    ∫ u : UnitAddTorus (Fin 11),
      S.indicator (fun _ => (1 : ℝ)) u *
        S.indicator (fun _ => (1 : ℝ))
          (u + torusProj ((L + 2)⁻¹ • rot2D p x0 x1))
  let μR : Measure (Space11 × Space11) := volume.restrict rotDomain
  have hμR_fin : IsFiniteMeasure μR := ⟨by simp [μR, volume_rotDomain_lt_top]⟩
  have hF_meas : ∀ n : Fin 11 → ℤ, AEStronglyMeasurable (F n) μR := by
    intro n
    have hm : Measurable (F n) :=
      measurable_const.mul
        (Real.continuous_cos.measurable.comp
          ((continuous_const.inner continuous_id).measurable.comp (measurable_rot2D x0 x1)))
    exact hm.aestronglyMeasurable
  have h_bound : ∀ n : Fin 11 → ℤ, ∀ᵐ p ∂μR, ‖F n p‖ ≤ w_n n := by
    intro n
    refine Filter.Eventually.of_forall fun p => ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
  have bound_summable : ∀ᵐ _ ∂μR, Summable w_n := Filter.Eventually.of_forall fun _ => hw_sum
  have bound_integrable : Integrable (fun _ : Space11 × Space11 => ∑' n, w_n n) μR :=
    integrable_const _
  have h_lim : ∀ᵐ p ∂μR, HasSum (fun n => F n p) (g p) :=
    Filter.Eventually.of_forall fun p => torus_autocorrelation_hasSum L hS (rot2D p x0 x1)
  have hhasSum :=
    MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun n _ => w_n n) hF_meas h_bound bound_summable bound_integrable h_lim
  have hterm_int : ∀ n : Fin 11 → ℤ,
      (∫ p, F n p ∂μR) =
        (volume rotDomain).toReal *
          (w_n n * omega11 (‖freqVec L n‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2))) := by
    intro n
    dsimp only [F, μR]
    rw [MeasureTheory.integral_const_mul, setIntegral_rotDomain_cos_inner (freqVec L n) x0 x1]
    ring
  simp_rw [hterm_int] at hhasSum
  rw [← hhasSum.tsum_eq, tsum_mul_left]

/-! ## Reusable Radial Scale-Derivative Transfer Theorem -/

/-- **Radial Scale-Derivative Transfer along the Spherical Bessel Ladder**:
If `φ, ψ : ℝ → ℝ` are bounded by `1` with continuous `φ - ψ`? (Even simpler: `φ` and `ψ` continuous,
`d/dρ φ(ρ t) = k * (ψ(ρ t) - φ(ρ t)) / ρ` for `ρ ≠ 0` with `k ≠ 0`), and
`∑' n, w_n * φ (ρ * t_n) = 0` for all `ρ ∈ (1 - η, 1 + η)` (`0 < η < 1 / 2`), then
`∑' n, w_n * ψ (ρ₀ * t_n) = 0` for all `ρ₀ ∈ (1 - η, 1 + η)`. -/
theorem tsum_scale_deriv_transfer
    {w_n : (Fin 11 → ℤ) → ℝ} (hw_nn : ∀ n, 0 ≤ w_n n) (hw_sum : Summable w_n)
    (t_n : (Fin 11 → ℤ) → ℝ)
    {φ ψ : ℝ → ℝ} {k : ℝ} (hk : k ≠ 0)
    (hφ_bdd : ∀ x, |φ x| ≤ 1) (hψ_bdd : ∀ x, |ψ x| ≤ 1)
    (hφ_cont : Continuous φ) (hψ_cont : Continuous ψ)
    (h_deriv : ∀ (t : ℝ) {ρ : ℝ}, ρ ≠ 0 →
      HasDerivAt (fun s : ℝ => φ (s * t)) (k * (ψ (ρ * t) - φ (ρ * t)) / ρ) ρ)
    {η : ℝ} (hη_lt : η < 1 / 2)
    (h_zero : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η), (∑' n : Fin 11 → ℤ, w_n n * φ (ρ * t_n n)) = 0)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Ioo (1 - η) (1 + η)) :
    (∑' n : Fin 11 → ℤ, w_n n * ψ (ρ₀ * t_n n)) = 0 := by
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
  -- Uniform difference-quotient bound on `Ioo 0 δ₀`.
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
  let dq : ℝ → (Fin 11 → ℤ) → ℝ := fun ε n =>
    w_n n * ((φ ((ρ₀ + ε) * t_n n) - φ (ρ₀ * t_n n)) / ε)
  let lim_fn : (Fin 11 → ℤ) → ℝ := fun n =>
    w_n n * (k * (ψ (ρ₀ * t_n n) - φ (ρ₀ * t_n n)) / ρ₀)
  have h_dom_sum : Summable (fun n : Fin 11 → ℤ => M * w_n n) := hw_sum.mul_left M
  have h_pt_tend : ∀ n : Fin 11 → ℤ, Tendsto (fun ε => dq ε n) 𝓕 (nhds (lim_fn n)) := by
    intro n
    have hder := h_deriv (t_n n) hρ₀_pos.ne'
    have hslope : Tendsto
        (fun ε : ℝ => (φ ((ρ₀ + ε) * t_n n) - φ (ρ₀ * t_n n)) / ε)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds (k * (ψ (ρ₀ * t_n n) - φ (ρ₀ * t_n n)) / ρ₀)) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hder.tendsto_slope_zero
    have hsub : Set.Ioo (0 : ℝ) δ₀ ⊆ {(0 : ℝ)}ᶜ := fun _ hx => hx.1.ne'
    exact tendsto_const_nhds.mul (hslope.mono_left (nhdsWithin_mono 0 hsub))
  have h_ev_bdd : ∀ᶠ ε in 𝓕, ∀ n : Fin 11 → ℤ, ‖dq ε n‖ ≤ M * w_n n := by
    filter_upwards [self_mem_nhdsWithin] with ε hε n
    dsimp only [dq]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n), mul_comm M (w_n n)]
    exact mul_le_mul_of_nonneg_left (hdq_le (t_n n) hε.1) (hw_nn n)
  have htend_tsum := tendsto_tsum_of_dominated_convergence h_dom_sum h_pt_tend h_ev_bdd
  have hev_zero : (fun ε : ℝ => ∑' n : Fin 11 → ℤ, dq ε n) =ᶠ[𝓕] fun _ => (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hρε : ρ₀ + ε ∈ Set.Ioo (1 - η) (1 + η) := by
      refine ⟨by linarith [hρ₀.1, hε.1], ?_⟩
      have : ε < (1 + η - ρ₀) / 2 := hε.2
      linarith [hρ₀.2]
    have hsum1 : Summable (fun n : Fin 11 → ℤ => w_n n * φ ((ρ₀ + ε) * t_n n)) := by
      refine Summable.of_norm_bounded hw_sum fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
      exact mul_le_of_le_one_right (hw_nn n) (hφ_bdd _)
    have hsum0 : Summable (fun n : Fin 11 → ℤ => w_n n * φ (ρ₀ * t_n n)) := by
      refine Summable.of_norm_bounded hw_sum fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
      exact mul_le_of_le_one_right (hw_nn n) (hφ_bdd _)
    have hdq_eq : (fun n : Fin 11 → ℤ => dq ε n) =
        fun n => ε⁻¹ * (w_n n * φ ((ρ₀ + ε) * t_n n) - w_n n * φ (ρ₀ * t_n n)) := by
      ext n; dsimp only [dq]; ring
    rw [hdq_eq, tsum_mul_left, Summable.tsum_sub hsum1 hsum0,
      h_zero (ρ₀ + ε) hρε, h_zero ρ₀ hρ₀, sub_zero, mul_zero]
  have htend0 : Tendsto (fun ε : ℝ => ∑' n : Fin 11 → ℤ, dq ε n) 𝓕 (nhds 0) :=
    tendsto_const_nhds.congr' hev_zero.symm
  have hlim_zero : (∑' n : Fin 11 → ℤ, lim_fn n) = 0 :=
    tendsto_nhds_unique htend_tsum htend0
  have hsum_ψ : Summable (fun n : Fin 11 → ℤ => w_n n * ψ (ρ₀ * t_n n)) := by
    refine Summable.of_norm_bounded hw_sum fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
    exact mul_le_of_le_one_right (hw_nn n) (hψ_bdd _)
  have hsum_φ : Summable (fun n : Fin 11 → ℤ => w_n n * φ (ρ₀ * t_n n)) := by
    refine Summable.of_norm_bounded hw_sum fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
    exact mul_le_of_le_one_right (hw_nn n) (hφ_bdd _)
  have hfactor : (fun n : Fin 11 → ℤ => lim_fn n) =
      fun n => (k / ρ₀) * (w_n n * ψ (ρ₀ * t_n n) - w_n n * φ (ρ₀ * t_n n)) := by
    ext n; dsimp only [lim_fn]; ring
  rw [hfactor, tsum_mul_left, Summable.tsum_sub hsum_ψ hsum_φ, h_zero ρ₀ hρ₀, sub_zero] at hlim_zero
  exact (mul_eq_zero.mp hlim_zero).resolve_left (div_ne_zero hk hρ₀_pos.ne')

theorem continuous_omega5 : Continuous omega5 := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx0 : x₀ = 0
  · subst hx0
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (Real.sqrt (5 * ε)), lt_min zero_lt_one (Real.sqrt_pos.mpr (by linarith)), ?_⟩
    intro x hx
    rw [Real.dist_eq, sub_zero] at hx
    rw [Real.dist_eq, show omega5 0 = 1 by simp [omega5]]
    have hx1 : |x| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
    have hx2 : |x| < Real.sqrt (5 * ε) := lt_of_lt_of_le hx (min_le_right _ _)
    have hsq_lt : x ^ 2 < 5 * ε := by
      have := sq_lt_sq.mpr (by rwa [abs_of_pos (Real.sqrt_pos.mpr (by linarith))] : |x| < |Real.sqrt (5 * ε)|)
      rwa [Real.sq_sqrt (by linarith)] at this
    have hx2_le_one : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x, hx1]
    have hx4_le : x ^ 4 ≤ x ^ 2 := by
      calc x ^ 4 = x ^ 2 * x ^ 2 := by ring
        _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hx2_le_one (sq_nonneg x)
        _ = x ^ 2 := mul_one _
    have hb := omega5_quadratic_quartic_bounds x
    rw [abs_lt]
    constructor <;> linarith [hb.1, hb.2]
  · exact (hasDerivAt_omega5_ne_zero hx0).continuousAt

theorem continuous_omega7 : Continuous omega7 := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx0 : x₀ = 0
  · subst hx0
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (Real.sqrt (7 * ε)), lt_min zero_lt_one (Real.sqrt_pos.mpr (by linarith)), ?_⟩
    intro x hx
    rw [Real.dist_eq, sub_zero] at hx
    rw [Real.dist_eq, omega7_zero]
    have hx1 : |x| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
    have hx2 : |x| < Real.sqrt (7 * ε) := lt_of_lt_of_le hx (min_le_right _ _)
    have hsq_lt : x ^ 2 < 7 * ε := by
      have := sq_lt_sq.mpr (by rwa [abs_of_pos (Real.sqrt_pos.mpr (by linarith))] : |x| < |Real.sqrt (7 * ε)|)
      rwa [Real.sq_sqrt (by linarith)] at this
    have hx2_le_one : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x, hx1]
    have hx4_le : x ^ 4 ≤ x ^ 2 := by
      calc x ^ 4 = x ^ 2 * x ^ 2 := by ring
        _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hx2_le_one (sq_nonneg x)
        _ = x ^ 2 := mul_one _
    have hb := omega7_quadratic_quartic_bounds x
    rw [abs_lt]
    constructor <;> linarith [hb.1, hb.2]
  · exact (hasDerivAt_omega7_ne_zero hx0).continuousAt

theorem continuous_omega9 : Continuous omega9 := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx0 : x₀ = 0
  · subst hx0
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (Real.sqrt (9 * ε)), lt_min zero_lt_one (Real.sqrt_pos.mpr (by linarith)), ?_⟩
    intro x hx
    rw [Real.dist_eq, sub_zero] at hx
    rw [Real.dist_eq, omega9_zero]
    have hx1 : |x| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
    have hx2 : |x| < Real.sqrt (9 * ε) := lt_of_lt_of_le hx (min_le_right _ _)
    have hsq_lt : x ^ 2 < 9 * ε := by
      have := sq_lt_sq.mpr (by rwa [abs_of_pos (Real.sqrt_pos.mpr (by linarith))] : |x| < |Real.sqrt (9 * ε)|)
      rwa [Real.sq_sqrt (by linarith)] at this
    have hx2_le_one : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x, hx1]
    have hx4_le : x ^ 4 ≤ x ^ 2 := by
      calc x ^ 4 = x ^ 2 * x ^ 2 := by ring
        _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hx2_le_one (sq_nonneg x)
        _ = x ^ 2 := mul_one _
    have hb := omega9_quadratic_quartic_bounds x
    rw [abs_lt]
    constructor <;> linarith [hb.1, hb.2]
  · exact (hasDerivAt_omega9_ne_zero hx0).continuousAt

theorem continuous_omega11 : Continuous omega11 := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx0 : x₀ = 0
  · subst hx0
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (Real.sqrt (11 * ε)), lt_min zero_lt_one (Real.sqrt_pos.mpr (by linarith)), ?_⟩
    intro x hx
    rw [Real.dist_eq, sub_zero] at hx
    rw [Real.dist_eq, omega11_zero]
    have hx1 : |x| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
    have hx2 : |x| < Real.sqrt (11 * ε) := lt_of_lt_of_le hx (min_le_right _ _)
    have hsq_lt : x ^ 2 < 11 * ε := by
      have := sq_lt_sq.mpr (by rwa [abs_of_pos (Real.sqrt_pos.mpr (by linarith))] : |x| < |Real.sqrt (11 * ε)|)
      rwa [Real.sq_sqrt (by linarith)] at this
    have hx2_le_one : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x, hx1]
    have hx4_le : x ^ 4 ≤ x ^ 2 := by
      calc x ^ 4 = x ^ 2 * x ^ 2 := by ring
        _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hx2_le_one (sq_nonneg x)
        _ = x ^ 2 := mul_one _
    have hb := omega11_quadratic_quartic_bounds x
    rw [abs_lt]
    constructor <;> linarith [hb.1, hb.2]
  · exact (hasDerivAt_omega11_ne_zero hx0).continuousAt

/-! ## Planar Integer Hypermetric Cuts in `ℝ¹¹` -/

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

/-- Radial spectral response `∑_{i, j} Q_{i, j} * omega11 (pairDist i j * t)` at frequency `t`. -/
def PlanarHypermetricCut.response (C : PlanarHypermetricCut) (t : ℝ) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity, C.coeff i j * omega11 (C.pairDist i j * t)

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

theorem PlanarHypermetricCut.abs_response_le (C : PlanarHypermetricCut) (t : ℝ) :
    |C.response t| ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j| := by
  unfold PlanarHypermetricCut.response
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_omega11_le_one _)

/-- Spectral nonnegativity of any planar integer hypermetric cut averaged over `(p, u) ∈ rotDomain × 𝕋¹¹`. -/
theorem planarHypermetricCut_spectral_nonneg (L : ℝ) {S : Set (UnitAddTorus (Fin 11))}
    (hS : MeasurableSet S) (C : PlanarHypermetricCut) :
    0 ≤ ∑' n : Fin 11 → ℤ,
      ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
        C.response ‖freqVec L n‖ := by
  let fR : UnitAddTorus (Fin 11) → ℝ := S.indicator (fun _ => (1 : ℝ))
  let fC : UnitAddTorus (Fin 11) → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hfR_meas : Measurable fR := measurable_const.indicator hS
  have htorus_nonneg : ∀ p ∈ rotDomain,
      0 ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity,
        C.coeff i j *
          ∫ u : UnitAddTorus (Fin 11),
            fR u * fR (u + torusProj ((L + 2)⁻¹ •
              rot2D p ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2))) := by
    intro p _
    have hpt : ∀ u : UnitAddTorus (Fin 11),
        0 ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity,
          C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • rot2D p (C.pts i).1 (C.pts i).2)) *
              fR (u + torusProj ((L + 2)⁻¹ • rot2D p (C.pts j).1 (C.pts j).2))) := by
      intro u
      refine C.pointwise_nonneg
        (fun i => fR (u + torusProj ((L + 2)⁻¹ • rot2D p (C.pts i).1 (C.pts i).2))) ?_
      intro i; dsimp only [fR]
      by_cases hm : u + torusProj ((L + 2)⁻¹ • rot2D p (C.pts i).1 (C.pts i).2) ∈ S
      · exact Or.inr (Set.indicator_of_mem hm _)
      · exact Or.inl (Set.indicator_of_notMem hm _)
    have hint_pair : ∀ i j : Fin C.arity,
        Integrable (fun u : UnitAddTorus (Fin 11) =>
          C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • rot2D p (C.pts i).1 (C.pts i).2)) *
              fR (u + torusProj ((L + 2)⁻¹ • rot2D p (C.pts j).1 (C.pts j).2)))) volume := by
      intro i j
      have hm1 : Measurable (fun u => fR (u + torusProj ((L + 2)⁻¹ • rot2D p (C.pts i).1 (C.pts i).2))) :=
        hfR_meas.comp (continuous_id.add continuous_const).measurable
      have hm2 : Measurable (fun u => fR (u + torusProj ((L + 2)⁻¹ • rot2D p (C.pts j).1 (C.pts j).2))) :=
        hfR_meas.comp (continuous_id.add continuous_const).measurable
      refine Integrable.of_bound (measurable_const.mul (hm1.mul hm2)).aestronglyMeasurable
        |C.coeff i j| (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hb1 : |fR (u + torusProj ((L + 2)⁻¹ • rot2D p (C.pts i).1 (C.pts i).2))| ≤ 1 := by
        dsimp only [fR]
        by_cases h1 : u + torusProj ((L + 2)⁻¹ • rot2D p (C.pts i).1 (C.pts i).2) ∈ S <;> simp [h1]
      have hb2 : |fR (u + torusProj ((L + 2)⁻¹ • rot2D p (C.pts j).1 (C.pts j).2))| ≤ 1 := by
        dsimp only [fR]
        by_cases h2 : u + torusProj ((L + 2)⁻¹ • rot2D p (C.pts j).1 (C.pts j).2) ∈ S <;> simp [h2]
      have hb12 : |fR (u + torusProj ((L + 2)⁻¹ • rot2D p (C.pts i).1 (C.pts i).2)) *
          fR (u + torusProj ((L + 2)⁻¹ • rot2D p (C.pts j).1 (C.pts j).2))| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg (fR (u + torusProj ((L + 2)⁻¹ • rot2D p (C.pts i).1 (C.pts i).2)))]
      exact mul_le_of_le_one_right (abs_nonneg _) hb12
    have hint_outer : ∀ i : Fin C.arity,
        Integrable (fun u : UnitAddTorus (Fin 11) =>
          ∑ j : Fin C.arity, C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • rot2D p (C.pts i).1 (C.pts i).2)) *
              fR (u + torusProj ((L + 2)⁻¹ • rot2D p (C.pts j).1 (C.pts j).2)))) volume :=
      fun i => integrable_finsetSum _ fun j _ => hint_pair i j
    have h0 : 0 ≤ ∫ u : UnitAddTorus (Fin 11),
        ∑ i : Fin C.arity, ∑ j : Fin C.arity,
          C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • rot2D p (C.pts i).1 (C.pts i).2)) *
              fR (u + torusProj ((L + 2)⁻¹ • rot2D p (C.pts j).1 (C.pts j).2))) :=
      integral_nonneg hpt
    rw [integral_finsetSum _ fun i _ => hint_outer i] at h0
    have hshift : ∀ i j : Fin C.arity,
        (∫ u : UnitAddTorus (Fin 11),
          C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • rot2D p (C.pts i).1 (C.pts i).2)) *
              fR (u + torusProj ((L + 2)⁻¹ • rot2D p (C.pts j).1 (C.pts j).2)))) =
        C.coeff i j *
          ∫ v : UnitAddTorus (Fin 11),
            fR v * fR (v + torusProj ((L + 2)⁻¹ •
              rot2D p ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2))) := by
      intro i j
      rw [integral_const_mul]
      congr 1
      let wi : UnitAddTorus (Fin 11) := torusProj ((L + 2)⁻¹ • rot2D p (C.pts i).1 (C.pts i).2)
      have hmp := measurePreserving_torus_add_right wi
      have hemb : MeasurableEmbedding (fun u : UnitAddTorus (Fin 11) => u + wi) :=
        (Homeomorph.addRight wi).measurableEmbedding
      have hdiff : ∀ v : UnitAddTorus (Fin 11),
          (v - wi) + torusProj ((L + 2)⁻¹ • rot2D p (C.pts j).1 (C.pts j).2) =
            v + torusProj ((L + 2)⁻¹ •
              rot2D p ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2)) := by
        intro v
        have hlin : rot2D p ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2) =
            rot2D p (C.pts j).1 (C.pts j).2 - rot2D p (C.pts i).1 (C.pts i).2 := by
          unfold rot2D; rw [sub_smul, sub_smul]; abel
        rw [hlin, smul_sub, torusProj_sub]
        dsimp only [wi]; abel
      have hcomp := hmp.integral_comp hemb (fun v : UnitAddTorus (Fin 11) =>
        fR v * fR ((v - wi) + torusProj ((L + 2)⁻¹ • rot2D p (C.pts j).1 (C.pts j).2)))
      have hcomp' :
          (∫ x : UnitAddTorus (Fin 11),
            fR (x + wi) * fR (x + torusProj ((L + 2)⁻¹ • rot2D p (C.pts j).1 (C.pts j).2))) =
          ∫ y : UnitAddTorus (Fin 11),
            fR y * fR ((y - wi) + torusProj ((L + 2)⁻¹ • rot2D p (C.pts j).1 (C.pts j).2)) := by
        convert hcomp using 2; ext x; rw [add_sub_cancel_right]
      dsimp only [wi] at hcomp' hdiff
      rw [hcomp']; simp_rw [hdiff]
    refine h0.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint_pair i j]
    exact Finset.sum_congr rfl fun j _ => hshift i j
  have hint_p_pair : ∀ i j : Fin C.arity,
      IntegrableOn (fun p : Space11 × Space11 =>
        C.coeff i j *
          ∫ u : UnitAddTorus (Fin 11),
            fR u * fR (u + torusProj ((L + 2)⁻¹ •
              rot2D p ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2))))
        rotDomain volume := by
    intro i j
    let μR : Measure (Space11 × Space11) := volume.restrict rotDomain
    have hμR_fin : IsFiniteMeasure μR := ⟨by simp [μR, volume_rotDomain_lt_top]⟩
    let Φ : (Space11 × Space11) × UnitAddTorus (Fin 11) → ℝ := fun pu =>
      fR pu.2 * fR (pu.2 + torusProj ((L + 2)⁻¹ •
        rot2D pu.1 ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2)))
    have hΦ_meas : Measurable Φ := by
      have hm_shift : Measurable (fun pu : (Space11 × Space11) × UnitAddTorus (Fin 11) =>
          pu.2 + torusProj ((L + 2)⁻¹ •
            rot2D pu.1 ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2))) :=
        measurable_snd.add
          (continuous_torusProj.measurable.comp
            ((continuous_const_smul ((L + 2)⁻¹)).measurable.comp
              ((measurable_rot2D _ _).comp measurable_fst)))
      exact (hfR_meas.comp measurable_snd).mul (hfR_meas.comp hm_shift)
    have hΦ_int : Integrable Φ (μR.prod volume) := by
      refine Integrable.of_bound hΦ_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun pu => ?_)
      dsimp only [Φ, fR]
      by_cases h1 : pu.2 ∈ S <;>
        by_cases h2 : pu.2 + torusProj ((L + 2)⁻¹ •
          rot2D pu.1 ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2)) ∈ S <;>
        simp [h1, h2]
    exact (hΦ_int.integral_prod_left).const_mul (C.coeff i j)
  have hint_p_outer : ∀ i : Fin C.arity,
      IntegrableOn (fun p : Space11 × Space11 =>
        ∑ j : Fin C.arity, C.coeff i j *
          ∫ u : UnitAddTorus (Fin 11),
            fR u * fR (u + torusProj ((L + 2)⁻¹ •
              rot2D p ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2))))
        rotDomain volume :=
    fun i => integrable_finsetSum _ fun j _ => hint_p_pair i j
  have hQ0 := setIntegral_nonneg (μ := volume) measurableSet_rotDomain htorus_nonneg
  rw [integral_finsetSum _ fun i _ => hint_p_outer i] at hQ0
  have hQ_eval :
      (∑ i : Fin C.arity,
        ∫ p in rotDomain,
          ∑ j : Fin C.arity, C.coeff i j *
            ∫ u : UnitAddTorus (Fin 11),
              fR u * fR (u + torusProj ((L + 2)⁻¹ •
                rot2D p ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2)))) =
      (volume rotDomain).toReal *
        ∑' n : Fin 11 → ℤ,
          ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 * C.response ‖freqVec L n‖ := by
    have hw_sum : Summable (fun n : Fin 11 → ℤ => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2) :=
      (hasSum_sq_mFourierCoeff_indicator hS).summable
    have hpair_sum : ∀ i j : Fin C.arity,
        Summable (fun n : Fin 11 → ℤ =>
          C.coeff i j * (‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
            omega11 (‖freqVec L n‖ * C.pairDist i j))) := by
      intro i j
      refine Summable.mul_left (C.coeff i j) ?_
      refine Summable.of_norm_bounded hw_sum fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) (abs_omega11_le_one _)
    calc (∑ i : Fin C.arity,
          ∫ p in rotDomain,
            ∑ j : Fin C.arity, C.coeff i j *
              ∫ u : UnitAddTorus (Fin 11),
                fR u * fR (u + torusProj ((L + 2)⁻¹ •
                  rot2D p ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2))))
      _ = ∑ i : Fin C.arity, ∑ j : Fin C.arity,
            C.coeff i j *
              ∫ p in rotDomain, ∫ u : UnitAddTorus (Fin 11),
                fR u * fR (u + torusProj ((L + 2)⁻¹ •
                  rot2D p ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => hint_p_pair i j]
          exact Finset.sum_congr rfl fun j _ => integral_const_mul (C.coeff i j) _
      _ = (volume rotDomain).toReal *
            ∑ i : Fin C.arity, ∑ j : Fin C.arity,
              ∑' n : Fin 11 → ℤ,
                C.coeff i j * (‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
                  omega11 (‖freqVec L n‖ * C.pairDist i j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [fR, fC]
          rw [isotropic_rot2D_correlation_eq_tsum L hS ((C.pts j).1 - (C.pts i).1) ((C.pts j).2 - (C.pts i).2)]
          unfold PlanarHypermetricCut.pairDist
          have hmul_eq :
              C.coeff i j *
                ((volume rotDomain).toReal *
                  ∑' (n : Fin 11 → ℤ),
                    ‖UnitAddTorus.mFourierCoeff (S.indicator fun _ => (1 : ℂ)) n‖ ^ 2 *
                      omega11 (‖freqVec L n‖ *
                        Real.sqrt (((C.pts j).1 - (C.pts i).1) ^ 2 + ((C.pts j).2 - (C.pts i).2) ^ 2))) =
              (volume rotDomain).toReal *
                (C.coeff i j *
                  ∑' (n : Fin 11 → ℤ),
                    ‖UnitAddTorus.mFourierCoeff (S.indicator fun _ => (1 : ℂ)) n‖ ^ 2 *
                      omega11 (‖freqVec L n‖ *
                        Real.sqrt (((C.pts j).1 - (C.pts i).1) ^ 2 + ((C.pts j).2 - (C.pts i).2) ^ 2))) := by
            ring
          rw [hmul_eq]; congr 1; rw [← tsum_mul_left]
      _ = (volume rotDomain).toReal *
            ∑' n : Fin 11 → ℤ,
              ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 * C.response ‖freqVec L n‖ := by
          congr 1
          have hinner_tsum : ∀ i : Fin C.arity,
              (∑ j : Fin C.arity,
                ∑' n : Fin 11 → ℤ,
                  C.coeff i j * (‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
                    omega11 (‖freqVec L n‖ * C.pairDist i j))) =
              ∑' n : Fin 11 → ℤ,
                ∑ j : Fin C.arity,
                  C.coeff i j * (‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
                    omega11 (‖freqVec L n‖ * C.pairDist i j)) :=
            fun i => (Summable.tsum_finsetSum fun j _ => hpair_sum i j).symm
          simp_rw [hinner_tsum]
          rw [← Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => hpair_sum i j]
          refine tsum_congr fun n => ?_
          unfold PlanarHypermetricCut.response
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [fC]
          rw [mul_comm (C.pairDist i j) ‖freqVec L n‖]
          ring
  rw [hQ_eval] at hQ0
  exact nonneg_of_mul_nonneg_right hQ0 volume_rotDomain_toReal_pos

/-! ## Dual Spectral Profile `dualProfile` and Master Density Theorem in `ℝ¹¹` -/

/-- The 11D dual spectral profile `H(t)` combining the objective constant `B`, the six radial
derivative multipliers `(c11, c9, c7, c5, c3, cCos)` on
`(omega11, omega9, omega7, omega5, Real.sinc, Real.cos)`, and a list of planar integer hypermetric cuts. -/
def dualProfile (B c11 c9 c7 c5 c3 cCos : ℝ) (cuts : List PlanarHypermetricCut) (t : ℝ) : ℝ :=
  B + c11 * omega11 t + c9 * omega9 t + c7 * omega7 t + c5 * omega5 t +
    c3 * Real.sinc t + cCos * Real.cos t -
    (cuts.map fun C => C.weight * C.response t).sum

theorem abs_dualProfile_le (B c11 c9 c7 c5 c3 cCos : ℝ) (cuts : List PlanarHypermetricCut) (t : ℝ) :
    |dualProfile B c11 c9 c7 c5 c3 cCos cuts t| ≤
      |B| + |c11| + |c9| + |c7| + |c5| + |c3| + |cCos| +
        (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum := by
  unfold dualProfile
  have h1 : |B + c11 * omega11 t + c9 * omega9 t + c7 * omega7 t + c5 * omega5 t +
      c3 * Real.sinc t + cCos * Real.cos t| ≤
      |B| + |c11| + |c9| + |c7| + |c5| + |c3| + |cCos| := by
    have ha11 : |c11 * omega11 t| ≤ |c11| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_omega11_le_one _)
    have ha9 : |c9 * omega9 t| ≤ |c9| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_omega9_le_one _)
    have ha7 : |c7 * omega7 t| ≤ |c7| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_omega7_le_one _)
    have ha5 : |c5 * omega5 t| ≤ |c5| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_omega5_le_one _)
    have ha3 : |c3 * Real.sinc t| ≤ |c3| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)
    have hac : |cCos * Real.cos t| ≤ |cCos| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have s1 := abs_add_le (B + c11 * omega11 t + c9 * omega9 t + c7 * omega7 t + c5 * omega5 t + c3 * Real.sinc t) (cCos * Real.cos t)
    have s2 := abs_add_le (B + c11 * omega11 t + c9 * omega9 t + c7 * omega7 t + c5 * omega5 t) (c3 * Real.sinc t)
    have s3 := abs_add_le (B + c11 * omega11 t + c9 * omega9 t + c7 * omega7 t) (c5 * omega5 t)
    have s4 := abs_add_le (B + c11 * omega11 t + c9 * omega9 t) (c7 * omega7 t)
    have s5 := abs_add_le (B + c11 * omega11 t) (c9 * omega9 t)
    have s6 := abs_add_le B (c11 * omega11 t)
    linarith
  have h2 : |(cuts.map fun C => C.weight * C.response t).sum| ≤
      (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum := by
    induction cuts with
    | nil => simp
    | cons C cs ih =>
      simp only [List.map_cons, List.sum_cons]
      calc |C.weight * C.response t + (cs.map fun D => D.weight * D.response t).sum|
        _ ≤ |C.weight * C.response t| + |(cs.map fun D => D.weight * D.response t).sum| :=
            abs_add_le _ _
        _ ≤ C.weight * (∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|) +
              (cs.map fun D => D.weight * ∑ i : Fin D.arity, ∑ j : Fin D.arity, |D.coeff i j|).sum := by
            refine add_le_add ?_ ih
            rw [abs_mul, abs_of_nonneg C.weight_nonneg]
            exact mul_le_mul_of_nonneg_left (C.abs_response_le t) C.weight_nonneg
  calc |B + c11 * omega11 t + c9 * omega9 t + c7 * omega7 t + c5 * omega5 t +
        c3 * Real.sinc t + cCos * Real.cos t - (cuts.map fun C => C.weight * C.response t).sum|
    _ ≤ |B + c11 * omega11 t + c9 * omega9 t + c7 * omega7 t + c5 * omega5 t +
          c3 * Real.sinc t + cCos * Real.cos t| +
          |(cuts.map fun C => C.weight * C.response t).sum| := abs_sub _ _
    _ ≤ _ := add_le_add h1 h2

/-- **Master Spectral Dual Volume Bound for Compact Unit-Distance-Avoiding Sets in `ℝ¹¹`**. -/
theorem compact_volume_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c11 c9 c7 c5 c3 cCos : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c11 c9 c7 c5 c3 cCos cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c11 c9 c7 c5 c3 cCos cuts t)
    {L : ℝ} (hL : 0 < L) {K : Set Space11}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L) (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ B * (L + 2) ^ 11 := by
  obtain ⟨η, hη_pos, hη_lt, hK_gap⟩ := exists_thickened_unit_distance_gap hK_comp hK_avoid
  let S : Set (UnitAddTorus (Fin 11)) := scaledTorusSet L K
  have hS_meas : MeasurableSet S := measurableSet_scaledTorusSet L hK_comp
  let fR : UnitAddTorus (Fin 11) → ℝ := S.indicator (fun _ => (1 : ℝ))
  let fC : UnitAddTorus (Fin 11) → ℂ := S.indicator (fun _ => (1 : ℂ))
  let δ : ℝ := ∫ u : UnitAddTorus (Fin 11), fR u
  have hδ_eq : δ = (volume K).toReal / (L + 2) ^ 11 :=
    integral_indicator_scaledTorusSet hL hK_comp hK_cube
  have hδ_nn : 0 ≤ δ := by
    rw [hδ_eq]; exact div_nonneg ENNReal.toReal_nonneg (pow_nonneg (by linarith) 11)
  let w_n : (Fin 11 → ℤ) → ℝ := fun n => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2
  have hw_nn : ∀ n, 0 ≤ w_n n := fun _ => sq_nonneg _
  have hw_hasSum : HasSum w_n δ := hasSum_sq_mFourierCoeff_indicator hS_meas
  have hw_sum : Summable w_n := hw_hasSum.summable
  have hw_zero : w_n 0 = δ ^ 2 := by
    dsimp only [w_n, fC, fR, δ]
    rw [mFourierCoeff_indicator_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  let t_n : (Fin 11 → ℤ) → ℝ := fun n => ‖freqVec L n‖
  -- Rung 0: `∑' n, w_n n * omega11 (ρ * t_n n) = 0` for all `ρ ∈ (1 - η, 1 + η)`.
  have h_om11_band : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : Fin 11 → ℤ, w_n n * omega11 (ρ * t_n n)) = 0 := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := by linarith [hρ.1, hη_lt]
    have hiso := isotropic_rot2D_correlation_eq_tsum L hS_meas ρ 0
    have hsqrt : Real.sqrt (ρ ^ 2 + 0 ^ 2) = ρ := by
      have hsq : ρ ^ 2 + 0 ^ 2 = ρ ^ 2 := by ring
      rw [hsq, Real.sqrt_sq hρ_pos.le]
    rw [hsqrt] at hiso
    have h_lhs_zero :
        (∫ p in rotDomain,
          ∫ u : UnitAddTorus (Fin 11),
            fR u * fR (u + torusProj ((L + 2)⁻¹ • rot2D p ρ 0))) = 0 := by
      have h0 : ∀ p ∈ rotDomain,
          (∫ u : UnitAddTorus (Fin 11),
            fR u * fR (u + torusProj ((L + 2)⁻¹ • rot2D p ρ 0))) = 0 := by
        intro p hp
        have hp_norm : ‖rot2D p ρ 0‖ ∈ Set.Ioo (1 - η) (1 + η) := by
          rw [norm_rot2D hp ρ 0, hsqrt]; exact hρ
        have hpt0 : ∀ u : UnitAddTorus (Fin 11),
            fR u * fR (u + torusProj ((L + 2)⁻¹ • rot2D p ρ 0)) = 0 := by
          intro u; dsimp only [fR]
          by_cases hu : u ∈ S
          · have hnot : u + torusProj ((L + 2)⁻¹ • rot2D p ρ 0) ∉ S :=
              scaledTorusSet_disjoint_shift hL hη_lt hK_cube hK_gap hp_norm hu
            simp [hu, hnot]
          · simp [hu]
        simp [hpt0]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_rotDomain h0]; simp
    rw [h_lhs_zero] at hiso
    have hzero := (mul_eq_zero.mp hiso.symm).resolve_left volume_rotDomain_toReal_pos.ne'
    convert hzero using 1
    refine tsum_congr fun n => ?_
    dsimp only [t_n, w_n, fC]; rw [mul_comm ρ]
  -- Rung 1: `omega11 → omega9` on `(1 - η, 1 + η)`.
  have h_om9_band : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : Fin 11 → ℤ, w_n n * omega9 (ρ * t_n n)) = 0 :=
    fun ρ hρ => tsum_scale_deriv_transfer hw_nn hw_sum t_n (by norm_num : (9 : ℝ) ≠ 0)
      abs_omega11_le_one abs_omega9_le_one continuous_omega11 continuous_omega9
      (fun t _ hne => hasDerivAt_omega11_scale t hne) hη_lt h_om11_band hρ
  -- Rung 2: `omega9 → omega7` on `(1 - η, 1 + η)`.
  have h_om7_band : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : Fin 11 → ℤ, w_n n * omega7 (ρ * t_n n)) = 0 :=
    fun ρ hρ => tsum_scale_deriv_transfer hw_nn hw_sum t_n (by norm_num : (7 : ℝ) ≠ 0)
      abs_omega9_le_one abs_omega7_le_one continuous_omega9 continuous_omega7
      (fun t _ hne => hasDerivAt_omega9_scale t hne) hη_lt h_om9_band hρ
  -- Rung 3: `omega7 → omega5` on `(1 - η, 1 + η)`.
  have h_om5_band : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : Fin 11 → ℤ, w_n n * omega5 (ρ * t_n n)) = 0 :=
    fun ρ hρ => tsum_scale_deriv_transfer hw_nn hw_sum t_n (by norm_num : (5 : ℝ) ≠ 0)
      abs_omega7_le_one abs_omega5_le_one continuous_omega7 continuous_omega5
      (fun t _ hne => hasDerivAt_omega7_scale t hne) hη_lt h_om7_band hρ
  -- Rung 4: `omega5 → Real.sinc` on `(1 - η, 1 + η)`.
  have h_sinc_band : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : Fin 11 → ℤ, w_n n * Real.sinc (ρ * t_n n)) = 0 :=
    fun ρ hρ => tsum_scale_deriv_transfer hw_nn hw_sum t_n (by norm_num : (3 : ℝ) ≠ 0)
      abs_omega5_le_one Real.abs_sinc_le_one continuous_omega5 Real.continuous_sinc
      (fun t _ hne => hasDerivAt_omega5_scale t hne) hη_lt h_om5_band hρ
  -- Rung 5: `Real.sinc → Real.cos` at `ρ = 1`.
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 - η) (1 + η) := ⟨by linarith, by linarith⟩
  have h_om11_zero : (∑' n : Fin 11 → ℤ, w_n n * omega11 (t_n n)) = 0 := by
    simpa using h_om11_band 1 h1_mem
  have h_om9_zero : (∑' n : Fin 11 → ℤ, w_n n * omega9 (t_n n)) = 0 := by
    simpa using h_om9_band 1 h1_mem
  have h_om7_zero : (∑' n : Fin 11 → ℤ, w_n n * omega7 (t_n n)) = 0 := by
    simpa using h_om7_band 1 h1_mem
  have h_om5_zero : (∑' n : Fin 11 → ℤ, w_n n * omega5 (t_n n)) = 0 := by
    simpa using h_om5_band 1 h1_mem
  have h_sinc_zero : (∑' n : Fin 11 → ℤ, w_n n * Real.sinc (t_n n)) = 0 := by
    simpa using h_sinc_band 1 h1_mem
  have h_cos_zero : (∑' n : Fin 11 → ℤ, w_n n * Real.cos (t_n n)) = 0 := by
    have h := tsum_scale_deriv_transfer hw_nn hw_sum t_n one_ne_zero
      Real.abs_sinc_le_one Real.abs_cos_le_one Real.continuous_sinc Real.continuous_cos
      (fun t _ hne => by simpa [one_mul] using hasDerivAt_sinc_scale t hne) hη_lt h_sinc_band h1_mem
    simpa using h
  let M_prof : ℝ := |B| + |c11| + |c9| + |c7| + |c5| + |c3| + |cCos| +
    (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum
  have hsum_prof : Summable (fun n : Fin 11 → ℤ =>
      w_n n * dualProfile B c11 c9 c7 c5 c3 cCos cuts (t_n n)) := by
    refine Summable.of_norm_bounded (hw_sum.mul_right M_prof) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
    exact mul_le_mul_of_nonneg_left (abs_dualProfile_le B c11 c9 c7 c5 c3 cCos cuts (t_n n)) (hw_nn n)
  have h_lower : δ ^ 2 ≤ ∑' n : Fin 11 → ℤ, w_n n * dualProfile B c11 c9 c7 c5 c3 cCos cuts (t_n n) := by
    have hterm_nn : ∀ n : Fin 11 → ℤ,
        0 ≤ w_n n * dualProfile B c11 c9 c7 c5 c3 cCos cuts (t_n n) := by
      intro n
      by_cases hn : n = 0
      · subst hn
        have ht0 : t_n 0 = 0 := by simp [t_n, freqVec_zero]
        rw [ht0]
        exact mul_nonneg (hw_nn 0) (zero_le_one.trans h_zero)
      · exact mul_nonneg (hw_nn n) (h_pos (t_n n) (norm_freqVec_pos hL hn))
    have h0_le := Summable.le_tsum hsum_prof 0 (fun n _ => hterm_nn n)
    have ht0 : t_n 0 = 0 := by simp [t_n, freqVec_zero]
    rw [ht0, hw_zero] at h0_le
    nlinarith [sq_nonneg δ, h_zero, h0_le]
  have hcuts_nonneg : ∀ cs : List PlanarHypermetricCut,
      0 ≤ ∑' n : Fin 11 → ℤ,
        w_n n * (cs.map fun C => C.weight * C.response (t_n n)).sum := by
    intro cs
    induction cs with
    | nil => simp
    | cons C rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hMC : Summable (fun n : Fin 11 → ℤ => w_n n * (C.weight * C.response (t_n n))) := by
        let BC : ℝ := C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|
        refine Summable.of_norm_bounded (hw_sum.mul_right BC) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n), abs_mul, abs_of_nonneg C.weight_nonneg]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (C.abs_response_le _) C.weight_nonneg) (hw_nn n)
      have hMrest : Summable (fun n : Fin 11 → ℤ =>
          w_n n * (rest.map fun D => D.weight * D.response (t_n n)).sum) := by
        let Brest : ℝ :=
          (rest.map fun D => D.weight * ∑ i : Fin D.arity, ∑ j : Fin D.arity, |D.coeff i j|).sum
        refine Summable.of_norm_bounded (hw_sum.mul_right Brest) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
        refine mul_le_mul_of_nonneg_left ?_ (hw_nn n)
        have := abs_dualProfile_le 0 0 0 0 0 0 0 rest (t_n n)
        simpa [dualProfile, Brest] using this
      have hsplit : (fun n : Fin 11 → ℤ =>
          w_n n * (C.weight * C.response (t_n n) +
            (rest.map fun D => D.weight * D.response (t_n n)).sum)) =
          fun n => w_n n * (C.weight * C.response (t_n n)) +
            w_n n * (rest.map fun D => D.weight * D.response (t_n n)).sum := by
        ext n; ring
      rw [hsplit, Summable.tsum_add hMC hMrest]
      have hC0 : 0 ≤ ∑' n : Fin 11 → ℤ, w_n n * (C.weight * C.response (t_n n)) := by
        have hmul : (fun n : Fin 11 → ℤ => w_n n * (C.weight * C.response (t_n n))) =
            fun n => C.weight * (w_n n * C.response (t_n n)) := by ext n; ring
        rw [hmul, tsum_mul_left]
        exact mul_nonneg C.weight_nonneg (planarHypermetricCut_spectral_nonneg L hS_meas C)
      linarith
  have h_upper : (∑' n : Fin 11 → ℤ, w_n n * dualProfile B c11 c9 c7 c5 c3 cCos cuts (t_n n)) ≤ B * δ := by
    have hsum_B : Summable (fun n : Fin 11 → ℤ => w_n n * B) := hw_sum.mul_right B
    have hsum_11 : Summable (fun n : Fin 11 → ℤ => w_n n * (c11 * omega11 (t_n n))) := by
      refine Summable.of_norm_bounded (hw_sum.mul_right |c11|) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n), abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (abs_omega11_le_one _)) (hw_nn n)
    have hsum_9 : Summable (fun n : Fin 11 → ℤ => w_n n * (c9 * omega9 (t_n n))) := by
      refine Summable.of_norm_bounded (hw_sum.mul_right |c9|) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n), abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (abs_omega9_le_one _)) (hw_nn n)
    have hsum_7 : Summable (fun n : Fin 11 → ℤ => w_n n * (c7 * omega7 (t_n n))) := by
      refine Summable.of_norm_bounded (hw_sum.mul_right |c7|) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n), abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (abs_omega7_le_one _)) (hw_nn n)
    have hsum_5 : Summable (fun n : Fin 11 → ℤ => w_n n * (c5 * omega5 (t_n n))) := by
      refine Summable.of_norm_bounded (hw_sum.mul_right |c5|) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n), abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (abs_omega5_le_one _)) (hw_nn n)
    have hsum_3 : Summable (fun n : Fin 11 → ℤ => w_n n * (c3 * Real.sinc (t_n n))) := by
      refine Summable.of_norm_bounded (hw_sum.mul_right |c3|) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n), abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)) (hw_nn n)
    have hsum_c : Summable (fun n : Fin 11 → ℤ => w_n n * (cCos * Real.cos (t_n n))) := by
      refine Summable.of_norm_bounded (hw_sum.mul_right |cCos|) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n), abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (hw_nn n)
    have hsum_cuts : Summable (fun n : Fin 11 → ℤ =>
        w_n n * (cuts.map fun C => C.weight * C.response (t_n n)).sum) := by
      let Bc : ℝ :=
        (cuts.map fun D => D.weight * ∑ i : Fin D.arity, ∑ j : Fin D.arity, |D.coeff i j|).sum
      refine Summable.of_norm_bounded (hw_sum.mul_right Bc) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
      refine mul_le_mul_of_nonneg_left ?_ (hw_nn n)
      have := abs_dualProfile_le 0 0 0 0 0 0 0 cuts (t_n n)
      simpa [dualProfile, Bc] using this
    have hexpand : (fun n : Fin 11 → ℤ => w_n n * dualProfile B c11 c9 c7 c5 c3 cCos cuts (t_n n)) =
        fun n => ((((((w_n n * B + w_n n * (c11 * omega11 (t_n n))) +
          w_n n * (c9 * omega9 (t_n n))) + w_n n * (c7 * omega7 (t_n n))) +
          w_n n * (c5 * omega5 (t_n n))) + w_n n * (c3 * Real.sinc (t_n n))) +
          w_n n * (cCos * Real.cos (t_n n))) -
          w_n n * (cuts.map fun C => C.weight * C.response (t_n n)).sum := by
      ext n; unfold dualProfile; ring
    rw [hexpand,
      Summable.tsum_sub ((((((hsum_B.add hsum_11).add hsum_9).add hsum_7).add hsum_5).add hsum_3).add hsum_c) hsum_cuts,
      Summable.tsum_add (((((hsum_B.add hsum_11).add hsum_9).add hsum_7).add hsum_5).add hsum_3) hsum_c,
      Summable.tsum_add ((((hsum_B.add hsum_11).add hsum_9).add hsum_7).add hsum_5) hsum_3,
      Summable.tsum_add (((hsum_B.add hsum_11).add hsum_9).add hsum_7) hsum_5,
      Summable.tsum_add ((hsum_B.add hsum_11).add hsum_9) hsum_7,
      Summable.tsum_add (hsum_B.add hsum_11) hsum_9,
      Summable.tsum_add hsum_B hsum_11]
    have hB_eval : (∑' n : Fin 11 → ℤ, w_n n * B) = B * δ := by
      have : (fun n : Fin 11 → ℤ => w_n n * B) = fun n => B * w_n n := by ext n; ring
      rw [this, tsum_mul_left, hw_hasSum.tsum_eq]
    have h11_eval : (∑' n : Fin 11 → ℤ, w_n n * (c11 * omega11 (t_n n))) = 0 := by
      have : (fun n : Fin 11 → ℤ => w_n n * (c11 * omega11 (t_n n))) =
          fun n => c11 * (w_n n * omega11 (t_n n)) := by ext n; ring
      rw [this, tsum_mul_left, h_om11_zero, mul_zero]
    have h9_eval : (∑' n : Fin 11 → ℤ, w_n n * (c9 * omega9 (t_n n))) = 0 := by
      have : (fun n : Fin 11 → ℤ => w_n n * (c9 * omega9 (t_n n))) =
          fun n => c9 * (w_n n * omega9 (t_n n)) := by ext n; ring
      rw [this, tsum_mul_left, h_om9_zero, mul_zero]
    have h7_eval : (∑' n : Fin 11 → ℤ, w_n n * (c7 * omega7 (t_n n))) = 0 := by
      have : (fun n : Fin 11 → ℤ => w_n n * (c7 * omega7 (t_n n))) =
          fun n => c7 * (w_n n * omega7 (t_n n)) := by ext n; ring
      rw [this, tsum_mul_left, h_om7_zero, mul_zero]
    have h5_eval : (∑' n : Fin 11 → ℤ, w_n n * (c5 * omega5 (t_n n))) = 0 := by
      have : (fun n : Fin 11 → ℤ => w_n n * (c5 * omega5 (t_n n))) =
          fun n => c5 * (w_n n * omega5 (t_n n)) := by ext n; ring
      rw [this, tsum_mul_left, h_om5_zero, mul_zero]
    have h3_eval : (∑' n : Fin 11 → ℤ, w_n n * (c3 * Real.sinc (t_n n))) = 0 := by
      have : (fun n : Fin 11 → ℤ => w_n n * (c3 * Real.sinc (t_n n))) =
          fun n => c3 * (w_n n * Real.sinc (t_n n)) := by ext n; ring
      rw [this, tsum_mul_left, h_sinc_zero, mul_zero]
    have hc_eval : (∑' n : Fin 11 → ℤ, w_n n * (cCos * Real.cos (t_n n))) = 0 := by
      have : (fun n : Fin 11 → ℤ => w_n n * (cCos * Real.cos (t_n n))) =
          fun n => cCos * (w_n n * Real.cos (t_n n)) := by ext n; ring
      rw [this, tsum_mul_left, h_cos_zero, mul_zero]
    rw [hB_eval, h11_eval, h9_eval, h7_eval, h5_eval, h3_eval, hc_eval]
    linarith [hcuts_nonneg cuts]
  have hδ2_le : δ ^ 2 ≤ B * δ := h_lower.trans h_upper
  have hδ_le_B : δ ≤ B := by
    rcases eq_or_lt_of_le hδ_nn with h0 | hpos
    · rw [← h0]; exact hB
    · nlinarith
  have hP11 : 0 < (L + 2) ^ 11 := pow_pos (by linarith) 11
  rw [hδ_eq, div_le_iff₀ hP11] at hδ_le_B
  exact hδ_le_B

/-- **Measurable Set Upper Density Bound in `ℝ¹¹` from a Certified Dual Profile**. -/
theorem upperCubeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c11 c9 c7 c5 c3 cCos : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c11 c9 c7 c5 c3 cCos cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c11 c9 c7 c5 c3 cCos cuts t)
    {A : Set Space11} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  upperCubeDensity_le_of_compact_volume_bound
    (fun hL _ hK_comp hK_cube hK_avoid =>
      compact_volume_le_of_dualProfile hB c11 c9 c7 c5 c3 cCos cuts h_zero h_pos hL hK_comp hK_cube hK_avoid)
    hA_meas hA_avoid

/-- **Supreme 11D Unit-Distance-Avoiding Density Bound (`m₁(ℝ¹¹) ≤ B`) from a Certified Dual Profile**. -/
theorem unitDistanceSupremeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (c11 c9 c7 c5 c3 cCos : ℝ)
    (cuts : List PlanarHypermetricCut)
    (h_zero : 1 ≤ dualProfile B c11 c9 c7 c5 c3 cCos cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c11 c9 c7 c5 c3 cCos cuts t) :
    unitDistanceSupremeDensity ≤ B :=
  unitDistanceSupremeDensity_le_of_compact_volume_bound
    (fun hL _ hK_comp hK_cube hK_avoid =>
      compact_volume_le_of_dualProfile hB c11 c9 c7 c5 c3 cCos cuts h_zero h_pos hL hK_comp hK_cube hK_avoid)

end

end TruthMines.UnitDistanceDensity11D
