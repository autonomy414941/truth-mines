/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TruthMines.Core.NumberTheory.Transcendence.Shared.PrimeLogs

/-!
# Global Boundary-Phase Comparison on the Critical Line (`Re(s) = 1/2`)

This module formalizes Step 5 of the unconditional non-normal prime-degree automorphic
induction proof — the global boundary-phase elimination argument on `Re(s) = 1/2`:

1. **Critical-Line Poles, Bad-Place `S¹` Factors, and Archimedean Gamma-Shift Balance**:
   - Arbitrary meromorphic zeros/poles `(i (t - γ₀))^{m₀}` (`m₀ ∈ ℤ`, including negative orders
     from critical-line denominator zeros) cancel to the constant unimodular sign `(-1)^{m₀}` in
     the boundary ratio `U^S(1/2 + i t) / conj(U^S(1/2 + i t))` off `t = γ₀`.
   - Bad-place linear Euler factors `(1 - conj(u) z⁻¹) / (1 - u z)` have modulus `1` for every
     `z ∈ S¹` and every `u ∈ ℂ` with `1 - u z ≠ 0` (covering both tempered `‖u‖ = 1` and
     non-tempered `‖u‖ ≠ 1` bad-place parameters without assuming Ramanujan at ramified places).
   - Conjugation-invariant archimedean `Γ_ℝ`-shift multisets (`∑ Im α_j = ∑ Im β_j = 0`) have
     identically zero Stirling `t^γ` exponent `γ = 0` and unimodular leading constant `‖c_∞‖ = 1`
     without local parameter matching.

2. **Fatou `L²([T, 2T])` Boundary Limit Transfer**:
   Uniform `L²` approximation bounds on `Re(s) = 1/2 + σ_k` (`σ_k ↓ 0⁺`) transfer to the a.e.
   boundary limit on `(T, 2T]` across any finite set of critical-line poles.

3. **Strict Uniform Fourier Contraction for Winding-Number-Zero Circle Phases**:
   For every real-valued `C²` `1`-periodic function `Θ : ℝ → ℝ`, the circle phase map
   `f([x]) = exp(i Θ(x))` on `AddCircle (1 : ℝ)` has `ℓ¹`-summable Fourier coefficients, and
   whenever `Θ` is non-constant (`∃ x, Θ x ≠ Θ 0`, e.g., when some sine coefficient is nonzero),
   there exists a strict uniform contraction constant `0 ≤ q < 1` such that
   `∀ n : ℤ, ‖fourierCoeff f n‖ ≤ q < 1`.

4. **Prime-Log Frequency Uniqueness for Arbitrary Real `b ∈ ℝ` and Good-Prime Elimination**:
   Using `PrimeLogs.prime_mult_independent` from `TruthMines.Core`, for **any** real exponent
   `b ∈ ℝ` (requiring no conductor-support hypothesis) and any prime `p₀ ∉ S'`, at most one
   frequency pair `(n, m)` satisfies `n log p₀ + ∑_{q ∈ S'} m(q) log q = b`. Combining this with
   dyadic `[T, 2T]` oscillatory decay and the strict uniform Fourier contraction `q < 1` forces
   `Θ` to be constant and every good-prime sine coefficient to vanish.
-/

@[expose] public section

namespace TruthMines.NonNormalPrimeAutomorphicInduction

noncomputable section

open Complex MeasureTheory Filter Set AddCircle
open scoped Real Topology
/-! ## Section 1: Critical-Line Poles, Bad-Place `S¹` Factors, and Archimedean Gamma Balance -/

/-- **Critical-Line Meromorphic Zero/Pole Phase Cancellation**:
Along `Re(s) = 1/2`, any local factor `(i (t - γ₀))^{m₀}` of integer order `m₀ ∈ ℤ` (in particular
`m₀ < 0` at a critical-line pole of `U^S(s)` caused by a denominator zero) has constant unimodular
conjugate ratio `(-1)^{m₀}` for all `t ≠ γ₀`. -/
theorem criticalLine_meromorphic_phase_ratio (m0 : ℤ) {t γ0 : ℝ} (ht : t ≠ γ0) :
    let w : ℂ := ((t - γ0 : ℝ) : ℂ) * Complex.I
    w ^ m0 / starRingEnd ℂ (w ^ m0) = (-1 : ℂ) ^ m0 ∧ ‖(-1 : ℂ) ^ m0‖ = 1 := by
  intro w
  have hw_ne : w ≠ 0 := mul_ne_zero (by exact_mod_cast sub_ne_zero.mpr ht) Complex.I_ne_zero
  have hwm_ne : w ^ m0 ≠ 0 := zpow_ne_zero m0 hw_ne
  have hconj_w : starRingEnd ℂ w = (-1 : ℂ) * w := by
    dsimp [w]
    simp
  have hneg1_sq : (-1 : ℂ) ^ m0 * (-1 : ℂ) ^ m0 = 1 := by
    rw [← mul_zpow]
    norm_num
  refine ⟨?_, by simp [norm_zpow]⟩
  rw [map_zpow₀]
  change w ^ m0 / (starRingEnd ℂ w) ^ m0 = (-1 : ℂ) ^ m0
  rw [hconj_w, mul_zpow (-1 : ℂ) w m0, mul_comm ((-1 : ℂ) ^ m0), div_mul_eq_div_div,
    div_self hwm_ne]
  rw [div_eq_iff (zpow_ne_zero m0 (by norm_num))]
  exact hneg1_sq.symm

/-- **Non-Unitary Bad-Place Parameter Nonvanishing on `S¹`**:
Any bad-place Euler root `u ∈ ℂ` with `‖u‖ ≠ 1` satisfies `1 - u z ≠ 0` everywhere on `S¹`. -/
theorem badPlace_one_sub_mul_ne_zero_of_norm_ne_one {u z : ℂ} (hu : ‖u‖ ≠ 1) (hz : ‖z‖ = 1) :
    1 - u * z ≠ 0 := by
  intro h0
  have h1 : u * z = 1 := (sub_eq_zero.mp h0).symm
  have hn : ‖u * z‖ = 1 := by rw [h1, norm_one]
  rw [norm_mul, hz, mul_one] at hn
  exact hu hn

/-- **Bad-Place Linear Euler Factor Unimodularity on `S¹` (Without Bad-Place Ramanujan)**:
For every `u ∈ ℂ` and `z ∈ S¹` with `1 - u z ≠ 0`, the functional-equation boundary factor
`(1 - conj(u) z⁻¹) / (1 - u z)` has modulus `1`. -/
theorem badPlace_linear_factor_conj_ratio_norm {u z : ℂ} (hz : ‖z‖ = 1) (huz : 1 - u * z ≠ 0) :
    ‖(1 - starRingEnd ℂ u * z⁻¹) / (1 - u * z)‖ = 1 := by
  have hz_inv : z⁻¹ = starRingEnd ℂ z := Complex.inv_eq_conj hz
  have hnum : 1 - starRingEnd ℂ u * z⁻¹ = starRingEnd ℂ (1 - u * z) := by
    rw [hz_inv, map_sub, map_one, map_mul]
  rw [hnum, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr huz)]

/-- **Tempered Bad-Place Linear Euler Factor Monomial Identity on `S¹`**:
When `‖u‖ = 1` and `‖z‖ = 1` with `1 - u z ≠ 0`, `(1 - conj(u) z⁻¹) / (1 - u z) = -conj(u) z⁻¹`. -/
theorem badPlace_unit_circle_monomial {u z : ℂ} (hu : ‖u‖ = 1) (hz : ‖z‖ = 1)
    (huz : 1 - u * z ≠ 0) :
    (1 - starRingEnd ℂ u * z⁻¹) / (1 - u * z) = -(starRingEnd ℂ u * z⁻¹) := by
  have hu_inv : starRingEnd ℂ u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  rw [div_eq_iff huz]
  calc 1 - starRingEnd ℂ u * z⁻¹
      = 1 - starRingEnd ℂ u * z⁻¹ := rfl
    _ = -(starRingEnd ℂ u * z⁻¹) * (1 - u * z) := by
      have hmul : (starRingEnd ℂ u * z⁻¹) * (u * z) = 1 := by
        calc (starRingEnd ℂ u * z⁻¹) * (u * z)
            = (starRingEnd ℂ u * u) * (z⁻¹ * z) := by ring
          _ = 1 := by rw [hu_inv, inv_mul_cancel₀ hz_ne, mul_one]
      linear_combination -hmul

/-- **Archimedean `Γ_ℝ`-Shift Stirling Exponent Vanishing (`γ = 0`) and Unimodular Phase**:
Whenever two `M`-element `Γ_ℝ`-shift families `α, β : Fin M → ℂ` have zero imaginary sum
(`∑ Im α_j = ∑ Im β_j = 0`, automatic for self-contragredient Rankin–Selberg factors), the Stirling
power exponent `γ = (1/2) ∑ (Im β_j - Im α_j)` vanishes identically and the leading constant
`c_∞ = exp((π i / 2) ∑ (Re β_j - Re α_j))` has modulus `1`. -/
theorem archimedean_stirling_exponent_and_phase {M : ℕ} (α β : Fin M → ℂ)
    (hα : ∑ j, (α j).im = 0) (hβ : ∑ j, (β j).im = 0) :
    (1 / 2 : ℝ) * ∑ j, ((β j).im - (α j).im) = 0 ∧
      ‖Complex.exp ((((Real.pi / 2) * ∑ j, ((β j).re - (α j).re) : ℝ) : ℂ) * Complex.I)‖ = 1 := by
  refine ⟨?_, Complex.norm_exp_ofReal_mul_I _⟩
  rw [Finset.sum_sub_distrib, hβ, hα, sub_self, mul_zero]

/-! ## Section 2: Fatou `L²([T, 2T])` Boundary Limit Transfer Across Critical-Line Poles -/

/-- **Fatou `L²((T, 2T])` Boundary Transfer**:
If square-integrable approximations `F k : ℝ → ℂ` (`k ∈ ℕ`, corresponding to `σ_k ↓ 0⁺`) satisfy
`∫_{t ∈ (T, 2T]} ‖F k t‖² dt ≤ B` uniformly in `k` and converge a.e. on `(T, 2T]` to a measurable
boundary limit `F0`, then `F0` is square-integrable on `(T, 2T]` and
`∫_{t ∈ (T, 2T]} ‖F0 t‖² dt ≤ B`. -/
theorem fatou_dyadic_L2_boundary_transfer {T B : ℝ} (hB : 0 ≤ B)
    (F : ℕ → ℝ → ℂ) (F0 : ℝ → ℂ)
    (hint : ∀ k, Integrable (fun t => ‖F k t‖ ^ 2) (volume.restrict (Ioc T (2 * T))))
    (hbound : ∀ k, ∫ t in Ioc T (2 * T), ‖F k t‖ ^ 2 ≤ B)
    (hlim : ∀ᵐ t ∂(volume.restrict (Ioc T (2 * T))),
      Tendsto (fun k => F k t) atTop (𝓝 (F0 t))) :
    Integrable (fun t => ‖F0 t‖ ^ 2) (volume.restrict (Ioc T (2 * T))) ∧
      ∫ t in Ioc T (2 * T), ‖F0 t‖ ^ 2 ≤ B := by
  let μ := volume.restrict (Ioc T (2 * T))
  have hl_bound : ∀ k, ∫⁻ t, ENNReal.ofReal (‖F k t‖ ^ 2) ∂μ ≤ ENNReal.ofReal B := by
    intro k
    have hnn : 0 ≤ᵐ[μ] fun t => ‖F k t‖ ^ 2 := Eventually.of_forall fun _ => sq_nonneg _
    rw [← ofReal_integral_eq_lintegral_ofReal (hint k) hnn]
    exact ENNReal.ofReal_le_ofReal (hbound k)
  have hae_meas : ∀ k, AEMeasurable (fun t => ENNReal.ofReal (‖F k t‖ ^ 2)) μ :=
    fun k => (hint k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hae_F0 : AEStronglyMeasurable (fun t => ‖F0 t‖ ^ 2) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hint k).aestronglyMeasurable)
      (hlim.mono fun t ht => (ht.norm.pow 2))
  have hliminf_eq :
      (fun t => ENNReal.ofReal (‖F0 t‖ ^ 2)) =ᵐ[μ]
        fun t => liminf (fun k => ENNReal.ofReal (‖F k t‖ ^ 2)) atTop := by
    filter_upwards [hlim] with t ht
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (ht.norm.pow 2)).liminf_eq.symm
  have hfatou : ∫⁻ t, ENNReal.ofReal (‖F0 t‖ ^ 2) ∂μ ≤ ENNReal.ofReal B := by
    calc ∫⁻ t, ENNReal.ofReal (‖F0 t‖ ^ 2) ∂μ
        = ∫⁻ t, liminf (fun k => ENNReal.ofReal (‖F k t‖ ^ 2)) atTop ∂μ :=
          lintegral_congr_ae hliminf_eq
      _ ≤ liminf (fun k => ∫⁻ t, ENNReal.ofReal (‖F k t‖ ^ 2) ∂μ) atTop :=
          lintegral_liminf_le' hae_meas
      _ ≤ ENNReal.ofReal B := liminf_le_of_frequently_le' (Frequently.of_forall hl_bound)
  have hint0 : Integrable (fun t => ‖F0 t‖ ^ 2) μ := by
    refine ⟨hae_F0, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∀ t, ‖‖F0 t‖ ^ 2‖ₑ = ENNReal.ofReal (‖F0 t‖ ^ 2) := fun t => by
      rw [Real.enorm_eq_ofReal (sq_nonneg _)]
    simp_rw [hnorm]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  refine ⟨hint0, ?_⟩
  have hnn0 : 0 ≤ᵐ[μ] fun t => ‖F0 t‖ ^ 2 := Eventually.of_forall fun _ => sq_nonneg _
  have hof : ENNReal.ofReal (∫ t, ‖F0 t‖ ^ 2 ∂μ) ≤ ENNReal.ofReal B := by
    rwa [ofReal_integral_eq_lintegral_ofReal hint0 hnn0]
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp hof
/-! ## Section 3: Strict Uniform Fourier Contraction for Winding-Number-Zero Circle Phases -/

section CircleFourierContraction

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Lift a continuous `1`-periodic real phase `Θ : ℝ → ℝ` (`Θ (x + 1) = Θ x`, winding number `0`)
to a bundled continuous map `C(AddCircle (1 : ℝ), ℂ)` defined by `[x] ↦ exp(i Θ(x))`. -/
def expPhaseMap (Θ : ℝ → ℝ) (hper : Function.Periodic Θ 1) (hcont : Continuous Θ) :
    C(AddCircle (1 : ℝ), ℂ) where
  toFun := (show Function.Periodic (fun x : ℝ => Complex.exp ((Θ x : ℂ) * Complex.I)) 1 from
    fun x => by simp [hper x]).lift
  continuous_toFun := by
    rw [continuous_coinduced_dom]
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hcont).mul continuous_const)

@[simp]
theorem expPhaseMap_coe_apply (Θ : ℝ → ℝ) (hper : Function.Periodic Θ 1) (hcont : Continuous Θ)
    (x : ℝ) :
    expPhaseMap Θ hper hcont (x : AddCircle (1 : ℝ)) = Complex.exp ((Θ x : ℂ) * Complex.I) := by
  change (show Function.Periodic (fun y : ℝ => Complex.exp ((Θ y : ℂ) * Complex.I)) 1 from
    fun y => by simp [hper y]).lift (x : AddCircle (1 : ℝ)) = _
  exact Function.Periodic.lift_coe _ _

theorem norm_expPhaseMap (Θ : ℝ → ℝ) (hper : Function.Periodic Θ 1) (hcont : Continuous Θ)
    (y : AddCircle (1 : ℝ)) :
    ‖expPhaseMap Θ hper hcont y‖ = 1 := by
  induction y using QuotientAddGroup.induction_on with
  | H x =>
    rw [expPhaseMap_coe_apply]
    exact Complex.norm_exp_ofReal_mul_I (Θ x)

theorem fourierCoeff_expPhaseMap_norm_le_one (Θ : ℝ → ℝ) (hper : Function.Periodic Θ 1)
    (hcont : Continuous Θ) (n : ℤ) :
    ‖fourierCoeff (expPhaseMap Θ hper hcont) n‖ ≤ 1 := by
  calc ‖fourierCoeff (expPhaseMap Θ hper hcont) n‖
      = ‖∫ y : AddCircle (1 : ℝ), fourier (-n) y • expPhaseMap Θ hper hcont y ∂haarAddCircle‖ := rfl
    _ ≤ ∫ y : AddCircle (1 : ℝ),
          ‖fourier (-n) y • expPhaseMap Θ hper hcont y‖ ∂haarAddCircle :=
        norm_integral_le_integral_norm _
    _ = ∫ _ : AddCircle (1 : ℝ), (1 : ℝ) ∂haarAddCircle := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        change ‖fourier (-n) y • expPhaseMap Θ hper hcont y‖ = 1
        rw [smul_eq_mul, norm_mul, fourier_apply, Circle.norm_coe, norm_expPhaseMap, mul_one]
    _ = 1 := by simp

private lemma complex_eq_one_of_norm_eq_one_of_re_eq_one {w : ℂ} (hn : ‖w‖ = 1) (hr : w.re = 1) :
    w = 1 := by
  have hnsq : Complex.normSq w = 1 := by
    rw [Complex.normSq_eq_norm_sq, hn, one_pow]
  rw [Complex.normSq_apply, hr] at hnsq
  have him0 : w.im = 0 := by nlinarith
  apply Complex.ext
  · simpa using hr
  · simpa using him0

/-- **Pointwise Strict Fourier Contraction (`‖f̂(n)‖ < 1` for Every `n ∈ ℤ`)**:
If `Θ : ℝ → ℝ` has continuous derivative `Θ' : ℝ → ℝ`, is `1`-periodic (`Θ(x + 1) = Θ(x)`,
hence winding number `0`), and is not constant (`∃ x, Θ x ≠ Θ 0`), then every Fourier coefficient
of `expPhaseMap Θ` has norm strictly less than `1`. -/
theorem fourierCoeff_expPhaseMap_norm_lt_one (Θ Θ' : ℝ → ℝ) (hper : Function.Periodic Θ 1)
    (hd1 : ∀ x : ℝ, HasDerivAt Θ (Θ' x) x) (hcont1 : Continuous Θ')
    (hnc : ∃ x : ℝ, Θ x ≠ Θ 0) (n : ℤ) :
    let hcont : Continuous Θ := continuous_iff_continuousAt.mpr fun x => (hd1 x).continuousAt
    ‖fourierCoeff (expPhaseMap Θ hper hcont) n‖ < 1 := by
  intro hcont
  let f := expPhaseMap Θ hper hcont
  have hle := fourierCoeff_expPhaseMap_norm_le_one Θ hper hcont n
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    let c : ℂ := fourierCoeff f n
    have hc_norm : ‖c‖ = 1 := heq
    have hc_int : c = ∫ x in (0 : ℝ)..1,
        fourier (-n) (x : AddCircle (1 : ℝ)) * f (x : AddCircle (1 : ℝ)) := by
      simpa [c, smul_eq_mul] using fourierCoeff_eq_intervalIntegral f n 0
    let w : ℝ → ℂ := fun x =>
      starRingEnd ℂ c *
        (fourier (-n) (x : AddCircle (1 : ℝ)) * f (x : AddCircle (1 : ℝ)))
    have hw_cont : Continuous w := by
      refine continuous_const.mul ?_
      exact ((map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' 1)).mul
        ((map_continuous f).comp (AddCircle.continuous_mk' 1))
    have hw_norm : ∀ x : ℝ, ‖w x‖ = 1 := fun x => by
      change ‖starRingEnd ℂ c *
        (fourier (-n) (x : AddCircle (1 : ℝ)) * f (x : AddCircle (1 : ℝ)))‖ = 1
      rw [norm_mul, Complex.norm_conj, hc_norm, one_mul, norm_mul, fourier_apply,
        Circle.norm_coe, one_mul]
      exact norm_expPhaseMap Θ hper hcont _
    let g : ℝ → ℝ := fun x => 1 - (w x).re
    have hg_cont : Continuous g := continuous_const.sub (Complex.continuous_re.comp hw_cont)
    have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := fun x => by
      have hre_le : (w x).re ≤ ‖w x‖ := Complex.re_le_norm (w x)
      rw [hw_norm x] at hre_le
      dsimp [g]; linarith
    have hint_w : ∫ x in (0 : ℝ)..1, w x = 1 := by
      have hmul : starRingEnd ℂ c * c = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
        norm_num
      calc ∫ x in (0 : ℝ)..1, w x
          = starRingEnd ℂ c *
              ∫ x in (0 : ℝ)..1,
                fourier (-n) (x : AddCircle (1 : ℝ)) * f (x : AddCircle (1 : ℝ)) :=
            intervalIntegral.integral_const_mul _ _
        _ = starRingEnd ℂ c * c := by rw [← hc_int]
        _ = 1 := hmul
    have hint_re : ∫ x in (0 : ℝ)..1, (w x).re = 1 := by
      have hre := Complex.reCLM.intervalIntegral_comp_comm
        (hw_cont.intervalIntegrable (μ := volume) 0 1)
      change ∫ x in (0 : ℝ)..1, (w x).re = (∫ x in (0 : ℝ)..1, w x).re at hre
      rw [hre, hint_w, Complex.one_re]
    have hint_g : ∫ x in (0 : ℝ)..1, g x = 0 := by
      have hc1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
      have hw_re : IntervalIntegrable (fun x : ℝ => (w x).re) volume 0 1 :=
        (Complex.continuous_re.comp hw_cont).intervalIntegrable (μ := volume) 0 1
      change (∫ x in (0 : ℝ)..1, ((1 : ℝ) - (w x).re)) = 0
      rw [intervalIntegral.integral_sub hc1 hw_re, hint_re]
      simp
    have hg_zero : ∀ x : ℝ, g x = 0 := by
      have hw_per : Function.Periodic w 1 := fun x => by
        change starRingEnd ℂ c *
          (fourier (-n) ((x + 1 : ℝ) : AddCircle (1 : ℝ)) *
            f ((x + 1 : ℝ) : AddCircle (1 : ℝ))) =
          starRingEnd ℂ c *
            (fourier (-n) (x : AddCircle (1 : ℝ)) * f (x : AddCircle (1 : ℝ)))
        have h1 : ((x + 1 : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
          simp
        rw [h1]
      have hg_per : Function.Periodic g 1 := fun x => by dsimp [g]; rw [hw_per x]
      intro x0
      by_contra hne
      have hpos : 0 < g x0 := lt_of_le_of_ne (hg_nonneg x0) (Ne.symm hne)
      obtain ⟨δ0, hδ0_pos, hδ0⟩ :=
        Metric.continuousAt_iff.mp hg_cont.continuousAt (g x0 / 2) (half_pos hpos)
      let δ : ℝ := min (δ0 / 2) 1
      have hδ_pos : 0 < δ := lt_min (half_pos hδ0_pos) zero_lt_one
      have hδ_le1 : δ ≤ 1 := min_le_right _ _
      have hhalf_le : ∀ x ∈ Icc x0 (x0 + δ), g x0 / 2 ≤ g x := by
        intro x hx
        have hdist : dist x x0 < δ0 := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
          have h1 : x - x0 ≤ δ := by linarith [hx.2]
          have h2 : δ ≤ δ0 / 2 := min_le_left _ _
          linarith
        have hclose := hδ0 hdist
        rw [Real.dist_eq] at hclose
        linarith [(abs_lt.mp hclose).1]
      have hint_x0 : ∫ x in x0..(x0 + 1), g x = 0 := by
        have hper_int := hg_per.intervalIntegral_add_eq x0 0
        rw [zero_add] at hper_int
        exact hper_int.trans hint_g
      have hsplit : (∫ x in x0..(x0 + δ), g x) + (∫ x in (x0 + δ)..(x0 + 1), g x) =
          ∫ x in x0..(x0 + 1), g x :=
        intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
      have hlow1 : δ * (g x0 / 2) ≤ ∫ x in x0..(x0 + δ), g x := by
        have hc_int : ∫ _ in x0..(x0 + δ), (g x0 / 2) = δ * (g x0 / 2) := by
          simp [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [← hc_int]
        exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hg_cont.intervalIntegrable _ _) hhalf_le
      have hlow2 : 0 ≤ ∫ x in (x0 + δ)..(x0 + 1), g x :=
        intervalIntegral.integral_nonneg (by linarith) (fun x _ => hg_nonneg x)
      have hprod_pos : 0 < δ * (g x0 / 2) := mul_pos hδ_pos (half_pos hpos)
      linarith
    have hw_eq_one : ∀ x : ℝ, w x = 1 := fun x =>
      complex_eq_one_of_norm_eq_one_of_re_eq_one (hw_norm x) (by
        have := hg_zero x; dsimp [g] at this; linarith)
    have hΘ_diff : Differentiable ℝ Θ := fun x => (hd1 x).differentiableAt
    have hΘ'_eq : ∀ x : ℝ, Θ' x = 2 * Real.pi * (n : ℝ) := by
      intro x
      let E : ℝ → ℂ := fun y =>
        starRingEnd ℂ c *
          Complex.exp (((Θ y - 2 * Real.pi * (n : ℝ) * y : ℝ) : ℂ) * Complex.I)
      have hE_eq_w : E = w := by
        ext y
        change starRingEnd ℂ c *
          Complex.exp (((Θ y - 2 * Real.pi * (n : ℝ) * y : ℝ) : ℂ) * Complex.I) =
          starRingEnd ℂ c *
            (fourier (-n) (y : AddCircle (1 : ℝ)) *
              expPhaseMap Θ hper hcont (y : AddCircle (1 : ℝ)))
        rw [fourier_coe_apply, expPhaseMap_coe_apply]
        congr 1
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hE_const : ∀ y : ℝ, E y = 1 := fun y => by rw [hE_eq_w]; exact hw_eq_one y
      have hd0 : HasDerivAt E 0 x := by
        simpa [funext hE_const] using hasDerivAt_const x (1 : ℂ)
      have hinner : HasDerivAt (fun y : ℝ => Θ y - 2 * Real.pi * (n : ℝ) * y)
          (Θ' x - 2 * Real.pi * (n : ℝ)) x := by
        have hlin : HasDerivAt (fun y : ℝ => 2 * Real.pi * (n : ℝ) * y)
            (2 * Real.pi * (n : ℝ)) x := by
          simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (n : ℝ))
        exact (hd1 x).sub hlin
      have hinnerC : HasDerivAt
          (fun y : ℝ => (((Θ y - 2 * Real.pi * (n : ℝ) * y : ℝ) : ℂ) * Complex.I))
          (((Θ' x - 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) x := by
        simpa using hinner.ofReal_comp.mul_const Complex.I
      have hd_exp : HasDerivAt E
          (starRingEnd ℂ c *
            (Complex.exp (((Θ x - 2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I) *
              (((Θ' x - 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I))) x := by
        dsimp [E]
        exact (hinnerC.cexp).const_mul (starRingEnd ℂ c)
      have heq0 := hd_exp.unique hd0
      have hc_ne : starRingEnd ℂ c ≠ 0 := by
        intro h0
        have : ‖starRingEnd ℂ c‖ = 0 := by rw [h0, norm_zero]
        rw [Complex.norm_conj, hc_norm] at this
        norm_num at this
      have hmul0 :
          (((Θ' x - 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) = 0 := by
        have h1 := (mul_eq_zero.mp heq0).resolve_left hc_ne
        exact (mul_eq_zero.mp h1).resolve_left (Complex.exp_ne_zero _)
      have hreal0 : ((Θ' x - 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) = 0 :=
        (mul_eq_zero.mp hmul0).resolve_right Complex.I_ne_zero
      have hsub0 : Θ' x - 2 * Real.pi * (n : ℝ) = 0 := Complex.ofReal_eq_zero.mp hreal0
      linarith
    have hn_zero : (n : ℝ) = 0 := by
      have hftc : ∫ x in (0 : ℝ)..1, Θ' x = Θ 1 - Θ 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd1 x)
          (hcont1.intervalIntegrable 0 1)
      have hper0 : Θ 1 - Θ 0 = 0 := by
        have h10 : Θ (0 + 1) = Θ 0 := hper 0
        rw [zero_add] at h10
        linarith
      have hconst_int : ∫ x in (0 : ℝ)..1, Θ' x = 2 * Real.pi * (n : ℝ) := by
        simp_rw [hΘ'_eq, intervalIntegral.integral_const, smul_eq_mul]
        ring
      have hpi_n : 2 * Real.pi * (n : ℝ) = 0 := by linarith
      have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      exact (mul_eq_zero.mp hpi_n).resolve_left h2pi_ne
    have hderiv_zero : ∀ x : ℝ, deriv Θ x = 0 := fun x => by
      rw [(hd1 x).deriv, hΘ'_eq x, hn_zero, mul_zero]
    have hconst : ∀ x : ℝ, Θ x = Θ 0 := fun x => is_const_of_deriv_eq_zero hΘ_diff hderiv_zero x 0
    obtain ⟨x, hx⟩ := hnc
    exact hx (hconst x)

/-- Equality between `fourierCoeff` of `expPhaseMap` and `fourierCoeffOn` on `(0, 1]`. -/
private lemma fourierCoeff_expPhaseMap_eq_fourierCoeffOn (Θ : ℝ → ℝ)
    (hper : Function.Periodic Θ 1) (hcont : Continuous Θ) (n : ℤ) :
    fourierCoeff (expPhaseMap Θ hper hcont) n =
      fourierCoeffOn zero_lt_one (fun x : ℝ => Complex.exp ((Θ x : ℂ) * Complex.I)) n := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0, fourierCoeffOn_eq_integral]
  simp only [sub_zero, zero_add]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [smul_eq_mul, smul_eq_mul, fourier_coe_apply, fourier_coe_apply, expPhaseMap_coe_apply,
    sub_zero]

/-- **Inverse-Square Fourier Decay (`O(1 / n²)`) via Periodic Twice Integration by Parts**:
For every `1`-periodic real phase `Θ : ℝ → ℝ` with derivatives `Θ'` and continuous `Θ''`, there
exists `C ≥ 0` such that `‖fourierCoeff (expPhaseMap Θ) n‖ ≤ C / (n : ℝ) ^ 2` for every `n ≠ 0`. -/
theorem fourierCoeff_expPhaseMap_inv_sq_bound (Θ Θ' Θ'' : ℝ → ℝ) (hper : Function.Periodic Θ 1)
    (hd1 : ∀ x : ℝ, HasDerivAt Θ (Θ' x) x) (hd2 : ∀ x : ℝ, HasDerivAt Θ' (Θ'' x) x)
    (hcont2 : Continuous Θ'') :
    let hcont : Continuous Θ := continuous_iff_continuousAt.mpr fun x => (hd1 x).continuousAt
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, n ≠ 0 →
      ‖fourierCoeff (expPhaseMap Θ hper hcont) n‖ ≤ C / (n : ℝ) ^ 2 := by
  intro hcont
  have hcont1 : Continuous Θ' := continuous_iff_continuousAt.mpr fun x => (hd2 x).continuousAt
  have hper1 : Function.Periodic Θ' 1 := fun x => by
    have hshift := (hd1 (x + 1)).comp x ((hasDerivAt_id x).add_const (1 : ℝ))
    rw [mul_one] at hshift
    have hsame : (Θ ∘ fun y : ℝ => id y + 1) = Θ := funext hper
    rw [hsame] at hshift
    exact hshift.unique (hd1 x)
  let F : ℝ → ℂ := fun x => Complex.exp ((Θ x : ℂ) * Complex.I)
  let F' : ℝ → ℂ := fun x => F x * ((Θ' x : ℂ) * Complex.I)
  let F'' : ℝ → ℂ := fun x =>
    F' x * ((Θ' x : ℂ) * Complex.I) + F x * ((Θ'' x : ℂ) * Complex.I)
  have hdF : ∀ x : ℝ, HasDerivAt F (F' x) x := fun x => by
    dsimp [F, F']
    exact ((hd1 x).ofReal_comp.mul_const Complex.I).cexp
  have hdF' : ∀ x : ℝ, HasDerivAt F' (F'' x) x := fun x => by
    dsimp [F', F'']
    exact (hdF x).mul ((hd2 x).ofReal_comp.mul_const Complex.I)
  have hcontF'' : Continuous F'' := by
    have hcontF : Continuous F :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hcont).mul continuous_const)
    have hcontF' : Continuous F' :=
      hcontF.mul ((Complex.continuous_ofReal.comp hcont1).mul continuous_const)
    exact (hcontF'.mul ((Complex.continuous_ofReal.comp hcont1).mul continuous_const)).add
      (hcontF.mul ((Complex.continuous_ofReal.comp hcont2).mul continuous_const))
  have hF_end : F 1 - F 0 = 0 := by
    dsimp [F]
    have h10 : Θ 1 = Θ 0 := by simpa using hper 0
    rw [h10, sub_self]
  have hF'_end : F' 1 - F' 0 = 0 := by
    dsimp [F', F]
    have h10 : Θ 1 = Θ 0 := by simpa using hper 0
    have h10' : Θ' 1 = Θ' 0 := by simpa using hper1 0
    rw [h10, h10', sub_self]
  refine ⟨(∫ x in (0 : ℝ)..1, ‖F'' x‖) / (4 * Real.pi ^ 2), ?_, ?_⟩
  · refine div_nonneg ?_ (by positivity)
    exact intervalIntegral.integral_nonneg zero_le_one (fun x _ => norm_nonneg _)
  · intro n hn
    rw [fourierCoeff_expPhaseMap_eq_fourierCoeffOn]
    have hibp1 := fourierCoeffOn_of_hasDerivAt zero_lt_one hn (fun x _ => hdF x)
      ((continuous_iff_continuousAt.mpr fun x => (hdF' x).continuousAt).intervalIntegrable 0 1)
    have hibp2 := fourierCoeffOn_of_hasDerivAt zero_lt_one hn (fun x _ => hdF' x)
      (hcontF''.intervalIntegrable 0 1)
    simp only [hF_end, mul_zero, zero_sub, Complex.ofReal_one, Complex.ofReal_zero,
      sub_zero, one_mul] at hibp1
    simp only [hF'_end, mul_zero, zero_sub, Complex.ofReal_one, Complex.ofReal_zero,
      sub_zero, one_mul] at hibp2
    change fourierCoeffOn zero_lt_one F n = _ at hibp1
    rw [hibp1, hibp2]
    have hnorm_fc2 : ‖fourierCoeffOn zero_lt_one F'' n‖ ≤ ∫ x in (0 : ℝ)..1, ‖F'' x‖ := by
      rw [fourierCoeffOn_eq_integral]
      have h1 : (1 / ((1 : ℝ) - 0)) = 1 := by norm_num
      rw [h1, one_smul]
      refine le_trans (intervalIntegral.norm_integral_le_integral_norm zero_le_one) ?_
      exact le_of_eq (intervalIntegral.integral_congr fun x _ => by
        rw [smul_eq_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul])
    have hnorm_den :
        ‖(1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ))) *
          (-(1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
            (-fourierCoeffOn zero_lt_one F'' n)))‖ =
          ‖fourierCoeffOn zero_lt_one F'' n‖ / (4 * Real.pi ^ 2 * (n : ℝ) ^ 2) := by
      have halg : (1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ))) *
          (-(1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
            (-fourierCoeffOn zero_lt_one F'' n))) =
          fourierCoeffOn zero_lt_one F'' n /
            ((-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ^ 2) := by ring
      rw [halg, norm_div, norm_pow]
      congr 1
      have h1 : ‖-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)‖ = 2 * Real.pi * |(n : ℝ)| := by
        simp [abs_of_pos Real.pi_pos, mul_left_comm, mul_comm]
      rw [h1]
      ring_nf
      rw [sq_abs]
    rw [hnorm_den, div_div]
    exact div_le_div_of_nonneg_right hnorm_fc2 (by positivity)
/-- **`ℓ¹` Fourier Coefficient Summability for Smooth Winding-Number-Zero Circle Phases**:
For every `1`-periodic real phase `Θ : ℝ → ℝ` with derivatives `Θ'` and continuous `Θ''`,
`fourierCoeff (expPhaseMap Θ)` is `ℓ¹`-summable on `ℤ` (so its Fourier series converges
uniformly and everywhere pointwise to `expPhaseMap Θ`). -/
theorem summable_fourierCoeff_expPhaseMap (Θ Θ' Θ'' : ℝ → ℝ) (hper : Function.Periodic Θ 1)
    (hd1 : ∀ x : ℝ, HasDerivAt Θ (Θ' x) x) (hd2 : ∀ x : ℝ, HasDerivAt Θ' (Θ'' x) x)
    (hcont2 : Continuous Θ'') :
    let hcont : Continuous Θ := continuous_iff_continuousAt.mpr fun x => (hd1 x).continuousAt
    Summable (fourierCoeff (expPhaseMap Θ hper hcont)) := by
  intro hcont
  obtain ⟨C, _, hbound⟩ :=
    fourierCoeff_expPhaseMap_inv_sq_bound Θ Θ' Θ'' hper hd1 hd2 hcont2
  have hmaj : Summable (fun n : ℤ => C * |(n : ℝ)| ^ (-2 : ℝ) + if n = 0 then (1 : ℝ) else 0) :=
    ((Real.summable_abs_int_rpow one_lt_two).mul_left C).add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hmaj)
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : C * |(0 : ℝ)| ^ (-2 : ℝ) = 0 := by norm_num
    simp only [Int.cast_zero, h0, zero_add, ↓reduceIte]
    exact fourierCoeff_expPhaseMap_norm_le_one Θ hper hcont 0
  · simp only [hn, ↓reduceIte, add_zero]
    have hrpow : C * |(n : ℝ)| ^ (-2 : ℝ) = C / (n : ℝ) ^ 2 := by
      rw [Real.rpow_neg (abs_nonneg _), div_eq_mul_inv]
      norm_num [sq_abs]
    rw [hrpow]
    exact hbound n hn

/-- **Strict Uniform Circle Fourier Contraction (`sup_{n ∈ ℤ} ‖f̂(n)‖ ≤ q < 1`)**:
For every non-constant `1`-periodic real phase `Θ : ℝ → ℝ` (`∃ x, Θ x ≠ Θ 0`) with derivatives
`Θ'` and continuous `Θ''`, there exists a strict uniform contraction constant `q ∈ [0, 1)` such
that `‖fourierCoeff (expPhaseMap Θ) n‖ ≤ q < 1` for **all** `n ∈ ℤ`. -/
theorem periodic_exp_phase_uniform_contraction (Θ Θ' Θ'' : ℝ → ℝ) (hper : Function.Periodic Θ 1)
    (hd1 : ∀ x : ℝ, HasDerivAt Θ (Θ' x) x) (hd2 : ∀ x : ℝ, HasDerivAt Θ' (Θ'' x) x)
    (hcont2 : Continuous Θ'') (hnc : ∃ x : ℝ, Θ x ≠ Θ 0) :
    let hcont : Continuous Θ := continuous_iff_continuousAt.mpr fun x => (hd1 x).continuousAt
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ n : ℤ, ‖fourierCoeff (expPhaseMap Θ hper hcont) n‖ ≤ q := by
  intro hcont
  have hcont1 : Continuous Θ' := continuous_iff_continuousAt.mpr fun x => (hd2 x).continuousAt
  let f := expPhaseMap Θ hper hcont
  obtain ⟨C, hC_nn, hbound⟩ :=
    fourierCoeff_expPhaseMap_inv_sq_bound Θ Θ' Θ'' hper hd1 hd2 hcont2
  let N0 : ℕ := Nat.ceil (Real.sqrt (2 * C)) + 1
  have hN0_pos : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast Nat.succ_pos _
  have htail : ∀ n : ℤ, (N0 : ℝ) < |(n : ℝ)| → ‖fourierCoeff f n‖ ≤ 1 / 2 := by
    intro n hn_big
    have hn_ne : n ≠ 0 := by
      rintro rfl
      simp at hn_big
      linarith
    have h2C_le : 2 * C ≤ (n : ℝ) ^ 2 := by
      have hrt_le : Real.sqrt (2 * C) ≤ (N0 : ℝ) := by
        dsimp [N0]
        push_cast
        linarith [Nat.le_ceil (Real.sqrt (2 * C))]
      have hrt_lt : Real.sqrt (2 * C) < |(n : ℝ)| := lt_of_le_of_lt hrt_le hn_big
      calc 2 * C ≤ Real.sqrt (2 * C) ^ 2 := by
            rw [Real.sq_sqrt (by positivity)]
        _ ≤ |(n : ℝ)| ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * C)]) hrt_lt.le
        _ = (n : ℝ) ^ 2 := sq_abs _
    have hn_sq_pos : 0 < (n : ℝ) ^ 2 := by
      have : |(n : ℝ)| > 0 := lt_trans hN0_pos hn_big
      nlinarith [sq_abs (n : ℝ)]
    calc ‖fourierCoeff f n‖ ≤ C / (n : ℝ) ^ 2 := hbound n hn_ne
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hn_sq_pos two_pos]; linarith
  let box : Finset ℤ := Finset.Icc (-(N0 : ℤ)) (N0 : ℤ)
  have hbox_ne : box.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let q : ℝ := max (1 / 2) (box.sup' hbox_ne fun n => ‖fourierCoeff f n‖)
  refine ⟨q, by positivity, ?_, ?_⟩
  · refine max_lt (by norm_num) ?_
    rw [Finset.sup'_lt_iff]
    intro n _
    exact fourierCoeff_expPhaseMap_norm_lt_one Θ Θ' hper hd1 hcont1 hnc n
  · intro n
    by_cases hmem : n ∈ box
    · exact le_trans (Finset.le_sup' (fun m => ‖fourierCoeff f m‖) hmem) (le_max_right _ _)
    · have hnot : ¬ (-(N0 : ℤ) ≤ n ∧ n ≤ (N0 : ℤ)) := by
        simpa [box, Finset.mem_Icc] using hmem
      have habs : (N0 : ℝ) < |(n : ℝ)| := by
        rcases lt_or_ge n (-(N0 : ℤ)) with hlt | hge
        · have hgt : (N0 : ℤ) < -n := by omega
          have hgtR : (N0 : ℝ) < -(n : ℝ) := by exact_mod_cast hgt
          exact lt_of_lt_of_le hgtR (neg_le_abs _)
        · have hgt : (N0 : ℤ) < n := by omega
          have hgtR : (N0 : ℝ) < (n : ℝ) := by exact_mod_cast hgt
          exact lt_of_lt_of_le hgtR (le_abs_self _)
      exact le_trans (htail n habs) (le_max_left _ _)

end CircleFourierContraction
/-! ## Section 4: Prime-Log Frequency Uniqueness (`b ∈ ℝ`) and Good-Prime Phase Elimination -/

section GoodPrimeElimination

open TruthMines.Core.NumberTheory.Transcendence

/-- **Prime-Log Frequency Uniqueness for Arbitrary Real Exponent `b ∈ ℝ`**:
For any prime `p0 : Nat.Primes`, any finite set of primes `S'` with `p0 ∉ S'`, and **any** real
number `b ∈ ℝ` (requiring no conductor-support assumption on `b`), at most one integer frequency
pair `(n, m|_{S'})` satisfies `n log p0 + ∑_{q ∈ S'} m(q) log q = b`. -/
theorem primeLog_frequency_at_most_one_match (p0 : Nat.Primes) (S' : Finset Nat.Primes)
    (hp0 : p0 ∉ S') (b : ℝ) {n1 n2 : ℤ} {m1 m2 : Nat.Primes → ℤ}
    (h1 : (n1 : ℝ) * Real.log (p0.val : ℝ) +
      ∑ q ∈ S', (m1 q : ℝ) * Real.log (q.val : ℝ) = b)
    (h2 : (n2 : ℝ) * Real.log (p0.val : ℝ) +
      ∑ q ∈ S', (m2 q : ℝ) * Real.log (q.val : ℝ) = b) :
    n1 = n2 ∧ ∀ q ∈ S', m1 q = m2 q := by
  classical
  let e : Nat.Primes → ℤ := fun q => if q = p0 then n1 - n2 else m1 q - m2 q
  have hsum0 : ∑ q ∈ insert p0 S', (e q : ℝ) * Real.log (q.val : ℝ) = 0 := by
    rw [Finset.sum_insert hp0]
    have hrest : ∑ q ∈ S', (e q : ℝ) * Real.log (q.val : ℝ) =
        (∑ q ∈ S', (m1 q : ℝ) * Real.log (q.val : ℝ)) -
          (∑ q ∈ S', (m2 q : ℝ) * Real.log (q.val : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hne : q ≠ p0 := fun heq => hp0 (heq ▸ hq)
      dsimp [e]
      rw [ite_eq_right_iff.mpr fun h => absurd h hne]
      push_cast
      ring
    have head : (e p0 : ℝ) * Real.log (p0.val : ℝ) =
        (n1 : ℝ) * Real.log (p0.val : ℝ) - (n2 : ℝ) * Real.log (p0.val : ℝ) := by
      dsimp [e]
      rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
      push_cast
      ring
    rw [head, hrest]
    linarith
  have hprod : ∏ q ∈ insert p0 S', (q.val : ℂ) ^ (e q) = 1 := by
    have hterm : ∀ q : Nat.Primes,
        (q.val : ℂ) ^ (e q) =
          Complex.exp (((e q : ℝ) * Real.log (q.val : ℝ) : ℝ)) := fun q => by
      rw [← exp_primeLog q, ← Complex.exp_int_mul]
      congr 1
      dsimp [primeLog]
      push_cast
      rfl
    calc ∏ q ∈ insert p0 S', (q.val : ℂ) ^ (e q)
        = ∏ q ∈ insert p0 S', Complex.exp (((e q : ℝ) * Real.log (q.val : ℝ) : ℝ)) := by
            refine Finset.prod_congr rfl fun q _ => hterm q
      _ = Complex.exp (∑ q ∈ insert p0 S', (((e q : ℝ) * Real.log (q.val : ℝ) : ℝ) : ℂ)) := by
            rw [← Complex.exp_sum]
      _ = Complex.exp (((∑ q ∈ insert p0 S', (e q : ℝ) * Real.log (q.val : ℝ) : ℝ) : ℂ)) := by
            congr 1; push_cast; rfl
      _ = 1 := by rw [hsum0, Complex.ofReal_zero, Complex.exp_zero]
  have hall := prime_mult_independent e (insert p0 S') hprod
  constructor
  · have hp0_zero := hall p0 (Finset.mem_insert_self p0 S')
    dsimp [e] at hp0_zero
    rw [ite_eq_left_iff.mpr fun h => absurd rfl h] at hp0_zero
    omega
  · intro q hq
    have hq_zero := hall q (Finset.mem_insert_of_mem hq)
    have hne : q ≠ p0 := fun heq => hp0 (heq ▸ hq)
    dsimp [e] at hq_zero
    rw [ite_eq_right_iff.mpr fun h => absurd h hne] at hq_zero
    omega

/-- **Dyadic `[T, 2T]` Oscillatory Integral Decay (`O(1 / (|ω| T))`)**:
For every nonzero real frequency `ω ≠ 0` and every `T > 0`,
`‖(1 / T) ∫_T^{2T} exp(i ω t) dt‖ ≤ 2 / (|ω| * T)`, while for `ω = 0` the dyadic average equals `1`. -/
theorem dyadic_oscillatory_integral_bound {ω T : ℝ} (hω : ω ≠ 0) (hT : 0 < T) :
    ‖((1 / T : ℝ) : ℂ) * ∫ t in T..(2 * T), Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)‖ ≤
      2 / (|ω| * T) := by
  have hωC : (ω : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero
  let F : ℝ → ℂ := fun t => Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) / ((ω : ℂ) * Complex.I)
  have hdF : ∀ t : ℝ, HasDerivAt F (Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)) t := fun t => by
    have hlin : HasDerivAt (fun u : ℝ => ω * u) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hexp : HasDerivAt (fun u : ℝ => Complex.exp (((ω * u : ℝ) : ℂ) * Complex.I))
        (Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) * ((ω : ℂ) * Complex.I)) t := by
      simpa using ((hlin.ofReal_comp).mul_const Complex.I).cexp
    convert hexp.div_const ((ω : ℂ) * Complex.I) using 1
    exact (mul_div_cancel_right₀ _ hωC).symm
  have hint : Continuous (fun t : ℝ => Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  have hftc : ∫ t in T..(2 * T), Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) =
      F (2 * T) - F T :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdF t)
      (hint.intervalIntegrable T (2 * T))
  have hF_norm : ∀ t : ℝ, ‖F t‖ = 1 / |ω| := fun t => by
    dsimp [F]
    rw [norm_div, Complex.norm_exp_ofReal_mul_I, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one]
  rw [hftc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (1 / T) * ‖F (2 * T) - F T‖
      ≤ (1 / T) * (‖F (2 * T)‖ + ‖F T‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ = (1 / T) * (1 / |ω| + 1 / |ω|) := by rw [hF_norm (2 * T), hF_norm T]
    _ = 2 / (|ω| * T) := by field_simp [abs_ne_zero.mpr hω, hT.ne']; ring

theorem dyadic_zero_frequency_average {T : ℝ} (hT : 0 < T) :
    ((1 / T : ℝ) : ℂ) * ∫ t in T..(2 * T), Complex.exp (((0 * t : ℝ) : ℂ) * Complex.I) = 1 := by
  simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, intervalIntegral.integral_const,
    Complex.real_smul, mul_one]
  have hsub : (2 * T - T : ℝ) = T := by ring
  rw [hsub]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hT.ne']

/-- If a `1`-periodic continuous real phase `Θ` is constant (`∀ x, Θ x = Θ 0`), every positive
harmonic sine integral `∫_0^1 Θ(x) sin(2 π k x) dx` (`k ≥ 1`) vanishes identically. -/
theorem sine_integral_zero_of_const {Θ : ℝ → ℝ} (hconst : ∀ x : ℝ, Θ x = Θ 0)
    (k : ℕ) (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..1, Θ x * Real.sin (2 * Real.pi * (k : ℝ) * x) = 0 := by
  have hkR : (2 * Real.pi * (k : ℝ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Nat.cast_ne_zero.mpr hk)
  let G : ℝ → ℝ := fun x => -Real.cos (2 * Real.pi * (k : ℝ) * x) / (2 * Real.pi * (k : ℝ))
  have hdG : ∀ x : ℝ, HasDerivAt G (Real.sin (2 * Real.pi * (k : ℝ) * x)) x := fun x => by
    have hlin := (hasDerivAt_id x).const_mul (2 * Real.pi * (k : ℝ))
    rw [mul_one] at hlin
    have hcos := ((Real.hasDerivAt_cos (2 * Real.pi * (k : ℝ) * x)).comp x hlin).neg
    have hsimp : -(-Real.sin (2 * Real.pi * (k : ℝ) * x) * (2 * Real.pi * (k : ℝ))) =
        Real.sin (2 * Real.pi * (k : ℝ) * x) * (2 * Real.pi * (k : ℝ)) := by ring
    rw [hsimp] at hcos
    have hG := hcos.div_const (2 * Real.pi * (k : ℝ))
    rw [mul_div_cancel_right₀ _ hkR] at hG
    exact hG
  have hsin_cont : Continuous (fun x : ℝ => Real.sin (2 * Real.pi * (k : ℝ) * x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hsin_int : ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * (k : ℝ) * x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdG x)
      (hsin_cont.intervalIntegrable 0 1)]
    dsimp [G]
    have hcos1 : Real.cos (2 * Real.pi * (k : ℝ) * 1) = 1 := by
      rw [mul_one, show 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) by ring]
      exact Real.cos_nat_mul_two_pi k
    have hcos0 : Real.cos (2 * Real.pi * (k : ℝ) * 0) = 1 := by simp
    rw [hcos1, hcos0, sub_self]
  simp_rw [hconst]
  rw [intervalIntegral.integral_const_mul, hsin_int, mul_zero]
/-- **Global Boundary-Phase Good-Prime Elimination Theorem**:
Let `p0 : Nat.Primes` be a good prime with `1`-periodic smooth real phase `Θ : ℝ → ℝ` (having
derivatives `Θ'` and continuous `Θ''`), let `c ∈ ℂ` have `‖c‖ = 1`, and let `b ∈ ℝ` be **any**
real number (requiring no conductor-support assumption).
Suppose that for every `ε > 0` there exist a finite prime set `S'` (`p0 ∉ S'`), a finite
auxiliary prime-frequency sum indexed by `R : Finset ℕ` with `S'`-distinct exponent vectors
`m : ℕ → Nat.Primes → ℤ` and bounded coefficients `‖d r‖ ≤ 1`, a finite Fourier window
`BF : Finset ℤ`, and `T0 > 0` such that for all `T ≥ T0`, the dyadic `[T, 2T]` `L¹` distance
between `c exp(i b t)` and the product expansion is at most `ε`.
Then `Θ` is identically constant (`∀ x, Θ x = Θ 0`), and every positive harmonic sine integral
`∫_0^1 Θ(x) sin(2 π k x) dx` (`k ≥ 1`) vanishes. -/
theorem boundary_phase_good_prime_elimination (p0 : Nat.Primes)
    (Θ Θ' Θ'' : ℝ → ℝ) (hper : Function.Periodic Θ 1)
    (hd1 : ∀ x : ℝ, HasDerivAt Θ (Θ' x) x) (hd2 : ∀ x : ℝ, HasDerivAt Θ' (Θ'' x) x)
    (hcont2 : Continuous Θ'') (c : ℂ) (hc : ‖c‖ = 1) (b : ℝ)
    (hphase :
      let hcont : Continuous Θ := continuous_iff_continuousAt.mpr fun x => (hd1 x).continuousAt
      let f := expPhaseMap Θ hper hcont
      ∀ ε : ℝ, 0 < ε →
        ∃ (S' : Finset Nat.Primes) (_ : p0 ∉ S') (R : Finset ℕ)
          (m : ℕ → Nat.Primes → ℤ)
          (_ : ∀ r1 ∈ R, ∀ r2 ∈ R, (∀ q ∈ S', m r1 q = m r2 q) → r1 = r2)
          (d : ℕ → ℂ) (_ : ∀ r ∈ R, ‖d r‖ ≤ 1)
          (BF : Finset ℤ) (T0 : ℝ) (_ : 0 < T0),
          ∀ T : ℝ, T0 ≤ T →
            (1 / T) * ∫ t in T..(2 * T),
              ‖c * Complex.exp (((b * t : ℝ) : ℂ) * Complex.I) -
                ∑ p ∈ BF ×ˢ R,
                  fourierCoeff f p.1 * d p.2 *
                    Complex.exp (((((p.1 : ℝ) * Real.log (p0.val : ℝ) +
                      ∑ q ∈ S', (m p.2 q : ℝ) * Real.log (q.val : ℝ)) * t : ℝ) : ℂ) *
                        Complex.I)‖ ≤ ε) :
    (∀ x : ℝ, Θ x = Θ 0) ∧
      ∀ k : ℕ, k ≠ 0 → ∫ x in (0 : ℝ)..1, Θ x * Real.sin (2 * Real.pi * (k : ℝ) * x) = 0 := by
  classical
  have hconst : ∀ x : ℝ, Θ x = Θ 0 := by
    by_contra hnot_all
    simp only [not_forall] at hnot_all
    let hcont : Continuous Θ := continuous_iff_continuousAt.mpr fun x => (hd1 x).continuousAt
    let f := expPhaseMap Θ hper hcont
    obtain ⟨q, hq_nn, hq_lt1, hq_bound⟩ :=
      periodic_exp_phase_uniform_contraction Θ Θ' Θ'' hper hd1 hd2 hcont2 hnot_all
    let ε : ℝ := (1 - q) / 3
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨S', hp0, R, m, hdistinct, d, hd_le, BF, T0, hT0_pos, happrox⟩ := hphase ε hε_pos
    let ω : ℤ × ℕ → ℝ := fun p =>
      (p.1 : ℝ) * Real.log (p0.val : ℝ) +
        (∑ q ∈ S', (m p.2 q : ℝ) * Real.log (q.val : ℝ)) - b
    let S_zero : Finset (ℤ × ℕ) := (BF ×ˢ R).filter (fun p => ω p = 0)
    let S_osc : Finset (ℤ × ℕ) := (BF ×ˢ R).filter (fun p => ¬ ω p = 0)
    have hcard_zero : S_zero.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p1 hp1 p2 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      have hp1_mem := Finset.mem_product.mp (Finset.mem_filter.mp hp1).1
      have hp2_mem := Finset.mem_product.mp (Finset.mem_filter.mp hp2).1
      have heq1 : (p1.1 : ℝ) * Real.log (p0.val : ℝ) +
          ∑ q ∈ S', (m p1.2 q : ℝ) * Real.log (q.val : ℝ) = b := by
        dsimp [ω] at h1; linarith
      have heq2 : (p2.1 : ℝ) * Real.log (p0.val : ℝ) +
          ∑ q ∈ S', (m p2.2 q : ℝ) * Real.log (q.val : ℝ) = b := by
        dsimp [ω] at h2; linarith
      obtain ⟨hn_eq, hm_eq⟩ :=
        primeLog_frequency_at_most_one_match p0 S' hp0 b heq1 heq2
      exact Prod.ext hn_eq (hdistinct p1.2 hp1_mem.2 p2.2 hp2_mem.2 hm_eq)
    let B_osc : ℝ := ∑ p ∈ S_osc, 2 / |ω p|
    have hB_osc_nn : 0 ≤ B_osc :=
      Finset.sum_nonneg fun p _ => div_nonneg zero_le_two (abs_nonneg _)
    let T : ℝ := max T0 ((B_osc + 1) / ε)
    have hT_ge_T0 : T0 ≤ T := le_max_left _ _
    have hT_pos : 0 < T := lt_of_lt_of_le hT0_pos hT_ge_T0
    have hT_osc : B_osc / T ≤ ε := by
      have hge : (B_osc + 1) / ε ≤ T := le_max_right _ _
      rw [div_le_iff₀ hT_pos]
      have hmul : B_osc + 1 ≤ ε * T := by
        have := (div_le_iff₀ hε_pos).mp hge
        linarith
      linarith
    have herr := happrox T hT_ge_T0
    let term : ℤ × ℕ → ℝ → ℂ := fun p t =>
      fourierCoeff f p.1 * d p.2 * Complex.exp (((ω p * t : ℝ) : ℂ) * Complex.I)
    have hterm_cont : ∀ p : ℤ × ℕ, Continuous (term p) := fun p =>
      continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const))
    have hshift_norm : ∀ t : ℝ,
        ‖c - ∑ p ∈ BF ×ˢ R, term p t‖ =
          ‖c * Complex.exp (((b * t : ℝ) : ℂ) * Complex.I) -
            ∑ p ∈ BF ×ˢ R,
              fourierCoeff f p.1 * d p.2 *
                Complex.exp (((((p.1 : ℝ) * Real.log (p0.val : ℝ) +
                  ∑ q ∈ S', (m p.2 q : ℝ) * Real.log (q.val : ℝ)) * t : ℝ) : ℂ) *
                    Complex.I)‖ := fun t => by
      have hexp_norm : ‖Complex.exp (((b * t : ℝ) : ℂ) * Complex.I)‖ = 1 :=
        Complex.norm_exp_ofReal_mul_I (b * t)
      calc ‖c - ∑ p ∈ BF ×ˢ R, term p t‖
          = ‖c - ∑ p ∈ BF ×ˢ R, term p t‖ * 1 := (mul_one _).symm
        _ = ‖c - ∑ p ∈ BF ×ˢ R, term p t‖ *
              ‖Complex.exp (((b * t : ℝ) : ℂ) * Complex.I)‖ := by rw [hexp_norm]
        _ = ‖(c - ∑ p ∈ BF ×ˢ R, term p t) *
              Complex.exp (((b * t : ℝ) : ℂ) * Complex.I)‖ := (norm_mul _ _).symm
        _ = ‖c * Complex.exp (((b * t : ℝ) : ℂ) * Complex.I) -
              ∑ p ∈ BF ×ˢ R,
                fourierCoeff f p.1 * d p.2 *
                  Complex.exp (((((p.1 : ℝ) * Real.log (p0.val : ℝ) +
                    ∑ q ∈ S', (m p.2 q : ℝ) * Real.log (q.val : ℝ)) * t : ℝ) : ℂ) *
                      Complex.I)‖ := by
            congr 1
            rw [sub_mul, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun p _ => ?_
            dsimp [term, ω]
            rw [mul_assoc, ← Complex.exp_add]
            congr 2
            push_cast
            ring
    have hdiff_bound :
        ‖c - ((1 / T : ℝ) : ℂ) * ∫ t in T..(2 * T), ∑ p ∈ BF ×ˢ R, term p t‖ ≤ ε := by
      have hc_avg : c = ((1 / T : ℝ) : ℂ) * ∫ _ in T..(2 * T), c := by
        simp only [intervalIntegral.integral_const, Complex.real_smul]
        have hsub : (2 * T - T : ℝ) = T := by ring
        rw [hsub]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hT_pos.ne']
      have hcomb :
          c - ((1 / T : ℝ) : ℂ) * ∫ t in T..(2 * T), ∑ p ∈ BF ×ˢ R, term p t =
            ((1 / T : ℝ) : ℂ) *
              ∫ t in T..(2 * T), (c - ∑ p ∈ BF ×ˢ R, term p t) := by
        nth_rw 1 [hc_avg]
        rw [← mul_sub, ← intervalIntegral.integral_sub intervalIntegrable_const
          ((continuous_finsetSum _ fun p _ => hterm_cont p).intervalIntegrable T (2 * T))]
      rw [hcomb, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc (1 / T) * ‖∫ t in T..(2 * T), (c - ∑ p ∈ BF ×ˢ R, term p t)‖
          ≤ (1 / T) * ∫ t in T..(2 * T), ‖c - ∑ p ∈ BF ×ˢ R, term p t‖ :=
            mul_le_mul_of_nonneg_left
              (intervalIntegral.norm_integral_le_integral_norm (by linarith)) (by positivity)
        _ = (1 / T) * ∫ t in T..(2 * T),
              ‖c * Complex.exp (((b * t : ℝ) : ℂ) * Complex.I) -
                ∑ p ∈ BF ×ˢ R,
                  fourierCoeff f p.1 * d p.2 *
                    Complex.exp (((((p.1 : ℝ) * Real.log (p0.val : ℝ) +
                      ∑ q ∈ S', (m p.2 q : ℝ) * Real.log (q.val : ℝ)) * t : ℝ) : ℂ) *
                        Complex.I)‖ := by
            congr 1
            exact intervalIntegral.integral_congr fun t _ => hshift_norm t
        _ ≤ ε := herr
    have hsum_int :
        ((1 / T : ℝ) : ℂ) * (∫ t in T..(2 * T), ∑ p ∈ BF ×ˢ R, term p t) =
          (∑ p ∈ S_zero, ((1 / T : ℝ) : ℂ) * ∫ t in T..(2 * T), term p t) +
            (∑ p ∈ S_osc, ((1 / T : ℝ) : ℂ) * ∫ t in T..(2 * T), term p t) := by
      rw [intervalIntegral.integral_finsetSum (fun p _ => (hterm_cont p).intervalIntegrable T (2 * T)),
        Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (BF ×ˢ R) (fun p => ω p = 0)]
    have hzero_bound :
        ‖∑ p ∈ S_zero, ((1 / T : ℝ) : ℂ) * ∫ t in T..(2 * T), term p t‖ ≤ q := by
      calc ‖∑ p ∈ S_zero, ((1 / T : ℝ) : ℂ) * ∫ t in T..(2 * T), term p t‖
          ≤ ∑ p ∈ S_zero, ‖((1 / T : ℝ) : ℂ) * ∫ t in T..(2 * T), term p t‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _ ∈ S_zero, q := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hω0 : ω p = 0 := (Finset.mem_filter.mp hp).2
            have hr_mem : p.2 ∈ R := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
            have hterm0 : ((1 / T : ℝ) : ℂ) * (∫ t in T..(2 * T), term p t) =
                fourierCoeff f p.1 * d p.2 := by
              dsimp [term]
              rw [hω0, intervalIntegral.integral_const_mul, ← mul_assoc,
                mul_comm ((1 / T : ℝ) : ℂ) (fourierCoeff f p.1 * d p.2), mul_assoc,
                dyadic_zero_frequency_average hT_pos, mul_one]
            rw [hterm0, norm_mul]
            calc ‖fourierCoeff f p.1‖ * ‖d p.2‖
                ≤ q * 1 := mul_le_mul (hq_bound p.1) (hd_le p.2 hr_mem) (norm_nonneg _) hq_nn
              _ = q := mul_one q
        _ = (S_zero.card : ℝ) * q := by simp
        _ ≤ 1 * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_zero) hq_nn
        _ = q := one_mul q
    have hosc_bound :
        ‖∑ p ∈ S_osc, ((1 / T : ℝ) : ℂ) * ∫ t in T..(2 * T), term p t‖ ≤ ε := by
      calc ‖∑ p ∈ S_osc, ((1 / T : ℝ) : ℂ) * ∫ t in T..(2 * T), term p t‖
          ≤ ∑ p ∈ S_osc, ‖((1 / T : ℝ) : ℂ) * ∫ t in T..(2 * T), term p t‖ :=
            norm_sum_le _ _
        _ ≤ ∑ p ∈ S_osc, (2 / |ω p|) / T := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hω_ne : ω p ≠ 0 := (Finset.mem_filter.mp hp).2
            have hr_mem : p.2 ∈ R := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
            have hpull : ((1 / T : ℝ) : ℂ) * (∫ t in T..(2 * T), term p t) =
                (fourierCoeff f p.1 * d p.2) *
                  (((1 / T : ℝ) : ℂ) *
                    ∫ t in T..(2 * T), Complex.exp (((ω p * t : ℝ) : ℂ) * Complex.I)) := by
              dsimp [term]
              rw [intervalIntegral.integral_const_mul]
              ring
            rw [hpull, norm_mul]
            have hcoef1 : ‖fourierCoeff f p.1 * d p.2‖ ≤ 1 := by
              rw [norm_mul]
              calc ‖fourierCoeff f p.1‖ * ‖d p.2‖
                  ≤ 1 * 1 := mul_le_mul
                      (fourierCoeff_expPhaseMap_norm_le_one Θ hper hcont p.1)
                      (hd_le p.2 hr_mem) (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            calc ‖fourierCoeff f p.1 * d p.2‖ *
                  ‖((1 / T : ℝ) : ℂ) *
                    ∫ t in T..(2 * T), Complex.exp (((ω p * t : ℝ) : ℂ) * Complex.I)‖
                ≤ 1 * (2 / (|ω p| * T)) :=
                  mul_le_mul hcoef1 (dyadic_oscillatory_integral_bound hω_ne hT_pos)
                    (norm_nonneg _) zero_le_one
              _ = (2 / |ω p|) / T := by rw [one_mul, div_div]
        _ = B_osc / T := by rw [← Finset.sum_div]
        _ ≤ ε := hT_osc
    have htri : ‖c‖ ≤ ε + q + ε := by
      let I_tot : ℂ := ((1 / T : ℝ) : ℂ) * ∫ t in T..(2 * T), ∑ p ∈ BF ×ˢ R, term p t
      have hc_decomp : c = (c - I_tot) + I_tot := by ring
      rw [hc_decomp]
      calc ‖(c - I_tot) + I_tot‖
          ≤ ‖c - I_tot‖ + ‖I_tot‖ := norm_add_le _ _
        _ ≤ ε + (q + ε) := by
            refine add_le_add hdiff_bound ?_
            dsimp [I_tot]
            rw [hsum_int]
            exact le_trans (norm_add_le _ _) (add_le_add hzero_bound hosc_bound)
        _ = ε + q + ε := by ring
    rw [hc] at htri
    dsimp [ε] at htri
    linarith
  exact ⟨hconst, fun k hk => sine_integral_zero_of_const hconst k hk⟩

end GoodPrimeElimination

end

end TruthMines.NonNormalPrimeAutomorphicInduction
