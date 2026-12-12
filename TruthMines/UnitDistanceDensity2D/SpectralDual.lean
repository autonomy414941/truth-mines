import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TruthMines.UnitDistanceDensity2D.PlanarIsometry

/-!
# 2-Torus Parseval Autocorrelation and the Ambrus–Boolean-Cut Spectral Dual Reduction

For a compact unit-distance-avoiding set `K ⊆ centeredSquare L` (`L > 0`) embedded into
`S = scaledTorusSet L K ⊆ UnitAddTorus (Fin 2)` with density `δ = (volume K).toReal / (L + 2)²`:

1. Parseval's inner-product identity (`UnitAddTorus.hasSum_prod_mFourierCoeff`) on `𝕋²` gives
   `∫ u, 1_S(u) * 1_S(u + torusProj ((L + 2)⁻¹ • h)) = ∑' n : Fin 2 → ℤ, ‖f̂(n)‖² cos ⟨ξ(n), h⟩`,
   where `ξ(n) = (2π / (L + 2)) • n ∈ ℝ²` and `∑' n, ‖f̂(n)‖² = δ`.
2. Averaging over `(σ, θ) ∈ Bool × [0, 2π]` via `rotational_average_cos_inner_eq_besselJ_zero`
   gives the exact 2D `O(2) ⋉ 𝕋²` pair expectation
   `o2PairExpectation S ((L + 2)⁻¹) p q = ∑' n : Fin 2 → ℤ, ‖f̂(n)‖² * besselJ 0 (‖q - p‖ * ‖ξ(n)‖)`,
   and at unit distance (`‖h‖ = 1`) yields the unit-distance Fourier constraint
   `∑' n : Fin 2 → ℤ, ‖f̂(n)‖² * besselJ 0 ‖ξ(n)‖ = 0`.
3. Combining any finite planar point configuration `X : Fin N → Space2`, linear weights `lam`,
   off-unit pair weights `u`, congruent subset relations `congs` (whose expectations vanish by
   `o2TorusExpectation_congruent_eq`), unit multiplier `psi0`, and external integer Boolean quadric
   cuts `S_b (S_b - 1) ≥ 0` (`cuts`) proves the non-weakening spectral dual reduction
   `upperSquareDensity_le_of_ambrusBooleanCert` and
   `unitDistanceSupremeDensity_le_of_ambrusBooleanCert`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity2D

noncomputable section

open scoped ComplexConjugate ENNReal
open MeasureTheory Set Filter Topology

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- First standard basis vector `e₀ = (1, 0)` in `ℝ²`. -/
def e0 : Space2 := mk2 1 0

theorem norm_e0 : ‖e0‖ = 1 := by
  have hsq : ‖e0‖ ^ 2 = 1 := by
    rw [norm_sq_eq_two]
    norm_num [e0]
  nlinarith [norm_nonneg e0]

/-- Spatial frequency vector `ξ(L, n) = (2π / (L + 2)) * (n₀, n₁) ∈ ℝ²` associated to the 2-torus
Fourier mode `n : Fin 2 → ℤ` at period `L + 2`. -/
def freqVec (L : ℝ) (n : Fin 2 → ℤ) : Space2 :=
  WithLp.toLp 2 (fun i : Fin 2 => (2 * Real.pi / (L + 2)) * (n i : ℝ))

theorem re_mFourier_torusProj_scaled (L : ℝ) (n : Fin 2 → ℤ) (h : Space2) :
    (UnitAddTorus.mFourier n (torusProj ((L + 2)⁻¹ • h))).re =
      Real.cos (inner ℝ (freqVec L n) h) := by
  have hm :
      UnitAddTorus.mFourier n (torusProj ((L + 2)⁻¹ • h)) =
        Complex.exp (↑(inner ℝ (freqVec L n) h) * Complex.I) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusProj_apply,
      PiLp.smul_apply, smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one,
      Fin.prod_univ_two, ← Complex.exp_add]
    rw [inner_eq_two]
    dsimp only [freqVec]
    congr 1
    push_cast
    ring
  rw [hm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

theorem mFourierCoeff_translate (f : UnitAddTorus (Fin 2) → ℂ)
    (w : UnitAddTorus (Fin 2)) (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun u => f (u + w)) n =
      UnitAddTorus.mFourier n w * UnitAddTorus.mFourierCoeff f n := by
  unfold UnitAddTorus.mFourierCoeff
  have hmp := measurePreserving_torus_add_right w
  have hemb : MeasurableEmbedding (fun u : UnitAddTorus (Fin 2) => u + w) :=
    (Homeomorph.addRight w).measurableEmbedding
  have hcomp := hmp.integral_comp hemb (fun v : UnitAddTorus (Fin 2) =>
    UnitAddTorus.mFourier (-n) (v - w) • f v)
  simp only [add_sub_cancel_right] at hcomp
  rw [hcomp]
  have hchar : ∀ v : UnitAddTorus (Fin 2),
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

/-- **2-Torus Parseval Autocorrelation Formula**:
For any measurable set `S ⊆ UnitAddTorus (Fin 2)` and vector `h ∈ ℝ²`,
`∫ u, 1_S(u) * 1_S(u + torusProj ((L + 2)⁻¹ • h)) = ∑' n, ‖f̂(n)‖² * cos ⟨freqVec L n, h⟩`. -/
theorem torus_autocorrelation_hasSum (L : ℝ) {S : Set (UnitAddTorus (Fin 2))}
    (hS : MeasurableSet S) (h : Space2) :
    HasSum
      (fun n : Fin 2 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
          Real.cos (inner ℝ (freqVec L n) h))
      (∫ u : UnitAddTorus (Fin 2),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • h))) := by
  let w : UnitAddTorus (Fin 2) := torusProj ((L + 2)⁻¹ • h)
  let fC : UnitAddTorus (Fin 2) → ℂ := S.indicator (fun _ => (1 : ℂ))
  let gC : UnitAddTorus (Fin 2) → ℂ := fun u => fC (u + w)
  have hf_mem : MemLp fC 2 (volume : Measure (UnitAddTorus (Fin 2))) :=
    memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top volume S))
  have hg_mem : MemLp gC 2 (volume : Measure (UnitAddTorus (Fin 2))) := by
    have hSw : MeasurableSet ((fun u => u + w) ⁻¹' S) :=
      hS.preimage (continuous_id.add continuous_const).measurable
    have hEq : gC = ((fun u => u + w) ⁻¹' S).indicator (fun _ => (1 : ℂ)) := rfl
    rw [hEq]
    exact memLp_indicator_const 2 hSw.nullMeasurableSet (1 : ℂ)
      (Or.inr (measure_ne_top volume _))
  let fL2 := hf_mem.toLp fC
  let gL2 := hg_mem.toLp gC
  have hcf : ∀ n, UnitAddTorus.mFourierCoeff (⇑fL2) n = UnitAddTorus.mFourierCoeff fC n := by
    intro n
    unfold UnitAddTorus.mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hf_mem.coeFn_toLp] with u hu
    rw [hu]
  have hcg : ∀ n, UnitAddTorus.mFourierCoeff (⇑gL2) n = UnitAddTorus.mFourierCoeff gC n := by
    intro n
    unfold UnitAddTorus.mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hg_mem.coeFn_toLp] with u hu
    rw [hu]
  have hparseval := RCLike.hasSum_re ℂ (UnitAddTorus.hasSum_prod_mFourierCoeff fL2 gL2)
  have hint_int : Integrable (fun u : UnitAddTorus (Fin 2) => conj (fL2 u) * gL2 u) volume := by
    simpa only [RCLike.inner_apply, mul_comm] using
      (L2.integrable_inner fL2 gL2 : Integrable (fun u => inner ℂ (fL2 u) (gL2 u)) volume)
  rw [← integral_re hint_int] at hparseval
  have hterm : ∀ n : Fin 2 → ℤ,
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
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [re_mFourier_torusProj_scaled L n h]
  have hint_eq :
      (∫ u : UnitAddTorus (Fin 2), RCLike.re (conj (fL2 u) * gL2 u)) =
        ∫ u : UnitAddTorus (Fin 2),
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

theorem hasSum_sq_mFourierCoeff_indicator {S : Set (UnitAddTorus (Fin 2))} (hS : MeasurableSet S) :
    HasSum
      (fun n : Fin 2 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2)
      (∫ u : UnitAddTorus (Fin 2), S.indicator (fun _ => (1 : ℝ)) u) := by
  let fC : UnitAddTorus (Fin 2) → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hf_mem : MemLp fC 2 (volume : Measure (UnitAddTorus (Fin 2))) :=
    memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top volume S))
  let fL2 := hf_mem.toLp fC
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff fL2
  have hcf : ∀ n, ‖UnitAddTorus.mFourierCoeff (⇑fL2) n‖ ^ 2 =
      ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 := by
    intro n
    congr 2
    unfold UnitAddTorus.mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hf_mem.coeFn_toLp] with u hu
    rw [hu]
  have hint : (∫ u : UnitAddTorus (Fin 2), ‖fL2 u‖ ^ 2) =
      ∫ u : UnitAddTorus (Fin 2), S.indicator (fun _ => (1 : ℝ)) u := by
    refine integral_congr_ae ?_
    filter_upwards [hf_mem.coeFn_toLp] with u hu
    rw [hu]
    dsimp only [fC]
    by_cases hm : u ∈ S <;> simp [hm]
  rw [hint] at hparseval
  exact hparseval.congr_fun fun n => (hcf n).symm

theorem continuous_orthoMap_angle (σ : Bool) (h : Space2) :
    Continuous (fun θ : ℝ => orthoMap σ θ h) := by
  unfold orthoMap
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> dsimp <;> fun_prop

/-- **2D Isotropic `S¹ × 𝕋²` Correlation Formula**:
For either reflection branch `σ : Bool` and any displacement `h ∈ ℝ²`, averaging the 2-torus
autocorrelation over `θ ∈ [0, 2π]` yields `∑' n, ‖f̂(n)‖² * J₀(‖h‖ * ‖freqVec L n‖)`. -/
theorem isotropic_correlation_branch_eq_tsum (L : ℝ) {S : Set (UnitAddTorus (Fin 2))}
    (hS : MeasurableSet S) (σ : Bool) (h : Space2) :
    (1 / (2 * Real.pi)) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ u : UnitAddTorus (Fin 2),
            S.indicator (fun _ => (1 : ℝ)) u *
              S.indicator (fun _ => (1 : ℝ))
                (u + torusProj ((L + 2)⁻¹ • orthoMap σ θ h))) =
      ∑' n : Fin 2 → ℤ,
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
          besselJ 0 (‖h‖ * ‖freqVec L n‖) := by
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let fC : UnitAddTorus (Fin 2) → ℂ := S.indicator (fun _ => (1 : ℂ))
  let w_n : (Fin 2 → ℤ) → ℝ := fun n => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2
  have hw_sum : Summable w_n := (hasSum_sq_mFourierCoeff_indicator hS).summable
  let F : (Fin 2 → ℤ) → ℝ → ℝ := fun n θ =>
    w_n n * Real.cos (inner ℝ (freqVec L n) (orthoMap σ θ h))
  let g : ℝ → ℝ := fun θ =>
    ∫ u : UnitAddTorus (Fin 2),
      S.indicator (fun _ => (1 : ℝ)) u *
        S.indicator (fun _ => (1 : ℝ))
          (u + torusProj ((L + 2)⁻¹ • orthoMap σ θ h))
  let I : Set ℝ := Set.Ioc 0 (2 * Real.pi)
  let μI : Measure ℝ := volume.restrict I
  have hμI_fin : IsFiniteMeasure μI := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top⟩
  have hF_meas : ∀ n : Fin 2 → ℤ, AEStronglyMeasurable (F n) μI := by
    intro n
    have hc : Continuous (F n) :=
      continuous_const.mul
        (Real.continuous_cos.comp
          (continuous_const.inner (continuous_orthoMap_angle σ h)))
    exact hc.aestronglyMeasurable
  have h_bound : ∀ n : Fin 2 → ℤ, ∀ᵐ θ ∂μI, ‖F n θ‖ ≤ w_n n := by
    intro n
    refine Filter.Eventually.of_forall fun θ => ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
  have bound_summable : ∀ᵐ _ ∂μI, Summable w_n := Filter.Eventually.of_forall fun _ => hw_sum
  have bound_integrable : Integrable (fun _ : ℝ => ∑' n, w_n n) μI := integrable_const _
  have h_lim : ∀ᵐ θ ∂μI, HasSum (fun n => F n θ) (g θ) :=
    Filter.Eventually.of_forall fun θ => torus_autocorrelation_hasSum L hS (orthoMap σ θ h)
  have hhasSum :=
    MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun n _ => w_n n) hF_meas h_bound bound_summable bound_integrable h_lim
  change (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) = _
  rw [intervalIntegral.integral_of_le h2pi_nn]
  change (1 / (2 * Real.pi)) * (∫ θ, g θ ∂μI) = _
  rw [← hhasSum.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  dsimp only [F, μI, I]
  rw [← intervalIntegral.integral_of_le h2pi_nn, intervalIntegral.integral_const_mul]
  have hrot := rotational_average_cos_inner_eq_besselJ_zero (freqVec L n) h σ
  calc (1 / (2 * Real.pi)) *
        (w_n n * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (inner ℝ (freqVec L n) (orthoMap σ θ h)))
    _ = w_n n * ((1 / (2 * Real.pi)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (inner ℝ (freqVec L n) (orthoMap σ θ h))) := by
        ring
    _ = w_n n * besselJ 0 (‖h‖ * ‖freqVec L n‖) := by
        rw [hrot, mul_comm ‖h‖ ‖freqVec L n‖]

/-- Two-point shifted `O(2) ⋉ 𝕋²` expectation equals the Bessel `J₀` spectral sum at separation
`‖q - p‖`. -/
theorem o2_pair_expectation_eq_tsum (L : ℝ) {S : Set (UnitAddTorus (Fin 2))}
    (hS : MeasurableSet S) (σ : Bool) (p q : Space2) :
    (1 / (2 * Real.pi)) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ u : UnitAddTorus (Fin 2),
            S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • orthoMap σ θ p)) *
              S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • orthoMap σ θ q))) =
      ∑' n : Fin 2 → ℤ,
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
          besselJ 0 (‖q - p‖ * ‖freqVec L n‖) := by
  have hshift : ∀ θ : ℝ,
      (∫ u : UnitAddTorus (Fin 2),
        S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • orthoMap σ θ p)) *
          S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • orthoMap σ θ q))) =
      (∫ w : UnitAddTorus (Fin 2),
        S.indicator (fun _ => (1 : ℝ)) w *
          S.indicator (fun _ => (1 : ℝ))
            (w + torusProj ((L + 2)⁻¹ • orthoMap σ θ (q - p)))) := by
    intro θ
    let sh : UnitAddTorus (Fin 2) := torusProj ((L + 2)⁻¹ • orthoMap σ θ p)
    let g : UnitAddTorus (Fin 2) → ℝ := fun w =>
      S.indicator (fun _ => (1 : ℝ)) w *
        S.indicator (fun _ => (1 : ℝ))
          (w + torusProj ((L + 2)⁻¹ • orthoMap σ θ (q - p)))
    have hrew :
        (fun u : UnitAddTorus (Fin 2) =>
          S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • orthoMap σ θ p)) *
            S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • orthoMap σ θ q))) =
        fun u => g (u + sh) := by
      ext u
      dsimp only [g, sh]
      rw [orthoMap_sub, smul_sub, torusProj_sub]
      congr 2
      abel
    rw [hrew]
    exact (measurePreserving_torus_add_right sh).integral_comp
      (Homeomorph.addRight sh).measurableEmbedding g
  simp_rw [hshift]
  exact isotropic_correlation_branch_eq_tsum L hS σ (q - p)

/-- One-point shifted `𝕋²` expectation equals the Haar measure of `S`. -/
theorem torus_single_shift_integral_eq {S : Set (UnitAddTorus (Fin 2))}
    (sh : UnitAddTorus (Fin 2)) :
    (∫ u : UnitAddTorus (Fin 2), S.indicator (fun _ => (1 : ℝ)) (u + sh)) =
      ∫ u : UnitAddTorus (Fin 2), S.indicator (fun _ => (1 : ℝ)) u :=
  (measurePreserving_torus_add_right sh).integral_comp
    (Homeomorph.addRight sh).measurableEmbedding (S.indicator (fun _ => (1 : ℝ)))

theorem abs_prod_indicator_le_one {ι : Type*} (s : Finset ι) {α : Type*} (S : Set α) (g : ι → α) :
    |∏ a ∈ s, S.indicator (fun _ => (1 : ℝ)) (g a)| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    by_cases hm : g a ∈ S
    · rw [Set.indicator_of_mem hm, abs_one, one_mul]; exact ih
    · rw [Set.indicator_of_notMem hm, abs_zero, zero_mul]; norm_num

/-- Measurability and integrability of a `k`-fold shifted indicator product on `(θ, u) ∈ [0, 2π] × 𝕋²`. -/
theorem intervalIntegrable_torus_prod_indicator {S : Set (UnitAddTorus (Fin 2))}
    (hS : MeasurableSet S) (c : ℝ) (σ : Bool) {k : ℕ} (p : Fin k → Space2) :
    IntervalIntegrable
      (fun θ : ℝ =>
        ∫ u : UnitAddTorus (Fin 2),
          ∏ a : Fin k, S.indicator (fun _ => (1 : ℝ))
            (u + torusProj (c • orthoMap σ θ (p a))))
      volume 0 (2 * Real.pi) := by
  have hpi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_nn]
  let I : Set ℝ := Set.Ioc 0 (2 * Real.pi)
  let μI : Measure ℝ := volume.restrict I
  have hμI_fin : IsFiniteMeasure μI := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top⟩
  let fR : UnitAddTorus (Fin 2) → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hfR_meas : Measurable fR := measurable_const.indicator hS
  let joint : ℝ × UnitAddTorus (Fin 2) → ℝ := fun q =>
    ∏ a : Fin k, fR (q.2 + torusProj (c • orthoMap σ q.1 (p a)))
  have hjoint_meas : Measurable joint := by
    refine Finset.measurable_prod _ fun a _ => hfR_meas.comp ?_
    refine measurable_snd.add ?_
    exact (continuous_torusProj.comp
      ((continuous_const_smul c).comp
        (continuous_orthoMap_angle σ (p a)))).measurable.comp measurable_fst
  have hjoint_int : Integrable joint (μI.prod volume) := by
    refine Integrable.of_bound hjoint_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs]
    exact abs_prod_indicator_le_one Finset.univ S (fun a => q.2 + torusProj (c • orthoMap σ q.1 (p a)))
  exact hjoint_int.integral_prod_left

theorem integrable_torus_prod_indicator_u {S : Set (UnitAddTorus (Fin 2))}
    (hS : MeasurableSet S) (c : ℝ) (σ : Bool) (θ : ℝ) {k : ℕ} (p : Fin k → Space2) :
    Integrable
      (fun u : UnitAddTorus (Fin 2) =>
        ∏ a : Fin k, S.indicator (fun _ => (1 : ℝ))
          (u + torusProj (c • orthoMap σ θ (p a))))
      volume := by
  let fR : UnitAddTorus (Fin 2) → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hfR_meas : Measurable fR := measurable_const.indicator hS
  have hm : Measurable (fun u : UnitAddTorus (Fin 2) =>
      ∏ a : Fin k, fR (u + torusProj (c • orthoMap σ θ (p a)))) :=
    Finset.measurable_prod _ fun a _ =>
      hfR_meas.comp (continuous_id.add continuous_const).measurable
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs]
  exact abs_prod_indicator_le_one Finset.univ S (fun a => u + torusProj (c • orthoMap σ θ (p a)))

/-- Helper turning family `IntervalIntegrable` over a `Finset` into pointwise sum `IntervalIntegrable`. -/
theorem intervalIntegrable_finset_sum_fn {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun θ : ℝ => ∑ i ∈ s, f i θ) volume a b := by
  have h := IntervalIntegrable.sum s hf
  have hEq : (∑ i ∈ s, f i) = fun θ : ℝ => ∑ i ∈ s, f i θ := by
    ext θ; simp
  rwa [hEq] at h

/-- A congruence relation term `(I, J, weight)` on an `N`-point planar configuration. -/
structure CongruenceTerm (N : ℕ) where
  arity : ℕ
  idxI : Fin arity → Fin N
  idxJ : Fin arity → Fin N
  weight : ℝ

/-- An external integer-coefficient planar Boolean quadric cut `S_b (S_b - 1) ≥ 0`. -/
structure PlanarBooleanCut where
  arity : ℕ
  pts : Fin arity → Space2
  b : Fin arity → ℤ
  weight : ℝ
  weight_nonneg : 0 ≤ weight

/-- Radial Bessel `J₀` response `G_b(t) = ∑_i b_i(b_i - 1) + ∑_{i ≠ j} b_i b_j J₀(‖p_j - p_i‖ t)`
of a planar Boolean quadric cut. -/
def PlanarBooleanCut.response (C : PlanarBooleanCut) (t : ℝ) : ℝ :=
  (∑ i : Fin C.arity, ((C.b i : ℝ) * ((C.b i : ℝ) - 1))) +
    ∑ i : Fin C.arity, ∑ j : Fin C.arity,
      if i = j then 0 else (C.b i : ℝ) * (C.b j : ℝ) * besselJ 0 (‖C.pts j - C.pts i‖ * t)

theorem PlanarBooleanCut.abs_response_le (C : PlanarBooleanCut) (t : ℝ) :
    |C.response t| ≤
      (∑ i : Fin C.arity, |(C.b i : ℝ) * ((C.b i : ℝ) - 1)|) +
        ∑ i : Fin C.arity, ∑ j : Fin C.arity, |(C.b i : ℝ) * (C.b j : ℝ)| := by
  unfold PlanarBooleanCut.response
  refine (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, abs_zero]
    exact abs_nonneg _
  · have hite : (if i = j then (0 : ℝ) else
        (C.b i : ℝ) * (C.b j : ℝ) * besselJ 0 (‖C.pts j - C.pts i‖ * t)) =
        ((C.b i : ℝ) * (C.b j : ℝ)) * besselJ 0 (‖C.pts j - C.pts i‖ * t) := by
      simp [hij, mul_assoc]
    rw [hite, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_besselJ_le_one 0 _)

theorem int_mul_sub_one_nonneg (z : ℤ) : (0 : ℝ) ≤ (z : ℝ) * ((z : ℝ) - 1) := by
  have hz : z ≤ 0 ∨ 1 ≤ z := by omega
  rcases hz with hle | hge
  · have h1 : (z : ℝ) ≤ 0 := by exact_mod_cast hle
    have h2 : (z : ℝ) - 1 ≤ 0 := by linarith
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  · have h1 : (0 : ℝ) ≤ (z : ℝ) := by
      have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hge
      linarith
    have h2 : (0 : ℝ) ≤ (z : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hge
      linarith
    exact mul_nonneg h1 h2

/-- Pointwise `{0, 1}` expansion of `S_b (S_b - 1) ≥ 0` for `I : Fin m → ℝ` satisfying `I_i² = I_i`. -/
theorem boolean_quadric_pointwise_nonneg {m : ℕ} (b : Fin m → ℤ) (I : Fin m → ℝ)
    (hI_idem : ∀ i : Fin m, I i * I i = I i)
    (hI_int : ∃ z : ℤ, (∑ i : Fin m, (b i : ℝ) * I i) = (z : ℝ)) :
    0 ≤ (∑ i : Fin m, ((b i : ℝ) * ((b i : ℝ) - 1)) * I i) +
      ∑ i : Fin m, ∑ j : Fin m,
        if i = j then 0 else (b i : ℝ) * (b j : ℝ) * (I i * I j) := by
  rcases hI_int with ⟨z, hz⟩
  have hId :
      (∑ i : Fin m, (b i : ℝ) * I i) * ((∑ j : Fin m, (b j : ℝ) * I j) - 1) =
        (∑ i : Fin m, ((b i : ℝ) * ((b i : ℝ) - 1)) * I i) +
          ∑ i : Fin m, ∑ j : Fin m,
            if i = j then 0 else (b i : ℝ) * (b j : ℝ) * (I i * I j) := by
    have hmul :
        (∑ i : Fin m, (b i : ℝ) * I i) * (∑ j : Fin m, (b j : ℝ) * I j) =
          (∑ i : Fin m, (b i : ℝ) ^ 2 * I i) +
            ∑ i : Fin m, ∑ j : Fin m,
              if i = j then 0 else (b i : ℝ) * (b j : ℝ) * (I i * I j) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hsplit : ∀ i : Fin m,
          (∑ j : Fin m, ((b i : ℝ) * I i) * ((b j : ℝ) * I j)) =
            (b i : ℝ) ^ 2 * I i +
              ∑ j : Fin m, if i = j then 0 else (b i : ℝ) * (b j : ℝ) * (I i * I j) := by
        intro i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hdiag : ((b i : ℝ) * I i) * ((b i : ℝ) * I i) = (b i : ℝ) ^ 2 * I i := by
          calc ((b i : ℝ) * I i) * ((b i : ℝ) * I i)
            _ = (b i : ℝ) ^ 2 * (I i * I i) := by ring
            _ = (b i : ℝ) ^ 2 * I i := by rw [hI_idem i]
        have hoff :
            (∑ j ∈ Finset.univ.erase i, ((b i : ℝ) * I i) * ((b j : ℝ) * I j)) =
              ∑ j : Fin m, if i = j then 0 else (b i : ℝ) * (b j : ℝ) * (I i * I j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          simp only [hne, ite_false]
          ring
        rw [hdiag, hoff]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
    calc (∑ i : Fin m, (b i : ℝ) * I i) * ((∑ j : Fin m, (b j : ℝ) * I j) - 1)
      _ = (∑ i : Fin m, (b i : ℝ) * I i) * (∑ j : Fin m, (b j : ℝ) * I j) -
            ∑ i : Fin m, (b i : ℝ) * I i := by ring
      _ = ((∑ i : Fin m, (b i : ℝ) ^ 2 * I i) - ∑ i : Fin m, (b i : ℝ) * I i) +
            ∑ i : Fin m, ∑ j : Fin m,
              if i = j then 0 else (b i : ℝ) * (b j : ℝ) * (I i * I j) := by
          rw [hmul]; ring
      _ = (∑ i : Fin m, ((b i : ℝ) * ((b i : ℝ) - 1)) * I i) +
            ∑ i : Fin m, ∑ j : Fin m,
              if i = j then 0 else (b i : ℝ) * (b j : ℝ) * (I i * I j) := by
          rw [← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
  rw [← hId, hz]
  exact int_mul_sub_one_nonneg z

/-- Spectral nonnegativity `0 ≤ ∑' n, ‖f̂(n)‖² * C.response ‖freqVec L n‖` of any external planar
Boolean quadric cut `C : PlanarBooleanCut`. -/
theorem planarBooleanCut_spectral_nonneg (L : ℝ) {S : Set (UnitAddTorus (Fin 2))}
    (hS : MeasurableSet S) (C : PlanarBooleanCut) :
    0 ≤ ∑' n : Fin 2 → ℤ,
      ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
        C.response ‖freqVec L n‖ := by
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  let fR : UnitAddTorus (Fin 2) → ℝ := S.indicator (fun _ => (1 : ℝ))
  let w_n : (Fin 2 → ℤ) → ℝ := fun n =>
    ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2
  have hw_hasSum := hasSum_sq_mFourierCoeff_indicator hS
  have hw_sum : Summable w_n := hw_hasSum.summable
  have hpt : ∀ (θ : ℝ) (u : UnitAddTorus (Fin 2)),
      0 ≤ (∑ i : Fin C.arity, ((C.b i : ℝ) * ((C.b i : ℝ) - 1)) *
            fR (u + torusProj ((L + 2)⁻¹ • orthoMap false θ (C.pts i)))) +
          ∑ i : Fin C.arity, ∑ j : Fin C.arity,
            if i = j then 0 else (C.b i : ℝ) * (C.b j : ℝ) *
              (fR (u + torusProj ((L + 2)⁻¹ • orthoMap false θ (C.pts i))) *
                fR (u + torusProj ((L + 2)⁻¹ • orthoMap false θ (C.pts j)))) := by
    intro θ u
    let I : Fin C.arity → ℝ := fun i =>
      fR (u + torusProj ((L + 2)⁻¹ • orthoMap false θ (C.pts i)))
    refine boolean_quadric_pointwise_nonneg C.b I (fun i => ?_) ?_
    · dsimp only [I, fR]
      by_cases hm : u + torusProj ((L + 2)⁻¹ • orthoMap false θ (C.pts i)) ∈ S <;> simp [hm]
    · classical
      refine ⟨∑ i : Fin C.arity,
        if u + torusProj ((L + 2)⁻¹ • orthoMap false θ (C.pts i)) ∈ S then C.b i else 0, ?_⟩
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [I, fR]
      by_cases hm : u + torusProj ((L + 2)⁻¹ • orthoMap false θ (C.pts i)) ∈ S <;> simp [hm]
  have hint_u : ∀ θ : ℝ,
      0 ≤ (∑ i : Fin C.arity, ((C.b i : ℝ) * ((C.b i : ℝ) - 1))) *
            (∫ u : UnitAddTorus (Fin 2), fR u) +
          ∑ i : Fin C.arity, ∑ j : Fin C.arity,
            (if i = j then (0 : ℝ) else (C.b i : ℝ) * (C.b j : ℝ)) *
              (∫ u : UnitAddTorus (Fin 2),
                fR (u + torusProj ((L + 2)⁻¹ • orthoMap false θ (C.pts i))) *
                  fR (u + torusProj ((L + 2)⁻¹ • orthoMap false θ (C.pts j)))) := by
    intro θ
    let sh : Fin C.arity → UnitAddTorus (Fin 2) := fun i =>
      torusProj ((L + 2)⁻¹ • orthoMap false θ (C.pts i))
    have h1_int : ∀ i : Fin C.arity,
        Integrable (fun u => ((C.b i : ℝ) * ((C.b i : ℝ) - 1)) * fR (u + sh i)) volume := by
      intro i
      have h1 := integrable_torus_prod_indicator_u hS ((L + 2)⁻¹) false θ (fun _ : Fin 1 => C.pts i)
      simpa [fR, sh] using h1.const_mul ((C.b i : ℝ) * ((C.b i : ℝ) - 1))
    have h2_int : ∀ i j : Fin C.arity,
        Integrable (fun u =>
          (if i = j then (0 : ℝ) else (C.b i : ℝ) * (C.b j : ℝ)) *
            (fR (u + sh i) * fR (u + sh j))) volume := by
      intro i j
      let p2 : Fin 2 → Space2 := ![C.pts i, C.pts j]
      have h2 := integrable_torus_prod_indicator_u hS ((L + 2)⁻¹) false θ p2
      have hEq : (fun u : UnitAddTorus (Fin 2) =>
          ∏ a : Fin 2, S.indicator (fun _ => (1 : ℝ))
            (u + torusProj ((L + 2)⁻¹ • orthoMap false θ (p2 a)))) =
          fun u => fR (u + sh i) * fR (u + sh j) := by
        ext u; simp [Fin.prod_univ_two, p2, fR, sh]
      rw [hEq] at h2
      exact h2.const_mul _
    have h0_le : 0 ≤ ∫ u : UnitAddTorus (Fin 2),
        ((∑ i : Fin C.arity, ((C.b i : ℝ) * ((C.b i : ℝ) - 1)) * fR (u + sh i)) +
          ∑ i : Fin C.arity, ∑ j : Fin C.arity,
            (if i = j then (0 : ℝ) else (C.b i : ℝ) * (C.b j : ℝ)) *
              (fR (u + sh i) * fR (u + sh j))) := by
      refine integral_nonneg fun u => ?_
      have hpu := hpt θ u
      dsimp only [sh]
      convert hpu using 2
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j <;> simp [hij, mul_assoc]
    rw [integral_add (integrable_finsetSum _ fun i _ => h1_int i)
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2_int i j)] at h0_le
    rw [integral_finsetSum _ fun i _ => h1_int i] at h0_le
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2_int i j] at h0_le
    have hlin : (∑ i : Fin C.arity, ∫ u : UnitAddTorus (Fin 2),
        ((C.b i : ℝ) * ((C.b i : ℝ) - 1)) * fR (u + sh i)) =
        (∑ i : Fin C.arity, ((C.b i : ℝ) * ((C.b i : ℝ) - 1))) *
          ∫ u : UnitAddTorus (Fin 2), fR u := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, torus_single_shift_integral_eq (sh i)]
    have hquad : (∑ i : Fin C.arity, ∫ u : UnitAddTorus (Fin 2),
        ∑ j : Fin C.arity, (if i = j then (0 : ℝ) else (C.b i : ℝ) * (C.b j : ℝ)) *
          (fR (u + sh i) * fR (u + sh j))) =
        ∑ i : Fin C.arity, ∑ j : Fin C.arity,
          (if i = j then (0 : ℝ) else (C.b i : ℝ) * (C.b j : ℝ)) *
            ∫ u : UnitAddTorus (Fin 2), fR (u + sh i) * fR (u + sh j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => h2_int i j]
      refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    rwa [hlin, hquad] at h0_le
  let pairInt : Fin C.arity → Fin C.arity → ℝ → ℝ := fun i j θ =>
    ∫ u : UnitAddTorus (Fin 2),
      fR (u + torusProj ((L + 2)⁻¹ • orthoMap false θ (C.pts i))) *
        fR (u + torusProj ((L + 2)⁻¹ • orthoMap false θ (C.pts j)))
  have hpair_ii : ∀ i j : Fin C.arity, IntervalIntegrable (pairInt i j) volume 0 (2 * Real.pi) := by
    intro i j
    let p2 : Fin 2 → Space2 := ![C.pts i, C.pts j]
    have hii := intervalIntegrable_torus_prod_indicator hS ((L + 2)⁻¹) false p2
    have hEq : (fun θ : ℝ => ∫ u : UnitAddTorus (Fin 2),
        ∏ a : Fin 2, S.indicator (fun _ => (1 : ℝ))
          (u + torusProj ((L + 2)⁻¹ • orthoMap false θ (p2 a)))) =
        pairInt i j := by
      ext θ; dsimp only [pairInt, fR]; congr 1; ext u; simp [Fin.prod_univ_two, p2]
    rwa [hEq] at hii
  have hint_theta_nn :
      0 ≤ (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((∑ i : Fin C.arity, ((C.b i : ℝ) * ((C.b i : ℝ) - 1))) *
              (∫ u : UnitAddTorus (Fin 2), fR u) +
            ∑ i : Fin C.arity, ∑ j : Fin C.arity,
              (if i = j then (0 : ℝ) else (C.b i : ℝ) * (C.b j : ℝ)) * pairInt i j θ) := by
    refine mul_nonneg (by positivity) ?_
    exact intervalIntegral.integral_nonneg hpi_pos.le fun θ _ => hint_u θ
  have h_i1 : IntervalIntegrable
      (fun _θ : ℝ => (∑ i : Fin C.arity, ((C.b i : ℝ) * ((C.b i : ℝ) - 1))) *
        (∫ u : UnitAddTorus (Fin 2), fR u)) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have h_i2_inner : ∀ i : Fin C.arity, IntervalIntegrable
      (fun θ : ℝ => ∑ j : Fin C.arity,
        (if i = j then (0 : ℝ) else (C.b i : ℝ) * (C.b j : ℝ)) * pairInt i j θ)
      volume 0 (2 * Real.pi) :=
    fun i => intervalIntegrable_finset_sum_fn Finset.univ fun j _ => (hpair_ii i j).const_mul _
  have h_i2 : IntervalIntegrable
      (fun θ : ℝ => ∑ i : Fin C.arity, ∑ j : Fin C.arity,
        (if i = j then (0 : ℝ) else (C.b i : ℝ) * (C.b j : ℝ)) * pairInt i j θ)
      volume 0 (2 * Real.pi) :=
    intervalIntegrable_finset_sum_fn Finset.univ fun i _ => h_i2_inner i
  rw [intervalIntegral.integral_add h_i1 h_i2, mul_add] at hint_theta_nn
  have hconst_eval :
      (1 / (2 * Real.pi)) *
        (∫ _θ in (0 : ℝ)..(2 * Real.pi),
          (∑ i : Fin C.arity, ((C.b i : ℝ) * ((C.b i : ℝ) - 1))) *
            (∫ u : UnitAddTorus (Fin 2), fR u)) =
      ∑' n : Fin 2 → ℤ,
        w_n n * (∑ i : Fin C.arity, ((C.b i : ℝ) * ((C.b i : ℝ) - 1))) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
      one_div_mul_cancel hpi_pos.ne', one_mul]
    have hts : (∫ u : UnitAddTorus (Fin 2), fR u) = ∑' n : Fin 2 → ℤ, w_n n :=
      hw_hasSum.tsum_eq.symm
    rw [hts, mul_comm, ← tsum_mul_right]
  have hquad_eval :
      (1 / (2 * Real.pi)) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∑ i : Fin C.arity, ∑ j : Fin C.arity,
            (if i = j then (0 : ℝ) else (C.b i : ℝ) * (C.b j : ℝ)) * pairInt i j θ) =
      ∑ i : Fin C.arity, ∑ j : Fin C.arity,
        ∑' n : Fin 2 → ℤ,
          w_n n *
            (if i = j then 0 else (C.b i : ℝ) * (C.b j : ℝ) *
              besselJ 0 (‖C.pts j - C.pts i‖ * ‖freqVec L n‖)) := by
    rw [intervalIntegral.integral_finsetSum fun i _ => h_i2_inner i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => (hpair_ii i j).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul]
    have hp := o2_pair_expectation_eq_tsum L hS false (C.pts i) (C.pts j)
    dsimp only [pairInt, fR, w_n] at hp ⊢
    have hmul :
        (1 / (2 * Real.pi)) *
          ((if i = j then (0 : ℝ) else (C.b i : ℝ) * (C.b j : ℝ)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ∫ u : UnitAddTorus (Fin 2),
                S.indicator (fun _ => (1 : ℝ))
                    (u + torusProj ((L + 2)⁻¹ • orthoMap false θ (C.pts i))) *
                  S.indicator (fun _ => (1 : ℝ))
                    (u + torusProj ((L + 2)⁻¹ • orthoMap false θ (C.pts j)))) =
        (if i = j then (0 : ℝ) else (C.b i : ℝ) * (C.b j : ℝ)) *
          ((1 / (2 * Real.pi)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ∫ u : UnitAddTorus (Fin 2),
                S.indicator (fun _ => (1 : ℝ))
                    (u + torusProj ((L + 2)⁻¹ • orthoMap false θ (C.pts i))) *
                  S.indicator (fun _ => (1 : ℝ))
                    (u + torusProj ((L + 2)⁻¹ • orthoMap false θ (C.pts j)))) := by ring
    rw [hmul, hp, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]; ring
  rw [hconst_eval, hquad_eval] at hint_theta_nn
  have hsum_ij : ∀ i j : Fin C.arity,
      Summable (fun n : Fin 2 → ℤ =>
        w_n n * (if i = j then 0 else (C.b i : ℝ) * (C.b j : ℝ) *
          besselJ 0 (‖C.pts j - C.pts i‖ * ‖freqVec L n‖))) := by
    intro i j
    refine Summable.of_norm_bounded (hw_sum.mul_right |(C.b i : ℝ) * (C.b j : ℝ)|) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, abs_zero, mul_zero]
      exact mul_nonneg (sq_nonneg _) (abs_nonneg _)
    · have hite : (if i = j then (0 : ℝ) else
          (C.b i : ℝ) * (C.b j : ℝ) * besselJ 0 (‖C.pts j - C.pts i‖ * ‖freqVec L n‖)) =
          ((C.b i : ℝ) * (C.b j : ℝ)) * besselJ 0 (‖C.pts j - C.pts i‖ * ‖freqVec L n‖) := by
        simp [hij, mul_assoc]
      rw [hite, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg _) (abs_besselJ_le_one 0 _)) (sq_nonneg _)
  have hmerge1 :
      (∑ i : Fin C.arity, ∑ j : Fin C.arity,
        ∑' n : Fin 2 → ℤ,
          w_n n * (if i = j then 0 else (C.b i : ℝ) * (C.b j : ℝ) *
            besselJ 0 (‖C.pts j - C.pts i‖ * ‖freqVec L n‖))) =
      ∑' n : Fin 2 → ℤ,
        w_n n * (∑ i : Fin C.arity, ∑ j : Fin C.arity,
          if i = j then 0 else (C.b i : ℝ) * (C.b j : ℝ) *
            besselJ 0 (‖C.pts j - C.pts i‖ * ‖freqVec L n‖)) := by
    have h1 : ∀ i : Fin C.arity,
        (∑ j : Fin C.arity, ∑' n : Fin 2 → ℤ,
          w_n n * (if i = j then 0 else (C.b i : ℝ) * (C.b j : ℝ) *
            besselJ 0 (‖C.pts j - C.pts i‖ * ‖freqVec L n‖))) =
        ∑' n : Fin 2 → ℤ, ∑ j : Fin C.arity,
          w_n n * (if i = j then 0 else (C.b i : ℝ) * (C.b j : ℝ) *
            besselJ 0 (‖C.pts j - C.pts i‖ * ‖freqVec L n‖)) :=
      fun i => (Summable.tsum_finsetSum fun j _ => hsum_ij i j).symm
    simp_rw [h1]
    rw [← Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => hsum_ij i j]
    refine tsum_congr fun n => ?_
    simp_rw [← Finset.mul_sum]
  rw [hmerge1, ← Summable.tsum_add (hw_sum.mul_right _) ?_] at hint_theta_nn
  · refine hint_theta_nn.trans_eq (tsum_congr fun n => ?_)
    unfold PlanarBooleanCut.response
    ring
  · have hEq :
        (fun n : Fin 2 → ℤ => w_n n * (∑ i : Fin C.arity, ∑ j : Fin C.arity,
          if i = j then 0 else (C.b i : ℝ) * (C.b j : ℝ) *
            besselJ 0 (‖C.pts j - C.pts i‖ * ‖freqVec L n‖))) =
        fun n => ∑ i : Fin C.arity, ∑ j : Fin C.arity,
          w_n n * (if i = j then 0 else (C.b i : ℝ) * (C.b j : ℝ) *
            besselJ 0 (‖C.pts j - C.pts i‖ * ‖freqVec L n‖)) := by
      ext n; simp_rw [← Finset.mul_sum]
    rw [hEq]
    exact summable_sum fun i _ => summable_sum fun j _ => hsum_ij i j

/-- **Ambrus–Congruence + Boolean-Cut Dual Certificate for `m₁(ℝ²)`**:
Bundles a finite `N`-point planar configuration `pts`, linear weights `lam`, pair weights `u`,
congruence correction terms `congs`, unit-distance Fourier multiplier `psi0`, external integer
Boolean quadric cuts `cuts`, and target density bound `bound`. -/
structure AmbrusBooleanCert where
  N : ℕ
  pts : Fin N → Space2
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  psi0 : ℝ
  lam : Fin N → ℝ
  u : Fin N → Fin N → ℝ
  congs : List (CongruenceTerm N)
  cuts : List PlanarBooleanCut
  congs_valid : ∀ c ∈ congs, ∀ a b : Fin c.arity,
    ‖pts (c.idxI a) - pts (c.idxI b)‖ ^ 2 = ‖pts (c.idxJ a) - pts (c.idxJ b)‖ ^ 2
  indep_nonneg : ∀ x : Fin N → Bool,
    (∀ i j : Fin N, x i = true → x j = true → ‖pts j - pts i‖ ^ 2 ≠ 1) →
    0 ≤ bound +
      (∑ i : Fin N, if x i then lam i else 0) +
      (∑ i : Fin N, ∑ j : Fin N, if x i && x j then u i j else 0) +
      (congs.map fun c =>
        c.weight *
          ((∏ a : Fin c.arity, if x (c.idxI a) then (1 : ℝ) else 0) -
           (∏ a : Fin c.arity, if x (c.idxJ a) then (1 : ℝ) else 0))).sum

/-- Radial Bessel `J₀` spectral dual profile `Φ(t)` of an `AmbrusBooleanCert`:
`Φ(t) = psi0 * J₀(t) - ∑_i lam_i - ∑_{i, j} u_{ij} J₀(‖p_j - p_i‖ t) - ∑_C w_C G_C(t)`. -/
def AmbrusBooleanCert.profile (cert : AmbrusBooleanCert) (t : ℝ) : ℝ :=
  cert.psi0 * besselJ 0 t -
    (∑ i : Fin cert.N, cert.lam i) -
    (∑ i : Fin cert.N, ∑ j : Fin cert.N, cert.u i j * besselJ 0 (‖cert.pts j - cert.pts i‖ * t)) -
    (cert.cuts.map fun C => C.weight * C.response t).sum

theorem AmbrusBooleanCert.abs_profile_le (cert : AmbrusBooleanCert) (t : ℝ) :
    |cert.profile t| ≤
      |cert.psi0| +
        (∑ i : Fin cert.N, |cert.lam i|) +
        (∑ i : Fin cert.N, ∑ j : Fin cert.N, |cert.u i j|) +
        (cert.cuts.map fun C => C.weight *
          ((∑ i : Fin C.arity, |(C.b i : ℝ) * ((C.b i : ℝ) - 1)|) +
            ∑ i : Fin C.arity, ∑ j : Fin C.arity, |(C.b i : ℝ) * (C.b j : ℝ)|)).sum := by
  unfold AmbrusBooleanCert.profile
  have h1 : |cert.psi0 * besselJ 0 t| ≤ |cert.psi0| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_besselJ_le_one 0 t)
  have h2 : |∑ i : Fin cert.N, cert.lam i| ≤ ∑ i : Fin cert.N, |cert.lam i| :=
    Finset.abs_sum_le_sum_abs _ _
  have h3 : |∑ i : Fin cert.N, ∑ j : Fin cert.N,
        cert.u i j * besselJ 0 (‖cert.pts j - cert.pts i‖ * t)| ≤
      ∑ i : Fin cert.N, ∑ j : Fin cert.N, |cert.u i j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_besselJ_le_one 0 _)
  have h4 : |(cert.cuts.map fun C => C.weight * C.response t).sum| ≤
      (cert.cuts.map fun C => C.weight *
        ((∑ i : Fin C.arity, |(C.b i : ℝ) * ((C.b i : ℝ) - 1)|) +
          ∑ i : Fin C.arity, ∑ j : Fin C.arity, |(C.b i : ℝ) * (C.b j : ℝ)|)).sum := by
    induction cert.cuts with
    | nil => simp
    | cons C cs ih =>
      simp only [List.map_cons, List.sum_cons]
      refine (abs_add_le _ _).trans (add_le_add ?_ ih)
      rw [abs_mul, abs_of_nonneg C.weight_nonneg]
      exact mul_le_mul_of_nonneg_left (C.abs_response_le t) C.weight_nonneg
  calc |cert.psi0 * besselJ 0 t - (∑ i, cert.lam i) -
          (∑ i, ∑ j, cert.u i j * besselJ 0 (‖cert.pts j - cert.pts i‖ * t)) -
          (cert.cuts.map fun C => C.weight * C.response t).sum|
    _ ≤ |cert.psi0 * besselJ 0 t - (∑ i, cert.lam i) -
          (∑ i, ∑ j, cert.u i j * besselJ 0 (‖cert.pts j - cert.pts i‖ * t))| +
        |(cert.cuts.map fun C => C.weight * C.response t).sum| := abs_sub _ _
    _ ≤ (|cert.psi0 * besselJ 0 t - (∑ i, cert.lam i)| +
          |∑ i, ∑ j, cert.u i j * besselJ 0 (‖cert.pts j - cert.pts i‖ * t)|) +
        |(cert.cuts.map fun C => C.weight * C.response t).sum| := by
        gcongr; exact abs_sub _ _
    _ ≤ ((|cert.psi0 * besselJ 0 t| + |∑ i, cert.lam i|) +
          |∑ i, ∑ j, cert.u i j * besselJ 0 (‖cert.pts j - cert.pts i‖ * t)|) +
        |(cert.cuts.map fun C => C.weight * C.response t).sum| := by
        gcongr; exact abs_sub _ _
    _ ≤ _ := by linarith

/-- Helper evaluating `O(2) ⋉ 𝕋²` expectation of a list of congruence difference terms to `0`. -/
theorem congs_o2_expectation_zero {N : ℕ} (pts : Fin N → Space2)
    {S : Set (UnitAddTorus (Fin 2))} (hS : MeasurableSet S) (c : ℝ) :
    ∀ (cs : List (CongruenceTerm N)),
      (∀ t ∈ cs, ∀ a b : Fin t.arity,
        ‖pts (t.idxI a) - pts (t.idxI b)‖ ^ 2 = ‖pts (t.idxJ a) - pts (t.idxJ b)‖ ^ 2) →
      (∀ (σ : Bool) (θ : ℝ),
        Integrable (fun u : UnitAddTorus (Fin 2) =>
          (cs.map fun t => t.weight *
            ((∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ))
                (u + torusProj (c • orthoMap σ θ (pts (t.idxI a))))) -
             (∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ))
                (u + torusProj (c • orthoMap σ θ (pts (t.idxJ a))))))).sum) volume) ∧
      (∀ σ : Bool,
        IntervalIntegrable (fun θ : ℝ =>
          ∫ u : UnitAddTorus (Fin 2),
            (cs.map fun t => t.weight *
              ((∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ))
                  (u + torusProj (c • orthoMap σ θ (pts (t.idxI a))))) -
               (∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ))
                  (u + torusProj (c • orthoMap σ θ (pts (t.idxJ a))))))).sum)
          volume 0 (2 * Real.pi)) ∧
      ((1 / 2 : ℝ) *
        (((1 / (2 * Real.pi)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ∫ u : UnitAddTorus (Fin 2),
                (cs.map fun t => t.weight *
                  ((∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ))
                      (u + torusProj (c • orthoMap false θ (pts (t.idxI a))))) -
                   (∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ))
                      (u + torusProj (c • orthoMap false θ (pts (t.idxJ a))))))).sum) +
         ((1 / (2 * Real.pi)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ∫ u : UnitAddTorus (Fin 2),
                (cs.map fun t => t.weight *
                  ((∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ))
                      (u + torusProj (c • orthoMap true θ (pts (t.idxI a))))) -
                   (∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ))
                      (u + torusProj (c • orthoMap true θ (pts (t.idxJ a))))))).sum))) = 0 := by
  intro cs
  induction cs with
  | nil =>
    intro _
    refine ⟨fun _ _ => by simp, fun _ => by simp, by simp⟩
  | cons t rest ih =>
    intro hvalid
    have ht_valid := hvalid t List.mem_cons_self
    rcases ih (fun r hr => hvalid r (List.mem_cons_of_mem t hr)) with ⟨hrest_u, hrest_ii, hrest_zero⟩
    have hpI_u : ∀ (σ : Bool) (θ : ℝ),
        Integrable (fun u : UnitAddTorus (Fin 2) =>
          ∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ))
            (u + torusProj (c • orthoMap σ θ (pts (t.idxI a))))) volume :=
      fun σ θ => integrable_torus_prod_indicator_u hS c σ θ (fun a => pts (t.idxI a))
    have hpJ_u : ∀ (σ : Bool) (θ : ℝ),
        Integrable (fun u : UnitAddTorus (Fin 2) =>
          ∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ))
            (u + torusProj (c • orthoMap σ θ (pts (t.idxJ a))))) volume :=
      fun σ θ => integrable_torus_prod_indicator_u hS c σ θ (fun a => pts (t.idxJ a))
    have ht_u : ∀ (σ : Bool) (θ : ℝ),
        Integrable (fun u : UnitAddTorus (Fin 2) =>
          t.weight *
            ((∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ))
                (u + torusProj (c • orthoMap σ θ (pts (t.idxI a))))) -
             (∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ))
                (u + torusProj (c • orthoMap σ θ (pts (t.idxJ a))))))) volume :=
      fun σ θ => ((hpI_u σ θ).sub (hpJ_u σ θ)).const_mul t.weight
    have hall_u : ∀ (σ : Bool) (θ : ℝ),
        Integrable (fun u : UnitAddTorus (Fin 2) =>
          ((t :: rest).map fun r => r.weight *
            ((∏ a : Fin r.arity, S.indicator (fun _ => (1 : ℝ))
                (u + torusProj (c • orthoMap σ θ (pts (r.idxI a))))) -
             (∏ a : Fin r.arity, S.indicator (fun _ => (1 : ℝ))
                (u + torusProj (c • orthoMap σ θ (pts (r.idxJ a))))))).sum) volume := by
      intro σ θ
      simp only [List.map_cons, List.sum_cons]
      exact (ht_u σ θ).add (hrest_u σ θ)
    have hsplit_u : ∀ (σ : Bool) (θ : ℝ),
        (∫ u : UnitAddTorus (Fin 2),
          ((t :: rest).map fun r => r.weight *
            ((∏ a : Fin r.arity, S.indicator (fun _ => (1 : ℝ))
                (u + torusProj (c • orthoMap σ θ (pts (r.idxI a))))) -
             (∏ a : Fin r.arity, S.indicator (fun _ => (1 : ℝ))
                (u + torusProj (c • orthoMap σ θ (pts (r.idxJ a))))))).sum) =
        t.weight *
          ((∫ u : UnitAddTorus (Fin 2),
              ∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ))
                (u + torusProj (c • orthoMap σ θ (pts (t.idxI a))))) -
           (∫ u : UnitAddTorus (Fin 2),
              ∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ))
                (u + torusProj (c • orthoMap σ θ (pts (t.idxJ a)))))) +
        (∫ u : UnitAddTorus (Fin 2),
          (rest.map fun r => r.weight *
            ((∏ a : Fin r.arity, S.indicator (fun _ => (1 : ℝ))
                (u + torusProj (c • orthoMap σ θ (pts (r.idxI a))))) -
             (∏ a : Fin r.arity, S.indicator (fun _ => (1 : ℝ))
                (u + torusProj (c • orthoMap σ θ (pts (r.idxJ a))))))).sum) := by
      intro σ θ
      simp only [List.map_cons, List.sum_cons]
      rw [integral_add (ht_u σ θ) (hrest_u σ θ), integral_const_mul,
        integral_sub (hpI_u σ θ) (hpJ_u σ θ)]
    have hpI_ii : ∀ σ : Bool,
        IntervalIntegrable (fun θ : ℝ =>
          ∫ u : UnitAddTorus (Fin 2),
            ∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ))
              (u + torusProj (c • orthoMap σ θ (pts (t.idxI a)))))
          volume 0 (2 * Real.pi) :=
      fun σ => intervalIntegrable_torus_prod_indicator hS c σ (fun a => pts (t.idxI a))
    have hpJ_ii : ∀ σ : Bool,
        IntervalIntegrable (fun θ : ℝ =>
          ∫ u : UnitAddTorus (Fin 2),
            ∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ))
              (u + torusProj (c • orthoMap σ θ (pts (t.idxJ a)))))
          volume 0 (2 * Real.pi) :=
      fun σ => intervalIntegrable_torus_prod_indicator hS c σ (fun a => pts (t.idxJ a))
    have ht_ii : ∀ σ : Bool,
        IntervalIntegrable (fun θ : ℝ =>
          t.weight *
            ((∫ u : UnitAddTorus (Fin 2),
                ∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ))
                  (u + torusProj (c • orthoMap σ θ (pts (t.idxI a))))) -
             (∫ u : UnitAddTorus (Fin 2),
                ∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ))
                  (u + torusProj (c • orthoMap σ θ (pts (t.idxJ a)))))))
          volume 0 (2 * Real.pi) :=
      fun σ => ((hpI_ii σ).sub (hpJ_ii σ)).const_mul t.weight
    have hall_ii : ∀ σ : Bool,
        IntervalIntegrable (fun θ : ℝ =>
          ∫ u : UnitAddTorus (Fin 2),
            ((t :: rest).map fun r => r.weight *
              ((∏ a : Fin r.arity, S.indicator (fun _ => (1 : ℝ))
                  (u + torusProj (c • orthoMap σ θ (pts (r.idxI a))))) -
               (∏ a : Fin r.arity, S.indicator (fun _ => (1 : ℝ))
                  (u + torusProj (c • orthoMap σ θ (pts (r.idxJ a))))))).sum)
          volume 0 (2 * Real.pi) := by
      intro σ
      simp_rw [hsplit_u σ]
      exact (ht_ii σ).add (hrest_ii σ)
    refine ⟨hall_u, hall_ii, ?_⟩
    simp_rw [hsplit_u]
    rw [intervalIntegral.integral_add (ht_ii false) (hrest_ii false),
      intervalIntegral.integral_add (ht_ii true) (hrest_ii true),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hpI_ii false) (hpJ_ii false),
      intervalIntegral.integral_sub (hpI_ii true) (hpJ_ii true)]
    have hcong := o2TorusExpectation_congruent_eq S c
      (fun a => pts (t.idxI a)) (fun a => pts (t.idxJ a)) ht_valid
    unfold o2TorusExpectation at hcong
    dsimp only at hcong
    let IF := ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ u : UnitAddTorus (Fin 2),
      ∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ)) (u + torusProj (c • orthoMap false x (pts (t.idxI a))))
    let JF := ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ u : UnitAddTorus (Fin 2),
      ∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ)) (u + torusProj (c • orthoMap false x (pts (t.idxJ a))))
    let IT := ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ u : UnitAddTorus (Fin 2),
      ∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ)) (u + torusProj (c • orthoMap true x (pts (t.idxI a))))
    let JT := ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ u : UnitAddTorus (Fin 2),
      ∏ a : Fin t.arity, S.indicator (fun _ => (1 : ℝ)) (u + torusProj (c • orthoMap true x (pts (t.idxJ a))))
    let RF := ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ u : UnitAddTorus (Fin 2),
      (rest.map fun r => r.weight *
        ((∏ a : Fin r.arity, S.indicator (fun _ => (1 : ℝ)) (u + torusProj (c • orthoMap false x (pts (r.idxI a))))) -
         (∏ a : Fin r.arity, S.indicator (fun _ => (1 : ℝ)) (u + torusProj (c • orthoMap false x (pts (r.idxJ a))))))).sum
    let RT := ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ u : UnitAddTorus (Fin 2),
      (rest.map fun r => r.weight *
        ((∏ a : Fin r.arity, S.indicator (fun _ => (1 : ℝ)) (u + torusProj (c • orthoMap true x (pts (r.idxI a))))) -
         (∏ a : Fin r.arity, S.indicator (fun _ => (1 : ℝ)) (u + torusProj (c • orthoMap true x (pts (r.idxJ a))))))).sum
    change (1 / 2 : ℝ) * ((1 / (2 * Real.pi)) * (t.weight * (IF - JF) + RF) +
      (1 / (2 * Real.pi)) * (t.weight * (IT - JT) + RT)) = 0
    have hdiff0 : (1 / 2 : ℝ) * ((1 / (2 * Real.pi)) * (IF - JF) + (1 / (2 * Real.pi)) * (IT - JT)) = 0 := by
      change (1 / 2 : ℝ) * ((1 / (2 * Real.pi)) * IF + (1 / (2 * Real.pi)) * IT) =
        (1 / 2 : ℝ) * ((1 / (2 * Real.pi)) * JF + (1 / (2 * Real.pi)) * JT) at hcong
      linarith
    have hrest0 : (1 / 2 : ℝ) * ((1 / (2 * Real.pi)) * RF + (1 / (2 * Real.pi)) * RT) = 0 := hrest_zero
    calc (1 / 2 : ℝ) * ((1 / (2 * Real.pi)) * (t.weight * (IF - JF) + RF) +
            (1 / (2 * Real.pi)) * (t.weight * (IT - JT) + RT))
      _ = t.weight * ((1 / 2 : ℝ) * ((1 / (2 * Real.pi)) * (IF - JF) + (1 / (2 * Real.pi)) * (IT - JT))) +
            (1 / 2 : ℝ) * ((1 / (2 * Real.pi)) * RF + (1 / (2 * Real.pi)) * RT) := by ring
      _ = t.weight * 0 + 0 := by rw [hdiff0, hrest0]
      _ = 0 := by ring

/-- **Compact-Set Area Bound from an `AmbrusBooleanCert`**:
If `cert : AmbrusBooleanCert` satisfies `1 ≤ cert.profile t` for every `t ≥ 0`, then every compact
unit-distance-avoiding subset `K ⊆ centeredSquare L` (`L > 0`) satisfies
`(volume K).toReal ≤ cert.bound * (L + 2)²`. -/
theorem compact_volume_le_of_ambrusBooleanCert (cert : AmbrusBooleanCert)
    (h_prof : ∀ t : ℝ, 0 ≤ t → 1 ≤ cert.profile t)
    {L : ℝ} (hL : 0 < L) {K : Set Space2}
    (hK_comp : IsCompact K) (hK_sq : K ⊆ centeredSquare L)
    (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ cert.bound * (L + 2) ^ 2 := by
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  obtain ⟨η, hη_pos, hη_lt, hK_gap⟩ := exists_thickened_unit_distance_gap hK_comp hK_avoid
  let S : Set (UnitAddTorus (Fin 2)) := scaledTorusSet L K
  have hS : MeasurableSet S := measurableSet_scaledTorusSet L hK_comp
  let fR : UnitAddTorus (Fin 2) → ℝ := S.indicator (fun _ => (1 : ℝ))
  let fC : UnitAddTorus (Fin 2) → ℂ := S.indicator (fun _ => (1 : ℂ))
  let w_n : (Fin 2 → ℤ) → ℝ := fun n => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2
  let δ : ℝ := ∫ u : UnitAddTorus (Fin 2), fR u
  have hδ_eq : δ = (volume K).toReal / (L + 2) ^ 2 :=
    integral_indicator_scaledTorusSet hL hK_comp hK_sq
  have hw_hasSum : HasSum w_n δ := hasSum_sq_mFourierCoeff_indicator hS
  have hw_sum : Summable w_n := hw_hasSum.summable
  have h_unit_zero : (∑' n : Fin 2 → ℤ, w_n n * besselJ 0 ‖freqVec L n‖) = 0 := by
    have hiso := isotropic_correlation_branch_eq_tsum L hS false e0
    simp only [norm_e0, one_mul] at hiso
    have hlhs :
        (1 / (2 * Real.pi)) *
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∫ u : UnitAddTorus (Fin 2),
              S.indicator (fun _ => (1 : ℝ)) u *
                S.indicator (fun _ => (1 : ℝ))
                  (u + torusProj ((L + 2)⁻¹ • orthoMap false θ e0))) = 0 := by
      have h0 : ∀ θ : ℝ,
          (∫ u : UnitAddTorus (Fin 2),
            S.indicator (fun _ => (1 : ℝ)) u *
              S.indicator (fun _ => (1 : ℝ))
                (u + torusProj ((L + 2)⁻¹ • orthoMap false θ e0))) = 0 := by
        intro θ
        have hnorm1 : ‖orthoMap false θ e0‖ = 1 := by rw [norm_orthoMap, norm_e0]
        have hpt0 : ∀ u : UnitAddTorus (Fin 2),
            S.indicator (fun _ => (1 : ℝ)) u *
              S.indicator (fun _ => (1 : ℝ))
                (u + torusProj ((L + 2)⁻¹ • orthoMap false θ e0)) = 0 := by
          intro u
          by_cases hu : u ∈ S
          · have hnot := scaledTorusSet_disjoint_unit_shift hL hη_pos hη_lt hK_sq hK_gap hnorm1 hu
            rw [Set.indicator_of_notMem hnot, mul_zero]
          · rw [Set.indicator_of_notMem hu, zero_mul]
        simp_rw [hpt0]
        simp
      simp_rw [h0]
      simp
    rw [hlhs] at hiso
    exact hiso.symm
  let c : ℝ := (L + 2)⁻¹
  have hpt_Q : ∀ (σ : Bool) (θ : ℝ) (u : UnitAddTorus (Fin 2)),
      0 ≤ cert.bound +
        (∑ i : Fin cert.N, cert.lam i * fR (u + torusProj (c • orthoMap σ θ (cert.pts i)))) +
        (∑ i : Fin cert.N, ∑ j : Fin cert.N,
          cert.u i j *
            (fR (u + torusProj (c • orthoMap σ θ (cert.pts i))) *
             fR (u + torusProj (c • orthoMap σ θ (cert.pts j))))) +
        (cert.congs.map fun t => t.weight *
          ((∏ a : Fin t.arity, fR (u + torusProj (c • orthoMap σ θ (cert.pts (t.idxI a))))) -
           (∏ a : Fin t.arity, fR (u + torusProj (c • orthoMap σ θ (cert.pts (t.idxJ a))))))).sum := by
    intro σ θ u
    classical
    let x : Fin cert.N → Bool := fun i =>
      decide (u + torusProj (c • orthoMap σ θ (cert.pts i)) ∈ S)
    have hind : ∀ i j : Fin cert.N, x i = true → x j = true → ‖cert.pts j - cert.pts i‖ ^ 2 ≠ 1 := by
      intro i j hxi hxj hsq1
      have hmem_i : u + torusProj (c • orthoMap σ θ (cert.pts i)) ∈ S := of_decide_eq_true hxi
      have hmem_j : u + torusProj (c • orthoMap σ θ (cert.pts j)) ∈ S := of_decide_eq_true hxj
      have hnorm1 : ‖orthoMap σ θ (cert.pts j - cert.pts i)‖ = 1 := by
        rw [norm_orthoMap]
        nlinarith [norm_nonneg (cert.pts j - cert.pts i), hsq1]
      have hnot := scaledTorusSet_disjoint_unit_shift hL hη_pos hη_lt hK_sq hK_gap hnorm1 hmem_i
      have hshift_eq :
          (u + torusProj (c • orthoMap σ θ (cert.pts i))) +
            torusProj (c • orthoMap σ θ (cert.pts j - cert.pts i)) =
          u + torusProj (c • orthoMap σ θ (cert.pts j)) := by
        rw [orthoMap_sub, smul_sub, torusProj_sub]
        abel
      rw [hshift_eq] at hnot
      exact hnot hmem_j
    have hQ := cert.indep_nonneg x hind
    have hL_eq :
        (∑ i : Fin cert.N, cert.lam i * fR (u + torusProj (c • orthoMap σ θ (cert.pts i)))) =
          ∑ i : Fin cert.N, if x i then cert.lam i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [x, fR]
      by_cases hm : u + torusProj (c • orthoMap σ θ (cert.pts i)) ∈ S <;> simp [hm]
    have hU_eq :
        (∑ i : Fin cert.N, ∑ j : Fin cert.N,
          cert.u i j *
            (fR (u + torusProj (c • orthoMap σ θ (cert.pts i))) *
             fR (u + torusProj (c • orthoMap σ θ (cert.pts j))))) =
          ∑ i : Fin cert.N, ∑ j : Fin cert.N, if x i && x j then cert.u i j else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [x, fR]
      by_cases hm1 : u + torusProj (c • orthoMap σ θ (cert.pts i)) ∈ S <;>
        by_cases hm2 : u + torusProj (c • orthoMap σ θ (cert.pts j)) ∈ S <;>
        simp [hm1, hm2]
    have hC_eq :
        (cert.congs.map fun t => t.weight *
          ((∏ a : Fin t.arity, fR (u + torusProj (c • orthoMap σ θ (cert.pts (t.idxI a))))) -
           (∏ a : Fin t.arity, fR (u + torusProj (c • orthoMap σ θ (cert.pts (t.idxJ a))))))).sum =
        (cert.congs.map fun t => t.weight *
          ((∏ a : Fin t.arity, if x (t.idxI a) then (1 : ℝ) else 0) -
           (∏ a : Fin t.arity, if x (t.idxJ a) then (1 : ℝ) else 0))).sum := by
      congr 1
      refine List.map_congr_left fun t _ => ?_
      congr 1
      congr 1
      · refine Finset.prod_congr rfl fun a _ => ?_
        dsimp only [x, fR]
        by_cases hm : u + torusProj (c • orthoMap σ θ (cert.pts (t.idxI a))) ∈ S <;> simp [hm]
      · refine Finset.prod_congr rfl fun a _ => ?_
        dsimp only [x, fR]
        by_cases hm : u + torusProj (c • orthoMap σ θ (cert.pts (t.idxJ a))) ∈ S <;> simp [hm]
    rw [hL_eq, hU_eq, hC_eq]
    exact hQ
  rcases congs_o2_expectation_zero cert.pts hS c cert.congs cert.congs_valid with
    ⟨hcongs_u, hcongs_ii, hcongs_zero⟩
  have hlin_u : ∀ (σ : Bool) (θ : ℝ) (i : Fin cert.N),
      Integrable (fun u => cert.lam i * fR (u + torusProj (c • orthoMap σ θ (cert.pts i)))) volume := by
    intro σ θ i
    have h1 := integrable_torus_prod_indicator_u hS c σ θ (fun _ : Fin 1 => cert.pts i)
    simpa [fR] using h1.const_mul (cert.lam i)
  have hquad_u : ∀ (σ : Bool) (θ : ℝ) (i j : Fin cert.N),
      Integrable (fun u => cert.u i j *
        (fR (u + torusProj (c • orthoMap σ θ (cert.pts i))) *
         fR (u + torusProj (c • orthoMap σ θ (cert.pts j))))) volume := by
    intro σ θ i j
    let p2 : Fin 2 → Space2 := ![cert.pts i, cert.pts j]
    have h2 := integrable_torus_prod_indicator_u hS c σ θ p2
    have hEq : (fun u : UnitAddTorus (Fin 2) =>
        ∏ a : Fin 2, S.indicator (fun _ => (1 : ℝ)) (u + torusProj (c • orthoMap σ θ (p2 a)))) =
        fun u => fR (u + torusProj (c • orthoMap σ θ (cert.pts i))) *
          fR (u + torusProj (c • orthoMap σ θ (cert.pts j))) := by
      ext u; simp [Fin.prod_univ_two, p2, fR]
    rw [hEq] at h2
    exact h2.const_mul (cert.u i j)
  have hint_u : ∀ (σ : Bool) (θ : ℝ),
      0 ≤ cert.bound + (∑ i : Fin cert.N, cert.lam i) * δ +
        (∑ i : Fin cert.N, ∑ j : Fin cert.N, cert.u i j *
          ∫ u : UnitAddTorus (Fin 2),
            fR (u + torusProj (c • orthoMap σ θ (cert.pts i))) *
              fR (u + torusProj (c • orthoMap σ θ (cert.pts j)))) +
        (∫ u : UnitAddTorus (Fin 2),
          (cert.congs.map fun t => t.weight *
            ((∏ a : Fin t.arity, fR (u + torusProj (c • orthoMap σ θ (cert.pts (t.idxI a))))) -
             (∏ a : Fin t.arity, fR (u + torusProj (c • orthoMap σ θ (cert.pts (t.idxJ a))))))).sum) := by
    intro σ θ
    have h0 : 0 ≤ ∫ u : UnitAddTorus (Fin 2),
        (cert.bound +
          (∑ i : Fin cert.N, cert.lam i * fR (u + torusProj (c • orthoMap σ θ (cert.pts i)))) +
          (∑ i : Fin cert.N, ∑ j : Fin cert.N,
            cert.u i j *
              (fR (u + torusProj (c • orthoMap σ θ (cert.pts i))) *
               fR (u + torusProj (c • orthoMap σ θ (cert.pts j))))) +
          (cert.congs.map fun t => t.weight *
            ((∏ a : Fin t.arity, fR (u + torusProj (c • orthoMap σ θ (cert.pts (t.idxI a))))) -
             (∏ a : Fin t.arity, fR (u + torusProj (c • orthoMap σ θ (cert.pts (t.idxJ a))))))).sum) :=
      integral_nonneg fun u => hpt_Q σ θ u
    have hB_int : Integrable (fun _ : UnitAddTorus (Fin 2) => cert.bound) volume := integrable_const _
    have hL_int : Integrable (fun u => ∑ i : Fin cert.N,
        cert.lam i * fR (u + torusProj (c • orthoMap σ θ (cert.pts i)))) volume :=
      integrable_finsetSum _ fun i _ => hlin_u σ θ i
    have hQ_int : Integrable (fun u => ∑ i : Fin cert.N, ∑ j : Fin cert.N,
        cert.u i j *
          (fR (u + torusProj (c • orthoMap σ θ (cert.pts i))) *
           fR (u + torusProj (c • orthoMap σ θ (cert.pts j))))) volume :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hquad_u σ θ i j
    have hC_int : Integrable (fun u =>
        (cert.congs.map fun t => t.weight *
          ((∏ a : Fin t.arity, fR (u + torusProj (c • orthoMap σ θ (cert.pts (t.idxI a))))) -
           (∏ a : Fin t.arity, fR (u + torusProj (c • orthoMap σ θ (cert.pts (t.idxJ a))))))).sum) volume := by
      simpa only [fR] using hcongs_u σ θ
    have ha1 := integral_add (Integrable.add (Integrable.add hB_int hL_int) hQ_int) hC_int
    have ha2 := integral_add (Integrable.add hB_int hL_int) hQ_int
    have ha3 := integral_add hB_int hL_int
    dsimp only [Pi.add_apply] at ha1 ha2 ha3
    rw [ha1, ha2, ha3] at h0
    have hB_ev : (∫ _u : UnitAddTorus (Fin 2), cert.bound) = cert.bound := by simp
    have hL_ev : (∫ u : UnitAddTorus (Fin 2), ∑ i : Fin cert.N,
        cert.lam i * fR (u + torusProj (c • orthoMap σ θ (cert.pts i)))) =
        (∑ i : Fin cert.N, cert.lam i) * δ := by
      rw [integral_finsetSum _ fun i _ => hlin_u σ θ i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, torus_single_shift_integral_eq]
    have hQ_ev : (∫ u : UnitAddTorus (Fin 2), ∑ i : Fin cert.N, ∑ j : Fin cert.N,
        cert.u i j *
          (fR (u + torusProj (c • orthoMap σ θ (cert.pts i))) *
           fR (u + torusProj (c • orthoMap σ θ (cert.pts j))))) =
        ∑ i : Fin cert.N, ∑ j : Fin cert.N, cert.u i j *
          ∫ u : UnitAddTorus (Fin 2),
            fR (u + torusProj (c • orthoMap σ θ (cert.pts i))) *
              fR (u + torusProj (c • orthoMap σ θ (cert.pts j))) := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hquad_u σ θ i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hquad_u σ θ i j]
      refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    rwa [hB_ev, hL_ev, hQ_ev] at h0
  have hpair_ii : ∀ (σ : Bool) (i j : Fin cert.N),
      IntervalIntegrable (fun θ : ℝ =>
        ∫ u : UnitAddTorus (Fin 2),
          fR (u + torusProj (c • orthoMap σ θ (cert.pts i))) *
            fR (u + torusProj (c • orthoMap σ θ (cert.pts j)))) volume 0 (2 * Real.pi) := by
    intro σ i j
    let p2 : Fin 2 → Space2 := ![cert.pts i, cert.pts j]
    have hii := intervalIntegrable_torus_prod_indicator hS c σ p2
    have hEq : (fun θ : ℝ => ∫ u : UnitAddTorus (Fin 2),
        ∏ a : Fin 2, S.indicator (fun _ => (1 : ℝ)) (u + torusProj (c • orthoMap σ θ (p2 a)))) =
        fun θ => ∫ u : UnitAddTorus (Fin 2),
          fR (u + torusProj (c • orthoMap σ θ (cert.pts i))) *
            fR (u + torusProj (c • orthoMap σ θ (cert.pts j))) := by
      ext θ; congr 1; ext u; simp [Fin.prod_univ_two, p2, fR]
    rwa [hEq] at hii
  have hbranch_int : ∀ σ : Bool,
      0 ≤ cert.bound + (∑ i : Fin cert.N, cert.lam i) * δ +
        (∑ i : Fin cert.N, ∑ j : Fin cert.N, cert.u i j *
          ∑' n : Fin 2 → ℤ, w_n n * besselJ 0 (‖cert.pts j - cert.pts i‖ * ‖freqVec L n‖)) +
        (1 / (2 * Real.pi)) *
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∫ u : UnitAddTorus (Fin 2),
              (cert.congs.map fun t => t.weight *
                ((∏ a : Fin t.arity, fR (u + torusProj (c • orthoMap σ θ (cert.pts (t.idxI a))))) -
                 (∏ a : Fin t.arity, fR (u + torusProj (c • orthoMap σ θ (cert.pts (t.idxJ a))))))).sum) := by
    intro σ
    have h0 : 0 ≤ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (cert.bound + (∑ i : Fin cert.N, cert.lam i) * δ +
          (∑ i : Fin cert.N, ∑ j : Fin cert.N, cert.u i j *
            ∫ u : UnitAddTorus (Fin 2),
              fR (u + torusProj (c • orthoMap σ θ (cert.pts i))) *
                fR (u + torusProj (c • orthoMap σ θ (cert.pts j)))) +
          (∫ u : UnitAddTorus (Fin 2),
            (cert.congs.map fun t => t.weight *
              ((∏ a : Fin t.arity, fR (u + torusProj (c • orthoMap σ θ (cert.pts (t.idxI a))))) -
               (∏ a : Fin t.arity, fR (u + torusProj (c • orthoMap σ θ (cert.pts (t.idxJ a))))))).sum)) :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hpi_pos.le fun θ _ => hint_u σ θ)
    have hii_c : IntervalIntegrable (fun _ : ℝ => cert.bound + (∑ i, cert.lam i) * δ)
        volume 0 (2 * Real.pi) := intervalIntegrable_const
    have hii_q_inner : ∀ i : Fin cert.N, IntervalIntegrable
        (fun θ : ℝ => ∑ j : Fin cert.N, cert.u i j *
          ∫ u : UnitAddTorus (Fin 2),
            fR (u + torusProj (c • orthoMap σ θ (cert.pts i))) *
              fR (u + torusProj (c • orthoMap σ θ (cert.pts j))))
        volume 0 (2 * Real.pi) :=
      fun i => intervalIntegrable_finset_sum_fn Finset.univ fun j _ => (hpair_ii σ i j).const_mul _
    have hii_q : IntervalIntegrable (fun θ : ℝ => ∑ i : Fin cert.N, ∑ j : Fin cert.N,
        cert.u i j * ∫ u : UnitAddTorus (Fin 2),
          fR (u + torusProj (c • orthoMap σ θ (cert.pts i))) *
            fR (u + torusProj (c • orthoMap σ θ (cert.pts j)))) volume 0 (2 * Real.pi) :=
      intervalIntegrable_finset_sum_fn Finset.univ fun i _ => hii_q_inner i
    rw [intervalIntegral.integral_add (hii_c.add hii_q) (hcongs_ii σ),
      intervalIntegral.integral_add hii_c hii_q, mul_add, mul_add] at h0
    have hc_ev : (1 / (2 * Real.pi)) *
        (∫ _θ in (0 : ℝ)..(2 * Real.pi), (cert.bound + (∑ i, cert.lam i) * δ)) =
        cert.bound + (∑ i, cert.lam i) * δ := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
        one_div_mul_cancel hpi_pos.ne', one_mul]
    have hq_ev : (1 / (2 * Real.pi)) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ i : Fin cert.N, ∑ j : Fin cert.N,
          cert.u i j * ∫ u : UnitAddTorus (Fin 2),
            fR (u + torusProj (c • orthoMap σ θ (cert.pts i))) *
              fR (u + torusProj (c • orthoMap σ θ (cert.pts j)))) =
        ∑ i : Fin cert.N, ∑ j : Fin cert.N, cert.u i j *
          ∑' n : Fin 2 → ℤ, w_n n * besselJ 0 (‖cert.pts j - cert.pts i‖ * ‖freqVec L n‖) := by
      rw [intervalIntegral.integral_finsetSum fun i _ => hii_q_inner i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum fun j _ => (hpair_ii σ i j).const_mul _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul]
      have hp := o2_pair_expectation_eq_tsum L hS σ (cert.pts i) (cert.pts j)
      dsimp only [c, fR, w_n, fC] at hp ⊢
      let Iij : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ u : UnitAddTorus (Fin 2),
          S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • orthoMap σ θ (cert.pts i))) *
            S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • orthoMap σ θ (cert.pts j)))
      change (1 / (2 * Real.pi)) * (cert.u i j * Iij) = _
      change (1 / (2 * Real.pi)) * Iij = _ at hp
      calc (1 / (2 * Real.pi)) * (cert.u i j * Iij)
        _ = cert.u i j * ((1 / (2 * Real.pi)) * Iij) := by ring
        _ = _ := by rw [hp]
    rwa [hc_ev, hq_ev] at h0
  have hQ_spectral :
      0 ≤ cert.bound + (∑ i : Fin cert.N, cert.lam i) * δ +
        ∑ i : Fin cert.N, ∑ j : Fin cert.N, cert.u i j *
          ∑' n : Fin 2 → ℤ, w_n n * besselJ 0 (‖cert.pts j - cert.pts i‖ * ‖freqVec L n‖) := by
    have hf := hbranch_int false
    have ht := hbranch_int true
    dsimp only [fR] at hf ht hcongs_zero
    linarith [hf, ht, hcongs_zero]
  have hcuts_nonneg : ∀ cs : List PlanarBooleanCut,
      0 ≤ ∑' n : Fin 2 → ℤ, w_n n * (cs.map fun C => C.weight * C.response ‖freqVec L n‖).sum := by
    intro cs
    induction cs with
    | nil => simp
    | cons C rest ih =>
      simp only [List.map_cons, List.sum_cons]
      let BC : ℝ := C.weight *
        ((∑ i : Fin C.arity, |(C.b i : ℝ) * ((C.b i : ℝ) - 1)|) +
          ∑ i : Fin C.arity, ∑ j : Fin C.arity, |(C.b i : ℝ) * (C.b j : ℝ)|)
      have hMC : Summable (fun n : Fin 2 → ℤ => w_n n * (C.weight * C.response ‖freqVec L n‖)) := by
        refine Summable.of_norm_bounded (hw_sum.mul_right BC) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul,
          abs_of_nonneg C.weight_nonneg]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (C.abs_response_le _) C.weight_nonneg) (sq_nonneg _)
      let Brest : ℝ := (rest.map fun D => D.weight *
        ((∑ i : Fin D.arity, |(D.b i : ℝ) * ((D.b i : ℝ) - 1)|) +
          ∑ i : Fin D.arity, ∑ j : Fin D.arity, |(D.b i : ℝ) * (D.b j : ℝ)|)).sum
      have hMrest : Summable (fun n : Fin 2 → ℤ =>
          w_n n * (rest.map fun D => D.weight * D.response ‖freqVec L n‖).sum) := by
        refine Summable.of_norm_bounded (hw_sum.mul_right Brest) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        clear ih hMC BC
        induction rest with
        | nil => simp [Brest]
        | cons D ds ihd =>
          simp only [List.map_cons, List.sum_cons, Brest] at ihd ⊢
          refine (abs_add_le _ _).trans (add_le_add ?_ ihd)
          rw [abs_mul, abs_of_nonneg D.weight_nonneg]
          exact mul_le_mul_of_nonneg_left (D.abs_response_le _) D.weight_nonneg
      have hsplit : (fun n : Fin 2 → ℤ =>
          w_n n * (C.weight * C.response ‖freqVec L n‖ +
            (rest.map fun D => D.weight * D.response ‖freqVec L n‖).sum)) =
          fun n => w_n n * (C.weight * C.response ‖freqVec L n‖) +
            w_n n * (rest.map fun D => D.weight * D.response ‖freqVec L n‖).sum := by
        ext n; ring
      rw [hsplit, Summable.tsum_add hMC hMrest]
      have hC0 : 0 ≤ ∑' n : Fin 2 → ℤ, w_n n * (C.weight * C.response ‖freqVec L n‖) := by
        have hmul : (fun n : Fin 2 → ℤ => w_n n * (C.weight * C.response ‖freqVec L n‖)) =
            fun n => C.weight * (w_n n * C.response ‖freqVec L n‖) := by ext n; ring
        rw [hmul, tsum_mul_left]
        exact mul_nonneg C.weight_nonneg (planarBooleanCut_spectral_nonneg L hS C)
      linarith
  let M_prof : ℝ :=
    |cert.psi0| + (∑ i : Fin cert.N, |cert.lam i|) +
      (∑ i : Fin cert.N, ∑ j : Fin cert.N, |cert.u i j|) +
      (cert.cuts.map fun C => C.weight *
        ((∑ i : Fin C.arity, |(C.b i : ℝ) * ((C.b i : ℝ) - 1)|) +
          ∑ i : Fin C.arity, ∑ j : Fin C.arity, |(C.b i : ℝ) * (C.b j : ℝ)|)).sum
  have hsum_prof : Summable (fun n : Fin 2 → ℤ => w_n n * cert.profile ‖freqVec L n‖) := by
    refine Summable.of_norm_bounded (hw_sum.mul_right M_prof) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (cert.abs_profile_le _) (sq_nonneg _)
  have h_lower : δ ≤ ∑' n : Fin 2 → ℤ, w_n n * cert.profile ‖freqVec L n‖ := by
    rw [← hw_hasSum.tsum_eq]
    exact Summable.tsum_le_tsum
      (fun n => le_mul_of_one_le_right (sq_nonneg _) (h_prof ‖freqVec L n‖ (norm_nonneg _)))
      hw_sum hsum_prof
  have hsum_psi : Summable (fun n : Fin 2 → ℤ => w_n n * (cert.psi0 * besselJ 0 ‖freqVec L n‖)) := by
    refine Summable.of_norm_bounded (hw_sum.mul_right |cert.psi0|) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (abs_nonneg _) (abs_besselJ_le_one 0 _)) (sq_nonneg _)
  have hsum_lam : Summable (fun n : Fin 2 → ℤ => w_n n * (∑ i : Fin cert.N, cert.lam i)) :=
    hw_sum.mul_right _
  have hsum_uij : ∀ i j : Fin cert.N,
      Summable (fun n : Fin 2 → ℤ =>
        w_n n * (cert.u i j * besselJ 0 (‖cert.pts j - cert.pts i‖ * ‖freqVec L n‖))) := by
    intro i j
    refine Summable.of_norm_bounded (hw_sum.mul_right |cert.u i j|) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (abs_nonneg _) (abs_besselJ_le_one 0 _)) (sq_nonneg _)
  have hsum_u : Summable (fun n : Fin 2 → ℤ =>
      w_n n * (∑ i : Fin cert.N, ∑ j : Fin cert.N,
        cert.u i j * besselJ 0 (‖cert.pts j - cert.pts i‖ * ‖freqVec L n‖))) := by
    have hEq : (fun n : Fin 2 → ℤ => w_n n * (∑ i : Fin cert.N, ∑ j : Fin cert.N,
        cert.u i j * besselJ 0 (‖cert.pts j - cert.pts i‖ * ‖freqVec L n‖))) =
        fun n => ∑ i : Fin cert.N, ∑ j : Fin cert.N,
          w_n n * (cert.u i j * besselJ 0 (‖cert.pts j - cert.pts i‖ * ‖freqVec L n‖)) := by
      ext n; simp_rw [← Finset.mul_sum]
    rw [hEq]
    exact summable_sum fun i _ => summable_sum fun j _ => hsum_uij i j
  have hsum_cuts : Summable (fun n : Fin 2 → ℤ =>
      w_n n * (cert.cuts.map fun C => C.weight * C.response ‖freqVec L n‖).sum) := by
    let Bc : ℝ := (cert.cuts.map fun C => C.weight *
      ((∑ i : Fin C.arity, |(C.b i : ℝ) * ((C.b i : ℝ) - 1)|) +
        ∑ i : Fin C.arity, ∑ j : Fin C.arity, |(C.b i : ℝ) * (C.b j : ℝ)|)).sum
    refine Summable.of_norm_bounded (hw_sum.mul_right Bc) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    dsimp only [Bc]
    induction cert.cuts with
    | nil => simp
    | cons C cs ih =>
      simp only [List.map_cons, List.sum_cons]
      refine (abs_add_le _ _).trans (add_le_add ?_ ih)
      rw [abs_mul, abs_of_nonneg C.weight_nonneg]
      exact mul_le_mul_of_nonneg_left (C.abs_response_le _) C.weight_nonneg
  have h_upper : (∑' n : Fin 2 → ℤ, w_n n * cert.profile ‖freqVec L n‖) ≤ cert.bound := by
    have hexp : (fun n : Fin 2 → ℤ => w_n n * cert.profile ‖freqVec L n‖) =
        fun n => ((w_n n * (cert.psi0 * besselJ 0 ‖freqVec L n‖) -
            w_n n * (∑ i : Fin cert.N, cert.lam i)) -
          w_n n * (∑ i : Fin cert.N, ∑ j : Fin cert.N,
            cert.u i j * besselJ 0 (‖cert.pts j - cert.pts i‖ * ‖freqVec L n‖))) -
          w_n n * (cert.cuts.map fun C => C.weight * C.response ‖freqVec L n‖).sum := by
      ext n; unfold AmbrusBooleanCert.profile; ring
    rw [hexp,
      Summable.tsum_sub ((hsum_psi.sub hsum_lam).sub hsum_u) hsum_cuts,
      Summable.tsum_sub (hsum_psi.sub hsum_lam) hsum_u,
      Summable.tsum_sub hsum_psi hsum_lam]
    have hpsi_ev : (∑' n : Fin 2 → ℤ, w_n n * (cert.psi0 * besselJ 0 ‖freqVec L n‖)) = 0 := by
      have : (fun n : Fin 2 → ℤ => w_n n * (cert.psi0 * besselJ 0 ‖freqVec L n‖)) =
          fun n => cert.psi0 * (w_n n * besselJ 0 ‖freqVec L n‖) := by ext n; ring
      rw [this, tsum_mul_left, h_unit_zero, mul_zero]
    have hlam_ev : (∑' n : Fin 2 → ℤ, w_n n * (∑ i : Fin cert.N, cert.lam i)) =
        (∑ i : Fin cert.N, cert.lam i) * δ := by
      rw [tsum_mul_right, hw_hasSum.tsum_eq, mul_comm]
    have hu_ev :
        (∑' n : Fin 2 → ℤ, w_n n * (∑ i : Fin cert.N, ∑ j : Fin cert.N,
          cert.u i j * besselJ 0 (‖cert.pts j - cert.pts i‖ * ‖freqVec L n‖))) =
        ∑ i : Fin cert.N, ∑ j : Fin cert.N, cert.u i j *
          ∑' n : Fin 2 → ℤ, w_n n * besselJ 0 (‖cert.pts j - cert.pts i‖ * ‖freqVec L n‖) := by
      have hEq : (fun n : Fin 2 → ℤ => w_n n * (∑ i : Fin cert.N, ∑ j : Fin cert.N,
          cert.u i j * besselJ 0 (‖cert.pts j - cert.pts i‖ * ‖freqVec L n‖))) =
          fun n => ∑ i : Fin cert.N, ∑ j : Fin cert.N,
            w_n n * (cert.u i j * besselJ 0 (‖cert.pts j - cert.pts i‖ * ‖freqVec L n‖)) := by
        ext n; simp_rw [← Finset.mul_sum]
      rw [hEq, Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => hsum_uij i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Summable.tsum_finsetSum fun j _ => hsum_uij i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (fun n : Fin 2 → ℤ =>
          w_n n * (cert.u i j * besselJ 0 (‖cert.pts j - cert.pts i‖ * ‖freqVec L n‖))) =
          fun n => cert.u i j * (w_n n * besselJ 0 (‖cert.pts j - cert.pts i‖ * ‖freqVec L n‖)) := by
        ext n; ring
      rw [this, tsum_mul_left]
    rw [hpsi_ev, hlam_ev, hu_ev]
    linarith [hQ_spectral, hcuts_nonneg cert.cuts]
  have hδ_le : δ ≤ cert.bound := h_lower.trans h_upper
  have hP2 : 0 < (L + 2) ^ 2 := pow_pos (by linarith) 2
  rw [hδ_eq, div_le_iff₀ hP2] at hδ_le
  exact hδ_le

/-- **Non-Weakening Spectral Dual Reduction for Planar Unit-Distance-Avoiding Upper Density**:
Every valid `cert : AmbrusBooleanCert` with `1 ≤ cert.profile t` for all `t ≥ 0` implies
`upperSquareDensity A ≤ cert.bound` for every Lebesgue-measurable unit-distance-avoiding set
`A ⊆ ℝ²`, and `unitDistanceSupremeDensity ≤ cert.bound`. -/
theorem upperSquareDensity_le_of_ambrusBooleanCert (cert : AmbrusBooleanCert)
    (h_prof : ∀ t : ℝ, 0 ≤ t → 1 ≤ cert.profile t)
    {A : Set Space2} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperSquareDensity A ≤ cert.bound :=
  upperSquareDensity_le_of_compact_volume_bound
    (fun hL _ hK_comp hK_sq hK_avoid =>
      compact_volume_le_of_ambrusBooleanCert cert h_prof hL hK_comp hK_sq hK_avoid)
    hA_meas hA_avoid

theorem unitDistanceSupremeDensity_le_of_ambrusBooleanCert (cert : AmbrusBooleanCert)
    (h_prof : ∀ t : ℝ, 0 ≤ t → 1 ≤ cert.profile t) :
    unitDistanceSupremeDensity ≤ cert.bound :=
  unitDistanceSupremeDensity_le_of_compact_volume_bound
    (fun hL _ hK_comp hK_sq hK_avoid =>
      compact_volume_le_of_ambrusBooleanCert cert h_prof hL hK_comp hK_sq hK_avoid)

end

end TruthMines.UnitDistanceDensity2D
