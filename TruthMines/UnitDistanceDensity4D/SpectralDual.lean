import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TruthMines.UnitDistanceDensity4D.Periodization
import TruthMines.UnitDistanceDensity4D.RotationalAverage

/-!
# 4-Torus Parseval Identity, Davies's `J₂` Radial-Derivative Constraint, and Dual Density Synthesis

For a compact unit-distance-avoiding set `K ⊆ centeredCube L` (`L > 0`) embedded into
`S = scaledTorusSet L K ⊆ UnitAddTorus (Fin 4)` with density `δ = (volume K).toReal / (L + 2)⁴`:

1. Applying Parseval's inner-product identity (`UnitAddTorus.hasSum_prod_mFourierCoeff`) to the
   indicator `f = S.indicator 1` and its translate `u ↦ f (u + torusProj ((L + 2)⁻¹ • h))` gives
   `∫ u, f_ℝ u * f_ℝ (u + torusProj ((L + 2)⁻¹ • h)) = ∑' n, ‖f̂(n)‖² cos ⟨ξ(n), h⟩`,
   where `ξ(n) = (2π / (L + 2)) • n ∈ ℝ⁴`.
2. Integrating over unit-quaternion rotations `q ∈ quatBall = B⁴ \ {0}` via
   `setIntegral_cos_inner_quatLeftRotMap` gives the isotropic correlation formula
   `(1 / vol(B⁴)) ∫ q in quatBall, ∫ u, f_ℝ u * f_ℝ (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q h))`
   `= ∑' n : Fin 4 → ℤ, ‖f̂(n)‖² * omega4 (‖ξ(n)‖ * ‖h‖)`.
3. Taking `h = ρ • e₀` for `ρ ∈ (1 - η, 1 + η)` gives `∑' n, ‖f̂(n)‖² * omega4 (ρ * ‖ξ(n)‖) = 0`;
   setting `ρ = 1` yields the unit-distance Fourier constraint `∑' n, ‖f̂(n)‖² * omega4 ‖ξ(n)‖ = 0`,
   and taking the difference quotient at `ρ = 1 + ε` (`ε → 0⁺`) via
   `tendsto_tsum_of_dominated_convergence` yields Davies's 4D radial-derivative Fourier constraint
   `∑' n : Fin 4 → ℤ, ‖f̂(n)‖² * (2 * besselJ 2 ‖ξ(n)‖) = 0`.
4. Averaging any pointwise-valid unit-distance-avoiding configuration inequality (`ValidAvoidingCut`,
   unifying Boolean quadric cuts and the 121-point centered 600-cell shell inequality) over
   `(q, u) ∈ quatBall × 𝕋⁴` and combining with `dualProfile B a d cuts` proves `δ ≤ B`, and hence
   `unitDistanceSupremeDensity ≤ B`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity4D

noncomputable section

open scoped ComplexConjugate ENNReal
open MeasureTheory Set Filter Topology

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- First standard basis vector `e₀ = (1, 0, 0, 0)` in `ℝ⁴`. -/
def e0 : Space4 := mk4 1 0 0 0

theorem norm_e0 : ‖e0‖ = 1 := by
  have hsq : ‖e0‖ ^ 2 = 1 := by
    rw [norm_sq_eq_four]
    norm_num [e0]
  nlinarith [norm_nonneg e0]

/-- Spatial frequency vector `ξ(L, n) = (2π / (L + 2)) * (n₀, n₁, n₂, n₃) ∈ ℝ⁴` associated to the
torus Fourier mode `n : Fin 4 → ℤ` at period `L + 2`. -/
def freqVec (L : ℝ) (n : Fin 4 → ℤ) : Space4 :=
  WithLp.toLp 2 (fun i : Fin 4 => (2 * Real.pi / (L + 2)) * (n i : ℝ))

theorem freqVec_zero (L : ℝ) : freqVec L 0 = 0 := by
  ext i
  simp [freqVec]

theorem freqVec_ne_zero {L : ℝ} (hL : 0 < L) {n : Fin 4 → ℤ} (hn : n ≠ 0) :
    freqVec L n ≠ 0 := by
  have hP : 0 < L + 2 := by linarith
  have hc : 2 * Real.pi / (L + 2) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hP.ne'
  intro hzero
  apply hn
  ext i
  have hi : (2 * Real.pi / (L + 2)) * (n i : ℝ) = 0 := by
    simpa [freqVec] using congr_arg (fun v : Space4 => v i) hzero
  have hni : (n i : ℝ) = 0 := (mul_eq_zero.mp hi).resolve_left hc
  exact_mod_cast hni

theorem norm_freqVec_pos {L : ℝ} (hL : 0 < L) {n : Fin 4 → ℤ} (hn : n ≠ 0) :
    0 < ‖freqVec L n‖ :=
  norm_pos_iff.mpr (freqVec_ne_zero hL hn)

/-- Real part of the torus character `mFourier n` at `torusProj ((L + 2)⁻¹ • h)` equals
`cos ⟨freqVec L n, h⟩`. -/
theorem re_mFourier_torusProj_scaled (L : ℝ) (n : Fin 4 → ℤ) (h : Space4) :
    (UnitAddTorus.mFourier n (torusProj ((L + 2)⁻¹ • h))).re =
      Real.cos (inner ℝ (freqVec L n) h) := by
  have hm :
      UnitAddTorus.mFourier n (torusProj ((L + 2)⁻¹ • h)) =
        Complex.exp (↑(inner ℝ (freqVec L n) h) * Complex.I) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusProj_apply,
      PiLp.smul_apply, smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one,
      Fin.prod_univ_four, ← Complex.exp_add]
    rw [inner_eq_four]
    dsimp only [freqVec]
    congr 1
    push_cast
    ring
  rw [hm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

/-- Measure-preserving right translation on `UnitAddTorus (Fin 4)`. -/
theorem measurePreserving_torus_add_right (w : UnitAddTorus (Fin 4)) :
    MeasurePreserving (fun u : UnitAddTorus (Fin 4) => u + w) volume volume := by
  have hfun : (fun u : UnitAddTorus (Fin 4) => u + w) =
      fun u i => u i + w i := rfl
  rw [hfun]
  exact measurePreserving_pi _ _ fun i =>
    measurePreserving_add_right (volume : Measure UnitAddCircle) (w i)

/-- Fourier coefficient of a translated `L²` function on `UnitAddTorus (Fin 4)`. -/
theorem mFourierCoeff_translate (f : UnitAddTorus (Fin 4) → ℂ)
    (w : UnitAddTorus (Fin 4)) (n : Fin 4 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun u => f (u + w)) n =
      UnitAddTorus.mFourier n w * UnitAddTorus.mFourierCoeff f n := by
  unfold UnitAddTorus.mFourierCoeff
  have hmp := measurePreserving_torus_add_right w
  have hemb : MeasurableEmbedding (fun u : UnitAddTorus (Fin 4) => u + w) :=
    (Homeomorph.addRight w).measurableEmbedding
  have hcomp := hmp.integral_comp hemb (fun v : UnitAddTorus (Fin 4) =>
    UnitAddTorus.mFourier (-n) (v - w) • f v)
  simp only [add_sub_cancel_right] at hcomp
  rw [hcomp]
  have hchar : ∀ v : UnitAddTorus (Fin 4),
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

/-- **4-Torus Parseval Autocorrelation Formula**:
For any measurable set `S ⊆ UnitAddTorus (Fin 4)` and any vector `h ∈ ℝ⁴`, let
`f_ℝ = S.indicator 1 : 𝕋⁴ → ℝ` and `f_ℂ = S.indicator 1 : 𝕋⁴ → ℂ`. Then
`∫ u, f_ℝ u * f_ℝ (u + torusProj ((L + 2)⁻¹ • h))`
`= ∑' n : Fin 4 → ℤ, ‖mFourierCoeff f_ℂ n‖² * cos ⟨freqVec L n, h⟩`. -/
theorem torus_autocorrelation_hasSum (L : ℝ) {S : Set (UnitAddTorus (Fin 4))}
    (hS : MeasurableSet S) (h : Space4) :
    HasSum
      (fun n : Fin 4 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
          Real.cos (inner ℝ (freqVec L n) h))
      (∫ u : UnitAddTorus (Fin 4),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • h))) := by
  let w : UnitAddTorus (Fin 4) := torusProj ((L + 2)⁻¹ • h)
  let fC : UnitAddTorus (Fin 4) → ℂ := S.indicator (fun _ => (1 : ℂ))
  let gC : UnitAddTorus (Fin 4) → ℂ := fun u => fC (u + w)
  have hf_mem : MemLp fC 2 (volume : Measure (UnitAddTorus (Fin 4))) :=
    memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top volume S))
  have hg_mem : MemLp gC 2 (volume : Measure (UnitAddTorus (Fin 4))) := by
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
  have hint_int : Integrable (fun u : UnitAddTorus (Fin 4) => conj (fL2 u) * gL2 u) volume := by
    simpa only [RCLike.inner_apply, mul_comm] using
      (L2.integrable_inner fL2 gL2 : Integrable (fun u => inner ℂ (fL2 u) (gL2 u)) volume)
  rw [← integral_re hint_int] at hparseval
  have hterm : ∀ n : Fin 4 → ℤ,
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
      (∫ u : UnitAddTorus (Fin 4), RCLike.re (conj (fL2 u) * gL2 u)) =
        ∫ u : UnitAddTorus (Fin 4),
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

/-- Zero-mode and norm-square identities for `S.indicator (1 : ℂ)` on `UnitAddTorus (Fin 4)`. -/
theorem mFourierCoeff_indicator_zero {S : Set (UnitAddTorus (Fin 4))} :
    UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) 0 =
      ((∫ u : UnitAddTorus (Fin 4), S.indicator (fun _ => (1 : ℝ)) u : ℝ) : ℂ) := by
  unfold UnitAddTorus.mFourierCoeff
  simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul]
  have heq : (fun u : UnitAddTorus (Fin 4) => S.indicator (fun _ => (1 : ℂ)) u) =
      fun u => ((S.indicator (fun _ => (1 : ℝ)) u : ℝ) : ℂ) := by
    ext u
    by_cases hu : u ∈ S <;> simp [hu]
  rw [heq]
  exact integral_ofReal

theorem hasSum_sq_mFourierCoeff_indicator {S : Set (UnitAddTorus (Fin 4))} (hS : MeasurableSet S) :
    HasSum
      (fun n : Fin 4 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2)
      (∫ u : UnitAddTorus (Fin 4), S.indicator (fun _ => (1 : ℝ)) u) := by
  let fC : UnitAddTorus (Fin 4) → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hf_mem : MemLp fC 2 (volume : Measure (UnitAddTorus (Fin 4))) :=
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
  have hint : (∫ u : UnitAddTorus (Fin 4), ‖fL2 u‖ ^ 2) =
      ∫ u : UnitAddTorus (Fin 4), S.indicator (fun _ => (1 : ℝ)) u := by
    refine integral_congr_ae ?_
    filter_upwards [hf_mem.coeFn_toLp] with u hu
    rw [hu]
    dsimp only [fC]
    by_cases hm : u ∈ S <;> simp [hm]
  rw [hint] at hparseval
  exact hparseval.congr_fun fun n => (hcf n).symm

/-- **4D Isotropic Torus-Rotation Correlation Formula**:
Integrating the 4-torus autocorrelation over `q ∈ quatBall = B⁴ \ {0}` yields
`∫ q in quatBall, ∫ u, f_ℝ u * f_ℝ (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q h))`
`= (volume quatBall).toReal * ∑' n, ‖f̂(n)‖² * omega4 (‖freqVec L n‖ * ‖h‖)`. -/
theorem isotropic_correlation_eq_tsum (L : ℝ) {S : Set (UnitAddTorus (Fin 4))}
    (hS : MeasurableSet S) (h : Space4) :
    (∫ q in quatBall,
      ∫ u : UnitAddTorus (Fin 4),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ))
            (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q h))) =
      (volume quatBall).toReal *
        ∑' n : Fin 4 → ℤ,
          ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
            omega4 (‖freqVec L n‖ * ‖h‖) := by
  let fC : UnitAddTorus (Fin 4) → ℂ := S.indicator (fun _ => (1 : ℂ))
  let w_n : (Fin 4 → ℤ) → ℝ := fun n => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2
  have hw_sum : Summable w_n := (hasSum_sq_mFourierCoeff_indicator hS).summable
  let F : (Fin 4 → ℤ) → Space4 → ℝ := fun n q =>
    w_n n * Real.cos (inner ℝ (freqVec L n) (quatLeftRotMap q h))
  let g : Space4 → ℝ := fun q =>
    ∫ u : UnitAddTorus (Fin 4),
      S.indicator (fun _ => (1 : ℝ)) u *
        S.indicator (fun _ => (1 : ℝ))
          (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q h))
  let μB : Measure Space4 := volume.restrict quatBall
  have hμB_fin : IsFiniteMeasure μB := ⟨by simp [μB, volume_quatBall_lt_top]⟩
  have hF_meas : ∀ n : Fin 4 → ℤ, AEStronglyMeasurable (F n) μB := by
    intro n
    have hm : Measurable (F n) :=
      measurable_const.mul
        (Real.continuous_cos.measurable.comp
          ((continuous_const.inner continuous_id).measurable.comp
            (measurable_quatLeftRotMap_const h)))
    exact hm.aestronglyMeasurable
  have h_bound : ∀ n : Fin 4 → ℤ, ∀ᵐ q ∂μB, ‖F n q‖ ≤ w_n n := by
    intro n
    refine Filter.Eventually.of_forall fun q => ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
  have bound_summable : ∀ᵐ _ ∂μB, Summable w_n := Filter.Eventually.of_forall fun _ => hw_sum
  have bound_integrable : Integrable (fun _ : Space4 => ∑' n, w_n n) μB :=
    integrable_const _
  have h_lim : ∀ᵐ q ∂μB, HasSum (fun n => F n q) (g q) :=
    Filter.Eventually.of_forall fun q => torus_autocorrelation_hasSum L hS (quatLeftRotMap q h)
  have hhasSum :=
    MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun n _ => w_n n) hF_meas h_bound bound_summable bound_integrable h_lim
  have hterm_int : ∀ n : Fin 4 → ℤ,
      (∫ q, F n q ∂μB) =
        (volume quatBall).toReal * (w_n n * omega4 (‖freqVec L n‖ * ‖h‖)) := by
    intro n
    dsimp only [F, μB]
    rw [MeasureTheory.integral_const_mul, setIntegral_cos_inner_quatLeftRotMap (freqVec L n) h]
    ring
  simp_rw [hterm_int] at hhasSum
  rw [← hhasSum.tsum_eq, tsum_mul_left]

/-- Pointwise-valid quadratic configuration inequality on unit-distance-avoiding occupations in `ℝ⁴`.
Unifies general Boolean quadric cuts (which hold for all `x : Fin arity → Bool`) and rooted
unit-distance graph independence cuts such as the 121-point centered 600-cell shell inequality. -/
structure ValidAvoidingCut where
  arity : ℕ
  pts : Fin arity → Space4
  coeff : Fin arity → Fin arity → ℝ
  weight : ℝ
  weight_nonneg : 0 ≤ weight
  pointwise_nonneg : ∀ x : Fin arity → Bool,
    (∀ i j : Fin arity, x i = true → x j = true → dist (pts i) (pts j) ≠ 1) →
    0 ≤ ∑ i : Fin arity, ∑ j : Fin arity,
      if x i && x j then coeff i j else 0

/-- Radial spectral response of a configuration cut at radial frequency `t`. -/
def ValidAvoidingCut.response (C : ValidAvoidingCut) (t : ℝ) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity,
    C.coeff i j * omega4 (‖C.pts j - C.pts i‖ * t)

theorem ValidAvoidingCut.abs_response_le (C : ValidAvoidingCut) (t : ℝ) :
    |C.response t| ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j| := by
  unfold ValidAvoidingCut.response
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_omega4_le_one _)

/-- The 4D dual spectral profile `H(t)` of a radial dual certificate `(B, a, d, cuts)`:
`H(t) = B + a * Ω₄(t) + 2 * d * J₂(t) - ∑_C w_C * R_C(t)`. -/
def dualProfile (B a d : ℝ) (cuts : List ValidAvoidingCut) (t : ℝ) : ℝ :=
  B + a * omega4 t + 2 * d * besselJ 2 t -
    (cuts.map fun C => C.weight * C.response t).sum

theorem abs_dualProfile_le (B a d : ℝ) (cuts : List ValidAvoidingCut) (t : ℝ) :
    |dualProfile B a d cuts t| ≤
      |B| + |a| + |2 * d| +
        (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum := by
  unfold dualProfile
  have h1 : |B + a * omega4 t + 2 * d * besselJ 2 t| ≤ |B| + |a| + |2 * d| := by
    have ha : |a * omega4 t| ≤ |a| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_omega4_le_one _)
    have hd : |2 * d * besselJ 2 t| ≤ |2 * d| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_besselJ_le_one 2 _)
    calc |B + a * omega4 t + 2 * d * besselJ 2 t|
      _ ≤ |B + a * omega4 t| + |2 * d * besselJ 2 t| := abs_add_le _ _
      _ ≤ |B| + |a * omega4 t| + |2 * d * besselJ 2 t| := by gcongr; exact abs_add_le _ _
      _ ≤ |B| + |a| + |2 * d| := by linarith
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
  calc |B + a * omega4 t + 2 * d * besselJ 2 t - (cuts.map fun C => C.weight * C.response t).sum|
    _ ≤ |B + a * omega4 t + 2 * d * besselJ 2 t| +
          |(cuts.map fun C => C.weight * C.response t).sum| := abs_sub _ _
    _ ≤ |B| + |a| + |2 * d| +
          (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum :=
        add_le_add h1 h2

/-- Spectral nonnegativity of any valid unit-distance-avoiding cut averaged over random translations
and unit-quaternion rotations on `S = scaledTorusSet L K ⊆ (ℝ / ℤ)⁴`. -/
theorem validAvoidingCut_spectral_nonneg {L η : ℝ} (hL : 0 < L) (hη_pos : 0 < η) (hη_lt : η < 1 / 2)
    {K : Set Space4} (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L)
    (hK_gap : ∀ ⦃x : Space4⦄, x ∈ K → ∀ ⦃y : Space4⦄, y ∈ K →
      dist x y ∉ Set.Ioo (1 - η) (1 + η))
    (C : ValidAvoidingCut) :
    0 ≤ ∑' n : Fin 4 → ℤ,
      ‖UnitAddTorus.mFourierCoeff ((scaledTorusSet L K).indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
        C.response ‖freqVec L n‖ := by
  let S : Set (UnitAddTorus (Fin 4)) := scaledTorusSet L K
  have hS : MeasurableSet S := measurableSet_scaledTorusSet L hK_comp
  let fR : UnitAddTorus (Fin 4) → ℝ := S.indicator (fun _ => (1 : ℝ))
  let fC : UnitAddTorus (Fin 4) → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hfR_meas : Measurable fR := measurable_const.indicator hS
  have h1_mem_gap : (1 : ℝ) ∈ Set.Ioo (1 - η) (1 + η) := ⟨by linarith, by linarith⟩
  -- For fixed `q ∈ quatBall`, integrate the pointwise inequality over `u ∈ 𝕋⁴`.
  have htorus_nonneg : ∀ q ∈ quatBall,
      0 ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity,
        C.coeff i j *
          ∫ u : UnitAddTorus (Fin 4),
            fR u * fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j - C.pts i))) := by
    intro q hq
    have hq_ne : q ≠ 0 := hq.2
    have hpt : ∀ u : UnitAddTorus (Fin 4),
        0 ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity,
          C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i))) *
              fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j)))) := by
      intro u
      classical
      let x : Fin C.arity → Bool := fun i =>
        decide (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i)) ∈ S)
      have havoid_x : ∀ i j : Fin C.arity, x i = true → x j = true → dist (C.pts i) (C.pts j) ≠ 1 := by
        intro i j hxi hxj hdist1
        have hiS : u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i)) ∈ S :=
          of_decide_eq_true hxi
        have hjS : u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j)) ∈ S :=
          of_decide_eq_true hxj
        let hvec : Space4 := quatLeftRotMap q (C.pts j - C.pts i)
        have hh_norm : ‖hvec‖ = 1 := by
          dsimp only [hvec]
          rw [quatLeftRotMap_norm hq_ne, ← dist_eq_norm, dist_comm, hdist1]
        have hh_gap : ‖hvec‖ ∈ Set.Ioo (1 - η) (1 + η) := hh_norm.symm ▸ h1_mem_gap
        have hnot := scaledTorusSet_disjoint_shift hL hη_lt hK_cube hK_gap hh_gap hiS
        have hshift_eq :
            (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i))) +
              torusProj ((L + 2)⁻¹ • hvec) =
            u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j)) := by
          dsimp only [hvec]
          rw [quatLeftRotMap_sub, smul_sub, torusProj_sub]
          abel
        rw [hshift_eq] at hnot
        exact hnot hjS
      have hval : ∀ i j : Fin C.arity,
          C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i))) *
              fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j)))) =
          (if x i && x j then C.coeff i j else 0) := by
        intro i j
        dsimp only [fR, x]
        by_cases hi : u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i)) ∈ S <;>
          by_cases hj : u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j)) ∈ S <;>
          simp [hi, hj]
      simp_rw [hval]
      exact C.pointwise_nonneg x havoid_x
    have hint_pair : ∀ i j : Fin C.arity,
        Integrable (fun u : UnitAddTorus (Fin 4) =>
          C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i))) *
              fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j))))) volume := by
      intro i j
      have hm1 : Measurable (fun u => fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i)))) :=
        hfR_meas.comp (continuous_id.add continuous_const).measurable
      have hm2 : Measurable (fun u => fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j)))) :=
        hfR_meas.comp (continuous_id.add continuous_const).measurable
      have hm : Measurable (fun u => C.coeff i j *
          (fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i))) *
            fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j))))) :=
        measurable_const.mul (hm1.mul hm2)
      refine Integrable.of_bound hm.aestronglyMeasurable |C.coeff i j|
        (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hb1 : |fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i)))| ≤ 1 := by
        dsimp only [fR]; by_cases h1 : u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i)) ∈ S <;> simp [h1]
      have hb2 : |fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j)))| ≤ 1 := by
        dsimp only [fR]; by_cases h2 : u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j)) ∈ S <;> simp [h2]
      have hb12 : |fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i))) *
          fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j)))| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg (fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i))))]
      exact mul_le_of_le_one_right (abs_nonneg _) hb12
    have hint_outer : ∀ i : Fin C.arity,
        Integrable (fun u : UnitAddTorus (Fin 4) =>
          ∑ j : Fin C.arity, C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i))) *
              fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j))))) volume :=
      fun i => integrable_finsetSum _ fun j _ => hint_pair i j
    have h0 : 0 ≤ ∫ u : UnitAddTorus (Fin 4),
        ∑ i : Fin C.arity, ∑ j : Fin C.arity,
          C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i))) *
              fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j)))) :=
      integral_nonneg hpt
    rw [integral_finsetSum _ fun i _ => hint_outer i] at h0
    have hshift : ∀ i j : Fin C.arity,
        (∫ u : UnitAddTorus (Fin 4),
          C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i))) *
              fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j))))) =
        C.coeff i j *
          ∫ v : UnitAddTorus (Fin 4),
            fR v * fR (v + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j - C.pts i))) := by
      intro i j
      rw [integral_const_mul]
      congr 1
      let wi : UnitAddTorus (Fin 4) := torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i))
      have hmp := measurePreserving_torus_add_right wi
      have hemb : MeasurableEmbedding (fun u : UnitAddTorus (Fin 4) => u + wi) :=
        (Homeomorph.addRight wi).measurableEmbedding
      have hdiff : ∀ v : UnitAddTorus (Fin 4),
          (v - wi) + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j)) =
            v + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j - C.pts i)) := by
        intro v
        rw [quatLeftRotMap_sub, smul_sub, torusProj_sub]
        dsimp only [wi]
        abel
      have hcomp := hmp.integral_comp hemb (fun v : UnitAddTorus (Fin 4) =>
        fR v * fR ((v - wi) + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j))))
      have hcomp' :
          (∫ x : UnitAddTorus (Fin 4),
            fR (x + wi) * fR (x + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j)))) =
          ∫ y : UnitAddTorus (Fin 4),
            fR y * fR ((y - wi) + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j))) := by
        convert hcomp using 2
        ext x
        rw [add_sub_cancel_right]
      dsimp only [wi] at hcomp' hdiff
      rw [hcomp']
      simp_rw [hdiff]
    refine h0.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint_pair i j]
    exact Finset.sum_congr rfl fun j _ => hshift i j
  have hint_q_pair : ∀ i j : Fin C.arity,
      IntegrableOn (fun q : Space4 =>
        C.coeff i j *
          ∫ u : UnitAddTorus (Fin 4),
            fR u * fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j - C.pts i))))
        quatBall volume := by
    intro i j
    let μB : Measure Space4 := volume.restrict quatBall
    have hμB_fin : IsFiniteMeasure μB := ⟨by simp [μB, volume_quatBall_lt_top]⟩
    let Φ : Space4 × UnitAddTorus (Fin 4) → ℝ := fun p =>
      fR p.2 * fR (p.2 + torusProj ((L + 2)⁻¹ • quatLeftRotMap p.1 (C.pts j - C.pts i)))
    have hΦ_meas : Measurable Φ := by
      have hm_shift : Measurable (fun p : Space4 × UnitAddTorus (Fin 4) =>
          p.2 + torusProj ((L + 2)⁻¹ • quatLeftRotMap p.1 (C.pts j - C.pts i))) :=
        measurable_snd.add
          (continuous_torusProj.measurable.comp
            ((continuous_const_smul ((L + 2)⁻¹)).measurable.comp
              ((measurable_quatLeftRotMap_const (C.pts j - C.pts i)).comp measurable_fst)))
      exact (hfR_meas.comp measurable_snd).mul (hfR_meas.comp hm_shift)
    have hΦ_int : Integrable Φ (μB.prod volume) := by
      refine Integrable.of_bound hΦ_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [Φ, fR]
      by_cases h1 : p.2 ∈ S <;>
        by_cases h2 : p.2 + torusProj ((L + 2)⁻¹ • quatLeftRotMap p.1 (C.pts j - C.pts i)) ∈ S <;>
        simp [h1, h2]
    exact (hΦ_int.integral_prod_left).const_mul (C.coeff i j)
  have hint_q_outer : ∀ i : Fin C.arity,
      IntegrableOn (fun q : Space4 =>
        ∑ j : Fin C.arity, C.coeff i j *
          ∫ u : UnitAddTorus (Fin 4),
            fR u * fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j - C.pts i))))
        quatBall volume :=
    fun i => integrable_finsetSum _ fun j _ => hint_q_pair i j
  have hQ0 : 0 ≤ ∫ q in quatBall,
      ∑ i : Fin C.arity, ∑ j : Fin C.arity,
        C.coeff i j *
          ∫ u : UnitAddTorus (Fin 4),
            fR u * fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j - C.pts i))) :=
    setIntegral_nonneg measurableSet_quatBall htorus_nonneg
  rw [integral_finsetSum _ fun i _ => hint_q_outer i] at hQ0
  have hQ_eval :
      (∑ i : Fin C.arity,
        ∫ q in quatBall,
          ∑ j : Fin C.arity, C.coeff i j *
            ∫ u : UnitAddTorus (Fin 4),
              fR u * fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j - C.pts i)))) =
      (volume quatBall).toReal *
        ∑' n : Fin 4 → ℤ,
          ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 * C.response ‖freqVec L n‖ := by
    have hw_sum : Summable (fun n : Fin 4 → ℤ => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2) :=
      (hasSum_sq_mFourierCoeff_indicator hS).summable
    have hpair_sum : ∀ i j : Fin C.arity,
        Summable (fun n : Fin 4 → ℤ =>
          C.coeff i j * (‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
            omega4 (‖freqVec L n‖ * ‖C.pts j - C.pts i‖))) := by
      intro i j
      refine Summable.mul_left (C.coeff i j) ?_
      refine Summable.of_norm_bounded hw_sum fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) (abs_omega4_le_one _)
    calc (∑ i : Fin C.arity,
          ∫ q in quatBall,
            ∑ j : Fin C.arity, C.coeff i j *
              ∫ u : UnitAddTorus (Fin 4),
                fR u * fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j - C.pts i))))
      _ = ∑ i : Fin C.arity, ∑ j : Fin C.arity,
            C.coeff i j *
              ∫ q in quatBall, ∫ u : UnitAddTorus (Fin 4),
                fR u * fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j - C.pts i))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => hint_q_pair i j]
          refine Finset.sum_congr rfl fun j _ => ?_
          exact integral_const_mul (C.coeff i j) _
      _ = (volume quatBall).toReal *
            ∑ i : Fin C.arity, ∑ j : Fin C.arity,
              ∑' n : Fin 4 → ℤ,
                C.coeff i j * (‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
                  omega4 (‖freqVec L n‖ * ‖C.pts j - C.pts i‖)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [fR, fC]
          rw [isotropic_correlation_eq_tsum L hS (C.pts j - C.pts i)]
          have hmul_eq :
              C.coeff i j *
                ((volume quatBall).toReal *
                  ∑' (n : Fin 4 → ℤ),
                    ‖UnitAddTorus.mFourierCoeff (S.indicator fun _ => (1 : ℂ)) n‖ ^ 2 *
                      omega4 (‖freqVec L n‖ * ‖C.pts j - C.pts i‖)) =
              (volume quatBall).toReal *
                (C.coeff i j *
                  ∑' (n : Fin 4 → ℤ),
                    ‖UnitAddTorus.mFourierCoeff (S.indicator fun _ => (1 : ℂ)) n‖ ^ 2 *
                      omega4 (‖freqVec L n‖ * ‖C.pts j - C.pts i‖)) := by ring
          rw [hmul_eq]
          congr 1
          rw [← tsum_mul_left]
      _ = (volume quatBall).toReal *
            ∑' n : Fin 4 → ℤ,
              ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 * C.response ‖freqVec L n‖ := by
          congr 1
          have hinner_tsum : ∀ i : Fin C.arity,
              (∑ j : Fin C.arity,
                ∑' n : Fin 4 → ℤ,
                  C.coeff i j * (‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
                    omega4 (‖freqVec L n‖ * ‖C.pts j - C.pts i‖))) =
              ∑' n : Fin 4 → ℤ,
                ∑ j : Fin C.arity,
                  C.coeff i j * (‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
                    omega4 (‖freqVec L n‖ * ‖C.pts j - C.pts i‖)) :=
            fun i => (Summable.tsum_finsetSum fun j _ => hpair_sum i j).symm
          simp_rw [hinner_tsum]
          rw [← Summable.tsum_finsetSum fun i _ =>
            summable_sum fun j _ => hpair_sum i j]
          refine tsum_congr fun n => ?_
          unfold ValidAvoidingCut.response
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [fC]
          rw [mul_comm ‖C.pts j - C.pts i‖ ‖freqVec L n‖]
          ring
  rw [hQ_eval] at hQ0
  exact nonneg_of_mul_nonneg_right hQ0 volume_quatBall_toReal_pos

/-- **Master Spectral Dual Bound for Compact Unit-Distance-Avoiding Sets in `ℝ⁴`**:
If `(B, a, d, cuts)` satisfies `0 ≤ B`, `1 ≤ dualProfile B a d cuts 0`, and
`∀ t > 0, 0 ≤ dualProfile B a d cuts t`, then every compact unit-distance-avoiding set
`K ⊆ centeredCube L` (`L > 0`) satisfies `(volume K).toReal ≤ B * (L + 2)⁴`. -/
theorem compact_volume_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (a d : ℝ)
    (cuts : List ValidAvoidingCut)
    (h_zero : 1 ≤ dualProfile B a d cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B a d cuts t)
    {L : ℝ} (hL : 0 < L) {K : Set Space4}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L) (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ B * (L + 2) ^ 4 := by
  obtain ⟨η, hη_pos, hη_lt, hK_gap⟩ := exists_thickened_unit_distance_gap hK_comp hK_avoid
  let S : Set (UnitAddTorus (Fin 4)) := scaledTorusSet L K
  have hS_meas : MeasurableSet S := measurableSet_scaledTorusSet L hK_comp
  let fR : UnitAddTorus (Fin 4) → ℝ := S.indicator (fun _ => (1 : ℝ))
  let fC : UnitAddTorus (Fin 4) → ℂ := S.indicator (fun _ => (1 : ℂ))
  let δ : ℝ := ∫ u : UnitAddTorus (Fin 4), fR u
  have hδ_eq : δ = (volume K).toReal / (L + 2) ^ 4 :=
    integral_indicator_scaledTorusSet hL hK_comp hK_cube
  have hδ_nn : 0 ≤ δ := by
    rw [hδ_eq]
    exact div_nonneg ENNReal.toReal_nonneg (pow_nonneg (by linarith) 4)
  let w_n : (Fin 4 → ℤ) → ℝ := fun n => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2
  have hw_hasSum : HasSum w_n δ := hasSum_sq_mFourierCoeff_indicator hS_meas
  have hw_sum : Summable w_n := hw_hasSum.summable
  have hw_zero : w_n 0 = δ ^ 2 := by
    dsimp only [w_n, fC, fR, δ]
    rw [mFourierCoeff_indicator_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- 1. Thickened radial vanishing: for every `ρ ∈ (1 - η, 1 + η)`, `∑' n, w_n n * omega4 (‖ξ(n)‖ * ρ) = 0`.
  have h_radial_zero : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : Fin 4 → ℤ, w_n n * omega4 (‖freqVec L n‖ * ρ)) = 0 := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := by linarith [hρ.1, hη_lt]
    let hvec : Space4 := ρ • e0
    have hh_norm : ‖hvec‖ = ρ := by
      dsimp only [hvec]
      rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_pos hρ_pos]
    have hiso := isotropic_correlation_eq_tsum L hS_meas hvec
    rw [hh_norm] at hiso
    have h_lhs_zero :
        (∫ q in quatBall,
          ∫ u : UnitAddTorus (Fin 4),
            fR u * fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q hvec))) = 0 := by
      have h0 : ∀ q ∈ quatBall,
          (∫ u : UnitAddTorus (Fin 4),
            fR u * fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q hvec))) = 0 := by
        intro q hq
        have hrot_norm : ‖quatLeftRotMap q hvec‖ = ρ := by
          rw [quatLeftRotMap_norm hq.2, hh_norm]
        have hrot_mem : ‖quatLeftRotMap q hvec‖ ∈ Set.Ioo (1 - η) (1 + η) :=
          hrot_norm.symm ▸ hρ
        have hpt0 : ∀ u : UnitAddTorus (Fin 4),
            fR u * fR (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q hvec)) = 0 := by
          intro u
          dsimp only [fR]
          by_cases hu : u ∈ S
          · have hnot := scaledTorusSet_disjoint_shift hL hη_lt hK_cube hK_gap hrot_mem hu
            rw [Set.indicator_of_notMem hnot, mul_zero]
          · rw [Set.indicator_of_notMem hu, zero_mul]
        simp_rw [hpt0]
        simp
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_quatBall h0]
      simp
    rw [h_lhs_zero] at hiso
    exact (mul_eq_zero.mp hiso.symm).resolve_left volume_quatBall_toReal_pos.ne'
  -- Unit-distance Fourier constraint (`ρ = 1`): `∑' n, w_n n * omega4 ‖freqVec L n‖ = 0`.
  have h_unit_zero : (∑' n : Fin 4 → ℤ, w_n n * omega4 ‖freqVec L n‖) = 0 := by
    have h1 : (1 : ℝ) ∈ Set.Ioo (1 - η) (1 + η) := ⟨by linarith, by linarith⟩
    simpa using h_radial_zero 1 h1
  -- 2. Davies's 4D radial-derivative Fourier constraint: `∑' n, w_n n * (2 * besselJ 2 ‖freqVec L n‖) = 0`.
  have h_j2_zero : (∑' n : Fin 4 → ℤ, w_n n * (2 * besselJ 2 ‖freqVec L n‖)) = 0 := by
    let 𝓕 : Filter ℝ := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    have : 𝓕.NeBot := nhdsWithin_Ioi_neBot le_rfl
    let dq : ℝ → (Fin 4 → ℤ) → ℝ := fun ε n =>
      w_n n * ((omega4 ((1 + ε) * ‖freqVec L n‖) - omega4 ‖freqVec L n‖) / ε)
    let lim_fn : (Fin 4 → ℤ) → ℝ := fun n =>
      w_n n * (-2 * besselJ 2 ‖freqVec L n‖)
    have h_bound_sum : Summable (fun n : Fin 4 → ℤ => 2 * w_n n) := hw_sum.mul_left 2
    have h_pt_lim : ∀ n : Fin 4 → ℤ, Tendsto (fun ε : ℝ => dq ε n) 𝓕 (nhds (lim_fn n)) := by
      intro n
      have hderiv1 := hasDerivAt_omega4_scale ‖freqVec L n‖ one_ne_zero
      rw [one_mul, div_one] at hderiv1
      have hslope : Tendsto
          (fun ε : ℝ => (omega4 ((1 + ε) * ‖freqVec L n‖) - omega4 (1 * ‖freqVec L n‖)) / ε)
          (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
          (nhds (-2 * besselJ 2 ‖freqVec L n‖)) := by
        simpa [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul, div_eq_inv_mul, mul_comm] using hderiv1
      rw [one_mul] at hslope
      have hsub : Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ := fun x hx => ne_of_gt hx
      have hslope_Ioi := hslope.mono_left (nhdsWithin_mono 0 hsub)
      exact tendsto_const_nhds.mul hslope_Ioi
    have h_dom : ∀ᶠ ε : ℝ in 𝓕, ∀ n : Fin 4 → ℤ, ‖dq ε n‖ ≤ 2 * w_n n := by
      filter_upwards [self_mem_nhdsWithin] with ε hε n
      have hε_pos : 0 < ε := hε
      dsimp only [dq]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm 2 (w_n n)]
      exact mul_le_mul_of_nonneg_left (abs_omega4_diff_quotient_le _ hε_pos) (sq_nonneg _)
    have htend_tsum : Tendsto (fun ε : ℝ => ∑' n : Fin 4 → ℤ, dq ε n) 𝓕
        (nhds (∑' n : Fin 4 → ℤ, lim_fn n)) :=
      tendsto_tsum_of_dominated_convergence h_bound_sum h_pt_lim h_dom
    have hev_zero : (fun ε : ℝ => ∑' n : Fin 4 → ℤ, dq ε n) =ᶠ[𝓕] (fun _ => (0 : ℝ)) := by
      have hmem_η : Set.Ioo (0 : ℝ) η ∈ 𝓕 :=
        Ioo_mem_nhdsGT hη_pos
      filter_upwards [hmem_η] with ε hε
      have h1ε : 1 + ε ∈ Set.Ioo (1 - η) (1 + η) := ⟨by linarith [hε.1], by linarith [hε.2]⟩
      have hsum1 : Summable (fun n : Fin 4 → ℤ => w_n n * omega4 ((1 + ε) * ‖freqVec L n‖)) := by
        refine Summable.of_norm_bounded hw_sum fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_right (sq_nonneg _) (abs_omega4_le_one _)
      have hsum0 : Summable (fun n : Fin 4 → ℤ => w_n n * omega4 ‖freqVec L n‖) := by
        refine Summable.of_norm_bounded hw_sum fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_right (sq_nonneg _) (abs_omega4_le_one _)
      have hrew : (fun n : Fin 4 → ℤ => dq ε n) =
          fun n => (w_n n * omega4 ((1 + ε) * ‖freqVec L n‖) - w_n n * omega4 ‖freqVec L n‖) * ε⁻¹ := by
        ext n; dsimp only [dq]; ring
      rw [hrew, tsum_mul_right, Summable.tsum_sub hsum1 hsum0]
      have hcomm : (fun n : Fin 4 → ℤ => w_n n * omega4 ((1 + ε) * ‖freqVec L n‖)) =
          fun n => w_n n * omega4 (‖freqVec L n‖ * (1 + ε)) := by
        ext n; rw [mul_comm (1 + ε)]
      rw [hcomm, h_radial_zero (1 + ε) h1ε, h_unit_zero, sub_self, zero_mul]
    have htend0 : Tendsto (fun ε : ℝ => ∑' n : Fin 4 → ℤ, dq ε n) 𝓕 (nhds 0) :=
      tendsto_const_nhds.congr' hev_zero.symm
    have hdiff_zero : (∑' n : Fin 4 → ℤ, lim_fn n) = 0 :=
      tendsto_nhds_unique htend_tsum htend0
    have hneg_eq : (fun n : Fin 4 → ℤ => w_n n * (2 * besselJ 2 ‖freqVec L n‖)) =
        fun n => -(lim_fn n) := by
      ext n; dsimp only [lim_fn]; ring
    rw [hneg_eq, tsum_neg, hdiff_zero, neg_zero]
  -- 3. Evaluate `∑' n, w_n n * dualProfile B a d cuts ‖freqVec L n‖` from above and below.
  let M_prof : ℝ := |B| + |a| + |2 * d| +
    (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum
  have hsum_prof : Summable (fun n : Fin 4 → ℤ =>
      w_n n * dualProfile B a d cuts ‖freqVec L n‖) := by
    refine Summable.of_norm_bounded (hw_sum.mul_right M_prof) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_dualProfile_le B a d cuts ‖freqVec L n‖) (sq_nonneg _)
  have h_lower : δ ^ 2 ≤ ∑' n : Fin 4 → ℤ, w_n n * dualProfile B a d cuts ‖freqVec L n‖ := by
    have hterm_nn : ∀ n : Fin 4 → ℤ,
        0 ≤ w_n n * dualProfile B a d cuts ‖freqVec L n‖ := by
      intro n
      by_cases hn : n = 0
      · subst hn
        rw [freqVec_zero, norm_zero]
        exact mul_nonneg (sq_nonneg _) (zero_le_one.trans h_zero)
      · exact mul_nonneg (sq_nonneg _) (h_pos ‖freqVec L n‖ (norm_freqVec_pos hL hn))
    have h0_le := Summable.le_tsum hsum_prof 0 (fun n _ => hterm_nn n)
    rw [freqVec_zero, norm_zero, hw_zero] at h0_le
    nlinarith [sq_nonneg δ, h_zero, h0_le]
  have hcuts_nonneg : ∀ cs : List ValidAvoidingCut,
      0 ≤ ∑' n : Fin 4 → ℤ,
        w_n n * (cs.map fun C => C.weight * C.response ‖freqVec L n‖).sum := by
    intro cs
    induction cs with
    | nil => simp
    | cons C rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hMC : Summable (fun n : Fin 4 → ℤ =>
          w_n n * (C.weight * C.response ‖freqVec L n‖)) := by
        let BC : ℝ := C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|
        refine Summable.of_norm_bounded (hw_sum.mul_right BC) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul,
          abs_of_nonneg C.weight_nonneg]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (C.abs_response_le _) C.weight_nonneg) (sq_nonneg _)
      have hMrest : Summable (fun n : Fin 4 → ℤ =>
          w_n n * (rest.map fun D => D.weight * D.response ‖freqVec L n‖).sum) := by
        let Brest : ℝ :=
          (rest.map fun D => D.weight * ∑ i : Fin D.arity, ∑ j : Fin D.arity, |D.coeff i j|).sum
        refine Summable.of_norm_bounded (hw_sum.mul_right Brest) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have := abs_dualProfile_le 0 0 0 rest ‖freqVec L n‖
        simpa [dualProfile, Brest] using this
      have hsplit : (fun n : Fin 4 → ℤ =>
          w_n n * (C.weight * C.response ‖freqVec L n‖ +
            (rest.map fun D => D.weight * D.response ‖freqVec L n‖).sum)) =
          fun n => w_n n * (C.weight * C.response ‖freqVec L n‖) +
            w_n n * (rest.map fun D => D.weight * D.response ‖freqVec L n‖).sum := by
        ext n; ring
      rw [hsplit, Summable.tsum_add hMC hMrest]
      have hC0 : 0 ≤ ∑' n : Fin 4 → ℤ, w_n n * (C.weight * C.response ‖freqVec L n‖) := by
        have hmul : (fun n : Fin 4 → ℤ => w_n n * (C.weight * C.response ‖freqVec L n‖)) =
            fun n => C.weight * (w_n n * C.response ‖freqVec L n‖) := by ext n; ring
        rw [hmul, tsum_mul_left]
        exact mul_nonneg C.weight_nonneg
          (validAvoidingCut_spectral_nonneg hL hη_pos hη_lt hK_comp hK_cube hK_gap C)
      linarith
  have h_upper : (∑' n : Fin 4 → ℤ, w_n n * dualProfile B a d cuts ‖freqVec L n‖) ≤ B * δ := by
    have hsum_B : Summable (fun n : Fin 4 → ℤ => w_n n * B) := hw_sum.mul_right B
    have hsum_a : Summable (fun n : Fin 4 → ℤ => w_n n * (a * omega4 ‖freqVec L n‖)) := by
      refine Summable.of_norm_bounded (hw_sum.mul_right |a|) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg _) (abs_omega4_le_one _)) (sq_nonneg _)
    have hsum_d : Summable (fun n : Fin 4 → ℤ => w_n n * (2 * d * besselJ 2 ‖freqVec L n‖)) := by
      refine Summable.of_norm_bounded (hw_sum.mul_right |2 * d|) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg _) (abs_besselJ_le_one 2 _)) (sq_nonneg _)
    have hsum_cuts : Summable (fun n : Fin 4 → ℤ =>
        w_n n * (cuts.map fun C => C.weight * C.response ‖freqVec L n‖).sum) := by
      let Bc : ℝ :=
        (cuts.map fun D => D.weight * ∑ i : Fin D.arity, ∑ j : Fin D.arity, |D.coeff i j|).sum
      refine Summable.of_norm_bounded (hw_sum.mul_right Bc) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have := abs_dualProfile_le 0 0 0 cuts ‖freqVec L n‖
      simpa [dualProfile, Bc] using this
    have hexpand : (fun n : Fin 4 → ℤ => w_n n * dualProfile B a d cuts ‖freqVec L n‖) =
        fun n => ((w_n n * B + w_n n * (a * omega4 ‖freqVec L n‖)) +
          w_n n * (2 * d * besselJ 2 ‖freqVec L n‖)) -
          w_n n * (cuts.map fun C => C.weight * C.response ‖freqVec L n‖).sum := by
      ext n; unfold dualProfile; ring
    rw [hexpand,
      Summable.tsum_sub ((hsum_B.add hsum_a).add hsum_d) hsum_cuts,
      Summable.tsum_add (hsum_B.add hsum_a) hsum_d,
      Summable.tsum_add hsum_B hsum_a]
    have hB_eval : (∑' n : Fin 4 → ℤ, w_n n * B) = B * δ := by
      have : (fun n : Fin 4 → ℤ => w_n n * B) = fun n => B * w_n n := by ext n; ring
      rw [this, tsum_mul_left, hw_hasSum.tsum_eq]
    have ha_eval : (∑' n : Fin 4 → ℤ, w_n n * (a * omega4 ‖freqVec L n‖)) = 0 := by
      have : (fun n : Fin 4 → ℤ => w_n n * (a * omega4 ‖freqVec L n‖)) =
          fun n => a * (w_n n * omega4 ‖freqVec L n‖) := by ext n; ring
      rw [this, tsum_mul_left, h_unit_zero, mul_zero]
    have hd_eval : (∑' n : Fin 4 → ℤ, w_n n * (2 * d * besselJ 2 ‖freqVec L n‖)) = 0 := by
      have : (fun n : Fin 4 → ℤ => w_n n * (2 * d * besselJ 2 ‖freqVec L n‖)) =
          fun n => d * (w_n n * (2 * besselJ 2 ‖freqVec L n‖)) := by ext n; ring
      rw [this, tsum_mul_left, h_j2_zero, mul_zero]
    rw [hB_eval, ha_eval, hd_eval]
    linarith [hcuts_nonneg cuts]
  -- 4. Conclude `δ ≤ B`, hence `(volume K).toReal ≤ B * (L + 2)⁴`.
  have hδ2_le : δ ^ 2 ≤ B * δ := h_lower.trans h_upper
  have hδ_le_B : δ ≤ B := by
    rcases eq_or_lt_of_le hδ_nn with h0 | hpos
    · rw [← h0]; exact hB
    · nlinarith
  have hP4 : 0 < (L + 2) ^ 4 := pow_pos (by linarith) 4
  rw [hδ_eq, div_le_iff₀ hP4] at hδ_le_B
  exact hδ_le_B

/-- **Supreme 4D Unit-Distance-Avoiding Density Bound from a Radial Dual Profile**:
If `(B, a, d, cuts)` satisfies `0 ≤ B`, `1 ≤ dualProfile B a d cuts 0`, and
`∀ t > 0, 0 ≤ dualProfile B a d cuts t`, then every Lebesgue-measurable unit-distance-avoiding
set `A ⊆ ℝ⁴` satisfies `upperCubeDensity A ≤ B`, and `unitDistanceSupremeDensity ≤ B`. -/
theorem upperCubeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (a d : ℝ)
    (cuts : List ValidAvoidingCut)
    (h_zero : 1 ≤ dualProfile B a d cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B a d cuts t)
    {A : Set Space4} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  upperCubeDensity_le_of_compact_volume_bound
    (fun hL _ hK_comp hK_cube hK_avoid =>
      compact_volume_le_of_dualProfile hB a d cuts h_zero h_pos hL hK_comp hK_cube hK_avoid)
    hA_meas hA_avoid

theorem unitDistanceSupremeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (a d : ℝ)
    (cuts : List ValidAvoidingCut)
    (h_zero : 1 ≤ dualProfile B a d cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B a d cuts t) :
    unitDistanceSupremeDensity ≤ B :=
  unitDistanceSupremeDensity_le_of_compact_volume_bound
    (fun hL _ hK_comp hK_cube hK_avoid =>
      compact_volume_le_of_dualProfile hB a d cuts h_zero h_pos hL hK_comp hK_cube hK_avoid)

end

end TruthMines.UnitDistanceDensity4D
