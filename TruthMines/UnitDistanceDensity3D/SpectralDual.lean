import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TruthMines.UnitDistanceDensity3D.Periodization
import TruthMines.UnitDistanceDensity3D.RotationalAverage

/-!
# Torus Parseval Identity, Radial-Derivative Constraint, and Dual Density Synthesis

For a compact unit-distance-avoiding set `K ⊆ centeredCube L` (`L > 0`) embedded into
`S = scaledTorusSet L K ⊆ UnitAddTorus (Fin 3)` with density `δ = (volume K).toReal / (L + 2)³`:

1. Applying Parseval's inner-product identity (`UnitAddTorus.hasSum_prod_mFourierCoeff`) to the
   indicator `f = S.indicator 1` and its translate `u ↦ f (u + torusProj ((L + 2)⁻¹ • h))` gives
   `∫ u, f_ℝ u * f_ℝ (u + torusProj ((L + 2)⁻¹ • h)) = ∑' n, ‖f̂(n)‖² cos ⟨ξ(n), h⟩`,
   where `ξ(n) = (2π / (L + 2)) • n ∈ ℝ³`.
2. Integrating over quaternion rotations `q ∈ quatBall = B⁴ \ {0}` via
   `setIntegral_cos_inner_quatRotMap` gives the isotropic correlation formula
   `(1 / vol(B⁴)) ∫ q in quatBall, ∫ u, f_ℝ u * f_ℝ (u + torusProj ((L + 2)⁻¹ • quatRotMap q h))`
   `= δ² + ∑' n : {n // n ≠ 0}, ‖f̂(n)‖² Real.sinc (‖ξ(n)‖ * ‖h‖)`.
3. Taking `h = ρ • e₃` for `ρ ∈ (1 - η, 1 + η)` gives `δ² + ∑'_{n ≠ 0} ‖f̂(n)‖² Real.sinc (ρ ‖ξ(n)‖) = 0`;
   setting `ρ = 1` yields the unit-distance Fourier constraint, and taking the difference quotient
   at `ρ = 1 + ε` (`ε → 0⁺`) via `tendsto_tsum_of_dominated_convergence` yields Davies's
   radial-derivative Fourier constraint `δ² + ∑'_{n ≠ 0} ‖f̂(n)‖² cos ‖ξ(n)‖ = 0`.
4. Averaging any pointwise-valid Boolean quadric inequality over `(q, u) ∈ quatBall × 𝕋³` and
   combining with `dualProfile B a b cuts` proves `δ ≤ B`, and hence `unitDistanceSupremeDensity ≤ B`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity3D

noncomputable section

open scoped ComplexConjugate ENNReal
open MeasureTheory Set Filter Topology
open TruthMines.QuaternionRotation

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Spatial frequency vector `ξ(L, n) = (2π / (L + 2)) * (n₀, n₁, n₂) ∈ ℝ³` associated to the
torus Fourier mode `n : Fin 3 → ℤ` at period `L + 2`. -/
def freqVec (L : ℝ) (n : Fin 3 → ℤ) : Space3 :=
  WithLp.toLp 2 (fun i : Fin 3 => (2 * Real.pi / (L + 2)) * (n i : ℝ))

theorem freqVec_zero (L : ℝ) : freqVec L 0 = 0 := by
  ext i
  simp [freqVec]

theorem freqVec_ne_zero {L : ℝ} (hL : 0 < L) {n : Fin 3 → ℤ} (hn : n ≠ 0) :
    freqVec L n ≠ 0 := by
  have hP : 0 < L + 2 := by linarith
  have hc : 2 * Real.pi / (L + 2) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hP.ne'
  intro hzero
  apply hn
  ext i
  have hi : (2 * Real.pi / (L + 2)) * (n i : ℝ) = 0 := by
    simpa [freqVec] using congr_arg (fun v : Space3 => v i) hzero
  have hni : (n i : ℝ) = 0 := (mul_eq_zero.mp hi).resolve_left hc
  exact_mod_cast hni

theorem norm_freqVec_pos {L : ℝ} (hL : 0 < L) {n : Fin 3 → ℤ} (hn : n ≠ 0) :
    0 < ‖freqVec L n‖ :=
  norm_pos_iff.mpr (freqVec_ne_zero hL hn)

/-- Real part of the torus character `mFourier n` at `torusProj ((L + 2)⁻¹ • h)` equals
`cos ⟨freqVec L n, h⟩`. -/
theorem re_mFourier_torusProj_scaled (L : ℝ) (n : Fin 3 → ℤ) (h : Space3) :
    (UnitAddTorus.mFourier n (torusProj ((L + 2)⁻¹ • h))).re =
      Real.cos (inner ℝ (freqVec L n) h) := by
  have hm :
      UnitAddTorus.mFourier n (torusProj ((L + 2)⁻¹ • h)) =
        Complex.exp (↑(inner ℝ (freqVec L n) h) * Complex.I) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusProj_apply,
      PiLp.smul_apply, smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one,
      Fin.prod_univ_three, ← Complex.exp_add]
    rw [TruthMines.QuaternionRotation.inner_eq_three]
    dsimp only [freqVec]
    congr 1
    push_cast
    ring
  rw [hm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

/-- Measure-preserving right translation on `UnitAddTorus (Fin 3)`. -/
theorem measurePreserving_torus_add_right (w : UnitAddTorus (Fin 3)) :
    MeasurePreserving (fun u : UnitAddTorus (Fin 3) => u + w) volume volume := by
  have hfun : (fun u : UnitAddTorus (Fin 3) => u + w) =
      fun u i => u i + w i := rfl
  rw [hfun]
  exact measurePreserving_pi _ _ fun i =>
    measurePreserving_add_right (volume : Measure UnitAddCircle) (w i)

/-- Fourier coefficient of a translated `L²` function on `UnitAddTorus (Fin 3)`. -/
theorem mFourierCoeff_translate (f : UnitAddTorus (Fin 3) → ℂ)
    (w : UnitAddTorus (Fin 3)) (n : Fin 3 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun u => f (u + w)) n =
      UnitAddTorus.mFourier n w * UnitAddTorus.mFourierCoeff f n := by
  unfold UnitAddTorus.mFourierCoeff
  have hmp := measurePreserving_torus_add_right w
  have hemb : MeasurableEmbedding (fun u : UnitAddTorus (Fin 3) => u + w) :=
    (Homeomorph.addRight w).measurableEmbedding
  have hcomp := hmp.integral_comp hemb (fun v : UnitAddTorus (Fin 3) =>
    UnitAddTorus.mFourier (-n) (v - w) • f v)
  simp only [add_sub_cancel_right] at hcomp
  rw [hcomp]
  have hchar : ∀ v : UnitAddTorus (Fin 3),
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

/-- **Torus Parseval Autocorrelation Formula**:
For any measurable set `S ⊆ UnitAddTorus (Fin 3)` and any vector `h ∈ ℝ³`, let
`f_ℝ = S.indicator 1 : 𝕋³ → ℝ` and `f_ℂ = S.indicator 1 : 𝕋³ → ℂ`. Then
`∫ u, f_ℝ u * f_ℝ (u + torusProj ((L + 2)⁻¹ • h))`
`= ∑' n : Fin 3 → ℤ, ‖mFourierCoeff f_ℂ n‖² * cos ⟨freqVec L n, h⟩`. -/
theorem torus_autocorrelation_hasSum (L : ℝ) {S : Set (UnitAddTorus (Fin 3))}
    (hS : MeasurableSet S) (h : Space3) :
    HasSum
      (fun n : Fin 3 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
          Real.cos (inner ℝ (freqVec L n) h))
      (∫ u : UnitAddTorus (Fin 3),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • h))) := by
  let w : UnitAddTorus (Fin 3) := torusProj ((L + 2)⁻¹ • h)
  let fC : UnitAddTorus (Fin 3) → ℂ := S.indicator (fun _ => (1 : ℂ))
  let gC : UnitAddTorus (Fin 3) → ℂ := fun u => fC (u + w)
  have hf_mem : MemLp fC 2 (volume : Measure (UnitAddTorus (Fin 3))) :=
    memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top volume S))
  have hg_mem : MemLp gC 2 (volume : Measure (UnitAddTorus (Fin 3))) := by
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
  have hint_int : Integrable (fun u : UnitAddTorus (Fin 3) => conj (fL2 u) * gL2 u) volume := by
    simpa only [RCLike.inner_apply, mul_comm] using (L2.integrable_inner fL2 gL2 : Integrable (fun u => inner ℂ (fL2 u) (gL2 u)) volume)
  rw [← integral_re hint_int] at hparseval
  have hterm : ∀ n : Fin 3 → ℤ,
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
      (∫ u : UnitAddTorus (Fin 3), RCLike.re (conj (fL2 u) * gL2 u)) =
        ∫ u : UnitAddTorus (Fin 3),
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

/-- Zero-mode and norm-square identities for `S.indicator (1 : ℂ)` on `UnitAddTorus (Fin 3)`. -/
theorem mFourierCoeff_indicator_zero {S : Set (UnitAddTorus (Fin 3))} :
    UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) 0 =
      ((∫ u : UnitAddTorus (Fin 3), S.indicator (fun _ => (1 : ℝ)) u : ℝ) : ℂ) := by
  unfold UnitAddTorus.mFourierCoeff
  simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul]
  have heq : (fun u : UnitAddTorus (Fin 3) => S.indicator (fun _ => (1 : ℂ)) u) =
      fun u => ((S.indicator (fun _ => (1 : ℝ)) u : ℝ) : ℂ) := by
    ext u
    by_cases hu : u ∈ S <;> simp [hu]
  rw [heq]
  exact integral_ofReal

theorem hasSum_sq_mFourierCoeff_indicator {S : Set (UnitAddTorus (Fin 3))} (hS : MeasurableSet S) :
    HasSum
      (fun n : Fin 3 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2)
      (∫ u : UnitAddTorus (Fin 3), S.indicator (fun _ => (1 : ℝ)) u) := by
  let fC : UnitAddTorus (Fin 3) → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hf_mem : MemLp fC 2 (volume : Measure (UnitAddTorus (Fin 3))) :=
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
  have hint : (∫ u : UnitAddTorus (Fin 3), ‖fL2 u‖ ^ 2) =
      ∫ u : UnitAddTorus (Fin 3), S.indicator (fun _ => (1 : ℝ)) u := by
    refine integral_congr_ae ?_
    filter_upwards [hf_mem.coeFn_toLp] with u hu
    rw [hu]
    dsimp only [fC]
    by_cases hm : u ∈ S <;> simp [hm]
  rw [hint] at hparseval
  exact hparseval.congr_fun fun n => (hcf n).symm

/-- **Isotropic Torus-Rotation Correlation Formula**:
Integrating the torus autocorrelation over `q ∈ quatBall = B⁴ \ {0}` yields
`∫ q in quatBall, ∫ u, f_ℝ u * f_ℝ (u + torusProj ((L + 2)⁻¹ • quatRotMap q h))`
`= (volume quatBall).toReal * ∑' n, ‖f̂(n)‖² * Real.sinc (‖freqVec L n‖ * ‖h‖)`. -/
theorem isotropic_correlation_eq_tsum (L : ℝ) {S : Set (UnitAddTorus (Fin 3))}
    (hS : MeasurableSet S) (h : Space3) :
    (∫ q in quatBall,
      ∫ u : UnitAddTorus (Fin 3),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ))
            (u + torusProj ((L + 2)⁻¹ • quatRotMap q h))) =
      (volume quatBall).toReal *
        ∑' n : Fin 3 → ℤ,
          ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
            Real.sinc (‖freqVec L n‖ * ‖h‖) := by
  let fC : UnitAddTorus (Fin 3) → ℂ := S.indicator (fun _ => (1 : ℂ))
  let w_n : (Fin 3 → ℤ) → ℝ := fun n => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2
  have hw_sum : Summable w_n := (hasSum_sq_mFourierCoeff_indicator hS).summable
  let F : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 4) → ℝ := fun n q =>
    w_n n * Real.cos (inner ℝ (freqVec L n) (quatRotMap q h))
  let g : EuclideanSpace ℝ (Fin 4) → ℝ := fun q =>
    ∫ u : UnitAddTorus (Fin 3),
      S.indicator (fun _ => (1 : ℝ)) u *
        S.indicator (fun _ => (1 : ℝ))
          (u + torusProj ((L + 2)⁻¹ • quatRotMap q h))
  let μB : Measure (EuclideanSpace ℝ (Fin 4)) := volume.restrict quatBall
  have hμB_fin : IsFiniteMeasure μB := ⟨by simp [μB, volume_quatBall_lt_top]⟩
  have hF_meas : ∀ n : Fin 3 → ℤ, AEStronglyMeasurable (F n) μB := by
    intro n
    have hm : Measurable (F n) :=
      measurable_const.mul
        (Real.continuous_cos.measurable.comp
          ((continuous_const.inner continuous_id).measurable.comp
            (measurable_quatRotMap_const h)))
    exact hm.aestronglyMeasurable
  have h_bound : ∀ n : Fin 3 → ℤ, ∀ᵐ q ∂μB, ‖F n q‖ ≤ w_n n := by
    intro n
    refine Filter.Eventually.of_forall fun q => ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
  have bound_summable : ∀ᵐ _ ∂μB, Summable w_n := Filter.Eventually.of_forall fun _ => hw_sum
  have bound_integrable : Integrable (fun _ : EuclideanSpace ℝ (Fin 4) => ∑' n, w_n n) μB :=
    integrable_const _
  have h_lim : ∀ᵐ q ∂μB, HasSum (fun n => F n q) (g q) :=
    Filter.Eventually.of_forall fun q => torus_autocorrelation_hasSum L hS (quatRotMap q h)
  have hhasSum :=
    MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun n _ => w_n n) hF_meas h_bound bound_summable bound_integrable h_lim
  have hterm_int : ∀ n : Fin 3 → ℤ,
      (∫ q, F n q ∂μB) =
        (volume quatBall).toReal * (w_n n * Real.sinc (‖freqVec L n‖ * ‖h‖)) := by
    intro n
    dsimp only [F, μB]
    rw [MeasureTheory.integral_const_mul, setIntegral_cos_inner_quatRotMap (freqVec L n) h]
    ring
  simp_rw [hterm_int] at hhasSum
  rw [← hhasSum.tsum_eq, tsum_mul_left]

/-- Pointwise-valid Boolean quadric inequality on `ℝ³`. -/
structure ValidRealCut where
  arity : ℕ
  pts : Fin arity → Space3
  coeff : Fin arity → Fin arity → ℝ
  weight : ℝ
  weight_nonneg : 0 ≤ weight
  pointwise_nonneg : ∀ x : Fin arity → Bool,
    0 ≤ ∑ i : Fin arity, ∑ j : Fin arity,
      if x i && x j then coeff i j else 0

/-- Radial spectral response of a Boolean quadric cut at radial frequency `t`. -/
def ValidRealCut.response (C : ValidRealCut) (t : ℝ) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity,
    C.coeff i j * Real.sinc (‖C.pts j - C.pts i‖ * t)

theorem ValidRealCut.abs_response_le (C : ValidRealCut) (t : ℝ) :
    |C.response t| ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j| := by
  unfold ValidRealCut.response
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)

/-- The dual spectral profile `H(t)` of a radial dual certificate `(B, a, b, cuts)`.
At `t = 0`, `dualProfile B a b cuts 0` equals `B + a + b - ∑_C w_C ∑_{i, j} coeff_{C, i, j}`;
for `t > 0`, it equals `z + a sinc(t) + b cos(t) + ∑_{r > 0} d_r sinc(r t)`. -/
def dualProfile (B a b : ℝ) (cuts : List ValidRealCut) (t : ℝ) : ℝ :=
  B + a * Real.sinc t + b * Real.cos t -
    (cuts.map fun C => C.weight * C.response t).sum

theorem abs_dualProfile_le (B a b : ℝ) (cuts : List ValidRealCut) (t : ℝ) :
    |dualProfile B a b cuts t| ≤
      |B| + |a| + |b| +
        (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum := by
  unfold dualProfile
  have h1 : |B + a * Real.sinc t + b * Real.cos t| ≤ |B| + |a| + |b| := by
    have ha : |a * Real.sinc t| ≤ |a| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)
    have hb : |b * Real.cos t| ≤ |b| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    calc |B + a * Real.sinc t + b * Real.cos t|
      _ ≤ |B + a * Real.sinc t| + |b * Real.cos t| := abs_add_le _ _
      _ ≤ |B| + |a * Real.sinc t| + |b * Real.cos t| := by gcongr; exact abs_add_le _ _
      _ ≤ |B| + |a| + |b| := by linarith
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
  calc |B + a * Real.sinc t + b * Real.cos t - (cuts.map fun C => C.weight * C.response t).sum|
    _ ≤ |B + a * Real.sinc t + b * Real.cos t| +
          |(cuts.map fun C => C.weight * C.response t).sum| := abs_sub _ _
    _ ≤ |B| + |a| + |b| +
          (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum :=
        add_le_add h1 h2

/-- Spectral nonnegativity of any valid Boolean quadric cut averaged over random translations and
rotations on `(ℝ / ℤ)³`. -/
theorem validRealCut_spectral_nonneg (L : ℝ) {S : Set (UnitAddTorus (Fin 3))}
    (hS : MeasurableSet S) (C : ValidRealCut) :
    0 ≤ ∑' n : Fin 3 → ℤ,
      ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
        C.response ‖freqVec L n‖ := by
  let fR : UnitAddTorus (Fin 3) → ℝ := S.indicator (fun _ => (1 : ℝ))
  let fC : UnitAddTorus (Fin 3) → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hfR_meas : Measurable fR := measurable_const.indicator hS
  -- For fixed `q ≠ 0`, integrate the pointwise Boolean inequality over `u ∈ 𝕋³`.
  have htorus_nonneg : ∀ q ∈ quatBall,
      0 ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity,
        C.coeff i j *
          ∫ u : UnitAddTorus (Fin 3),
            fR u * fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j - C.pts i))) := by
    intro q hq
    have hq_ne : q ≠ 0 := hq.2
    -- Pointwise nonnegativity on `u ∈ 𝕋³`
    have hpt : ∀ u : UnitAddTorus (Fin 3),
        0 ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity,
          C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts i))) *
              fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j)))) := by
      intro u
      classical
      let x : Fin C.arity → Bool := fun i =>
        decide (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts i)) ∈ S)
      have hval : ∀ i j : Fin C.arity,
          C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts i))) *
              fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j)))) =
          (if x i && x j then C.coeff i j else 0) := by
        intro i j
        dsimp only [fR, x]
        by_cases hi : u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts i)) ∈ S <;>
          by_cases hj : u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j)) ∈ S <;>
          simp [hi, hj]
      simp_rw [hval]
      exact C.pointwise_nonneg x
    have hint_pair : ∀ i j : Fin C.arity,
        Integrable (fun u : UnitAddTorus (Fin 3) =>
          C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts i))) *
              fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j))))) volume := by
      intro i j
      have hm1 : Measurable (fun u => fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts i)))) :=
        hfR_meas.comp (continuous_id.add continuous_const).measurable
      have hm2 : Measurable (fun u => fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j)))) :=
        hfR_meas.comp (continuous_id.add continuous_const).measurable
      have hm : Measurable (fun u => C.coeff i j *
          (fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts i))) *
            fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j))))) :=
        measurable_const.mul (hm1.mul hm2)
      refine Integrable.of_bound hm.aestronglyMeasurable |C.coeff i j|
        (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hb1 : |fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts i)))| ≤ 1 := by
        dsimp only [fR]; by_cases h1 : u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts i)) ∈ S <;> simp [h1]
      have hb2 : |fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j)))| ≤ 1 := by
        dsimp only [fR]; by_cases h2 : u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j)) ∈ S <;> simp [h2]
      have hb12 : |fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts i))) *
          fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j)))| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg (fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts i))))]
      exact mul_le_of_le_one_right (abs_nonneg _) hb12
    have hint_outer : ∀ i : Fin C.arity,
        Integrable (fun u : UnitAddTorus (Fin 3) =>
          ∑ j : Fin C.arity, C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts i))) *
              fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j))))) volume :=
      fun i => integrable_finsetSum _ fun j _ => hint_pair i j
    have h0 : 0 ≤ ∫ u : UnitAddTorus (Fin 3),
        ∑ i : Fin C.arity, ∑ j : Fin C.arity,
          C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts i))) *
              fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j)))) :=
      integral_nonneg hpt
    rw [integral_finsetSum _ fun i _ => hint_outer i] at h0
    have hshift : ∀ i j : Fin C.arity,
        (∫ u : UnitAddTorus (Fin 3),
          C.coeff i j *
            (fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts i))) *
              fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j))))) =
        C.coeff i j *
          ∫ v : UnitAddTorus (Fin 3),
            fR v * fR (v + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j - C.pts i))) := by
      intro i j
      rw [integral_const_mul]
      congr 1
      let wi : UnitAddTorus (Fin 3) := torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts i))
      have hmp := measurePreserving_torus_add_right wi
      have hemb : MeasurableEmbedding (fun u : UnitAddTorus (Fin 3) => u + wi) :=
        (Homeomorph.addRight wi).measurableEmbedding
      have hdiff : ∀ v : UnitAddTorus (Fin 3),
          (v - wi) + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j)) =
            v + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j - C.pts i)) := by
        intro v
        have hlin : quatRotMap q (C.pts j - C.pts i) =
            quatRotMap q (C.pts j) - quatRotMap q (C.pts i) :=
          (quatRotLinearIsometry q hq_ne).map_sub (C.pts j) (C.pts i)
        rw [hlin, smul_sub, torusProj_sub]
        dsimp only [wi]
        abel
      have hcomp := hmp.integral_comp hemb (fun v : UnitAddTorus (Fin 3) =>
        fR v * fR ((v - wi) + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j))))
      have hcomp' :
          (∫ x : UnitAddTorus (Fin 3),
            fR (x + wi) * fR (x + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j)))) =
          ∫ y : UnitAddTorus (Fin 3),
            fR y * fR ((y - wi) + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j))) := by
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
  -- Integrate `htorus_nonneg` over `q ∈ quatBall`.
  have hint_q_pair : ∀ i j : Fin C.arity,
      IntegrableOn (fun q : EuclideanSpace ℝ (Fin 4) =>
        C.coeff i j *
          ∫ u : UnitAddTorus (Fin 3),
            fR u * fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j - C.pts i))))
        quatBall volume := by
    intro i j
    let μB : Measure (EuclideanSpace ℝ (Fin 4)) := volume.restrict quatBall
    have hμB_fin : IsFiniteMeasure μB := ⟨by simp [μB, volume_quatBall_lt_top]⟩
    let Φ : EuclideanSpace ℝ (Fin 4) × UnitAddTorus (Fin 3) → ℝ := fun p =>
      fR p.2 * fR (p.2 + torusProj ((L + 2)⁻¹ • quatRotMap p.1 (C.pts j - C.pts i)))
    have hΦ_meas : Measurable Φ := by
      have hm_shift : Measurable (fun p : EuclideanSpace ℝ (Fin 4) × UnitAddTorus (Fin 3) =>
          p.2 + torusProj ((L + 2)⁻¹ • quatRotMap p.1 (C.pts j - C.pts i))) :=
        measurable_snd.add
          (continuous_torusProj.measurable.comp
            ((continuous_const_smul ((L + 2)⁻¹)).measurable.comp
              ((measurable_quatRotMap_const (C.pts j - C.pts i)).comp measurable_fst)))
      exact (hfR_meas.comp measurable_snd).mul (hfR_meas.comp hm_shift)
    have hΦ_int : Integrable Φ (μB.prod volume) := by
      refine Integrable.of_bound hΦ_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [Φ, fR]
      by_cases h1 : p.2 ∈ S <;>
        by_cases h2 : p.2 + torusProj ((L + 2)⁻¹ • quatRotMap p.1 (C.pts j - C.pts i)) ∈ S <;>
        simp [h1, h2]
    exact (hΦ_int.integral_prod_left).const_mul (C.coeff i j)
  have hint_q_outer : ∀ i : Fin C.arity,
      IntegrableOn (fun q : EuclideanSpace ℝ (Fin 4) =>
        ∑ j : Fin C.arity, C.coeff i j *
          ∫ u : UnitAddTorus (Fin 3),
            fR u * fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j - C.pts i))))
        quatBall volume :=
    fun i => integrable_finsetSum _ fun j _ => hint_q_pair i j
  have hQ0 : 0 ≤ ∫ q in quatBall,
      ∑ i : Fin C.arity, ∑ j : Fin C.arity,
        C.coeff i j *
          ∫ u : UnitAddTorus (Fin 3),
            fR u * fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j - C.pts i))) :=
    setIntegral_nonneg measurableSet_quatBall htorus_nonneg
  rw [integral_finsetSum _ fun i _ => hint_q_outer i] at hQ0
  have hQ_eval :
      (∑ i : Fin C.arity,
        ∫ q in quatBall,
          ∑ j : Fin C.arity, C.coeff i j *
            ∫ u : UnitAddTorus (Fin 3),
              fR u * fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j - C.pts i)))) =
      (volume quatBall).toReal *
        ∑' n : Fin 3 → ℤ,
          ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 * C.response ‖freqVec L n‖ := by
    have hw_sum : Summable (fun n : Fin 3 → ℤ => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2) :=
      (hasSum_sq_mFourierCoeff_indicator hS).summable
    have hpair_sum : ∀ i j : Fin C.arity,
        Summable (fun n : Fin 3 → ℤ =>
          C.coeff i j * (‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
            Real.sinc (‖freqVec L n‖ * ‖C.pts j - C.pts i‖))) := by
      intro i j
      refine Summable.mul_left (C.coeff i j) ?_
      refine Summable.of_norm_bounded (hw_sum) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_sinc_le_one _)
    calc (∑ i : Fin C.arity,
          ∫ q in quatBall,
            ∑ j : Fin C.arity, C.coeff i j *
              ∫ u : UnitAddTorus (Fin 3),
                fR u * fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j - C.pts i))))
      _ = ∑ i : Fin C.arity, ∑ j : Fin C.arity,
            C.coeff i j *
              ∫ q in quatBall, ∫ u : UnitAddTorus (Fin 3),
                fR u * fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j - C.pts i))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => hint_q_pair i j]
          refine Finset.sum_congr rfl fun j _ => ?_
          exact integral_const_mul (C.coeff i j) _
      _ = (volume quatBall).toReal *
            ∑ i : Fin C.arity, ∑ j : Fin C.arity,
              ∑' n : Fin 3 → ℤ,
                C.coeff i j * (‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
                  Real.sinc (‖freqVec L n‖ * ‖C.pts j - C.pts i‖)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [fR, fC]
          rw [isotropic_correlation_eq_tsum L hS (C.pts j - C.pts i)]
          have hmul_eq :
              C.coeff i j *
                ((volume quatBall).toReal *
                  ∑' (n : Fin 3 → ℤ),
                    ‖UnitAddTorus.mFourierCoeff (S.indicator fun _ => (1 : ℂ)) n‖ ^ 2 *
                      Real.sinc (‖freqVec L n‖ * ‖C.pts j - C.pts i‖)) =
              (volume quatBall).toReal *
                (C.coeff i j *
                  ∑' (n : Fin 3 → ℤ),
                    ‖UnitAddTorus.mFourierCoeff (S.indicator fun _ => (1 : ℂ)) n‖ ^ 2 *
                      Real.sinc (‖freqVec L n‖ * ‖C.pts j - C.pts i‖)) := by ring
          rw [hmul_eq]
          congr 1
          rw [← tsum_mul_left]
      _ = (volume quatBall).toReal *
            ∑' n : Fin 3 → ℤ,
              ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 * C.response ‖freqVec L n‖ := by
          congr 1
          have hinner_tsum : ∀ i : Fin C.arity,
              (∑ j : Fin C.arity,
                ∑' n : Fin 3 → ℤ,
                  C.coeff i j * (‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
                    Real.sinc (‖freqVec L n‖ * ‖C.pts j - C.pts i‖))) =
              ∑' n : Fin 3 → ℤ,
                ∑ j : Fin C.arity,
                  C.coeff i j * (‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
                    Real.sinc (‖freqVec L n‖ * ‖C.pts j - C.pts i‖)) :=
            fun i => (Summable.tsum_finsetSum fun j _ => hpair_sum i j).symm
          simp_rw [hinner_tsum]
          rw [← Summable.tsum_finsetSum fun i _ =>
            summable_sum fun j _ => hpair_sum i j]
          refine tsum_congr fun n => ?_
          unfold ValidRealCut.response
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [fC]
          rw [mul_comm ‖C.pts j - C.pts i‖ ‖freqVec L n‖]
          ring
  rw [hQ_eval] at hQ0
  exact nonneg_of_mul_nonneg_right hQ0 volume_quatBall_toReal_pos

/-- **Master Spectral Dual Bound for Compact Unit-Distance-Avoiding Sets**:
If `(B, a, b, cuts)` satisfies `0 ≤ B`, `1 ≤ dualProfile B a b cuts 0`, and
`∀ t > 0, 0 ≤ dualProfile B a b cuts t`, then every compact unit-distance-avoiding set
`K ⊆ centeredCube L` (`L > 0`) satisfies `(volume K).toReal ≤ B * (L + 2)³`. -/
theorem compact_volume_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (a b : ℝ)
    (cuts : List ValidRealCut)
    (h_zero : 1 ≤ dualProfile B a b cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B a b cuts t)
    {L : ℝ} (hL : 0 < L) {K : Set Space3}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L) (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ B * (L + 2) ^ 3 := by
  obtain ⟨η, hη_pos, hη_lt, hK_gap⟩ := exists_thickened_unit_distance_gap hK_comp hK_avoid
  let S : Set (UnitAddTorus (Fin 3)) := scaledTorusSet L K
  have hS_meas : MeasurableSet S := measurableSet_scaledTorusSet L hK_comp
  let fR : UnitAddTorus (Fin 3) → ℝ := S.indicator (fun _ => (1 : ℝ))
  let fC : UnitAddTorus (Fin 3) → ℂ := S.indicator (fun _ => (1 : ℂ))
  let δ : ℝ := ∫ u : UnitAddTorus (Fin 3), fR u
  have hδ_eq : δ = (volume K).toReal / (L + 2) ^ 3 :=
    integral_indicator_scaledTorusSet hL hK_comp hK_cube
  have hδ_nn : 0 ≤ δ := by
    rw [hδ_eq]
    exact div_nonneg ENNReal.toReal_nonneg (pow_nonneg (by linarith) 3)
  let w_n : (Fin 3 → ℤ) → ℝ := fun n => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2
  have hw_hasSum : HasSum w_n δ := hasSum_sq_mFourierCoeff_indicator hS_meas
  have hw_sum : Summable w_n := hw_hasSum.summable
  have hw_zero : w_n 0 = δ ^ 2 := by
    dsimp only [w_n, fC, fR, δ]
    rw [mFourierCoeff_indicator_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- 1. Thickened radial vanishing: for every `ρ ∈ (1 - η, 1 + η)`, `∑' n, w_n n * sinc (ρ ‖ξ(n)‖) = 0`.
  have h_radial_zero : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : Fin 3 → ℤ, w_n n * Real.sinc (‖freqVec L n‖ * ρ)) = 0 := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := by linarith [hρ.1, hη_lt]
    let hvec : Space3 := ρ • e3
    have hh_norm : ‖hvec‖ = ρ := by
      dsimp only [hvec]
      rw [norm_smul, norm_e3, mul_one, Real.norm_eq_abs, abs_of_pos hρ_pos]
    have hiso := isotropic_correlation_eq_tsum L hS_meas hvec
    rw [hh_norm] at hiso
    have h_lhs_zero :
        (∫ q in quatBall,
          ∫ u : UnitAddTorus (Fin 3),
            fR u * fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q hvec))) = 0 := by
      have h0 : ∀ q ∈ quatBall,
          (∫ u : UnitAddTorus (Fin 3),
            fR u * fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q hvec))) = 0 := by
        intro q hq
        have hq_norm : ‖quatRotMap q hvec‖ ∈ Set.Ioo (1 - η) (1 + η) := by
          rw [quatRotMap_norm hq.2, hh_norm]
          exact hρ
        have hpt0 : ∀ u : UnitAddTorus (Fin 3),
            fR u * fR (u + torusProj ((L + 2)⁻¹ • quatRotMap q hvec)) = 0 := by
          intro u
          dsimp only [fR]
          by_cases hu : u ∈ S
          · have hnot : u + torusProj ((L + 2)⁻¹ • quatRotMap q hvec) ∉ S :=
              scaledTorusSet_disjoint_shift hL hη_lt hK_cube hK_gap hq_norm hu
            simp [hu, hnot]
          · simp [hu]
        simp [hpt0]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_quatBall h0]
      simp
    rw [h_lhs_zero] at hiso
    exact (mul_eq_zero.mp hiso.symm).resolve_left volume_quatBall_toReal_pos.ne'
  -- Unit-distance identity (`ρ = 1`).
  have h_unit_zero : (∑' n : Fin 3 → ℤ, w_n n * Real.sinc ‖freqVec L n‖) = 0 := by
    have h1 : (1 : ℝ) ∈ Set.Ioo (1 - η) (1 + η) := ⟨by linarith, by linarith⟩
    simpa using h_radial_zero 1 h1
  -- 2. Davies's radial-derivative identity: `∑' n, w_n n * cos ‖freqVec L n‖ = 0`.
  have h_cos_zero : (∑' n : Fin 3 → ℤ, w_n n * Real.cos ‖freqVec L n‖) = 0 := by
    -- Take difference quotient at `ρ = 1 + ε` as `ε → 0` within `Ioo 0 η`.
    let 𝓕 : Filter ℝ := nhdsWithin 0 (Set.Ioo 0 η)
    have h𝓕_neBot : 𝓕.NeBot := by
      have hmem : (0 : ℝ) ∈ closure (Set.Ioo 0 η) := by
        rw [closure_Ioo hη_pos.ne]
        exact ⟨le_rfl, hη_pos.le⟩
      exact mem_closure_iff_nhdsWithin_neBot.mp hmem
    let dq : ℝ → (Fin 3 → ℤ) → ℝ := fun ε n =>
      w_n n * ((Real.sinc ((1 + ε) * ‖freqVec L n‖) - Real.sinc ‖freqVec L n‖) / ε)
    let lim_fn : (Fin 3 → ℤ) → ℝ := fun n =>
      w_n n * (Real.cos ‖freqVec L n‖ - Real.sinc ‖freqVec L n‖)
    have h_dom_sum : Summable (fun n : Fin 3 → ℤ => 2 * w_n n) := hw_sum.mul_left 2
    have h_pt_tend : ∀ n : Fin 3 → ℤ, Tendsto (fun ε => dq ε n) 𝓕 (nhds (lim_fn n)) := by
      intro n
      have hder := hasDerivAt_sinc_scale ‖freqVec L n‖ one_ne_zero
      simp only [one_mul, div_one] at hder
      have hslope : Tendsto
          (fun ε : ℝ => (Real.sinc ((1 + ε) * ‖freqVec L n‖) - Real.sinc ‖freqVec L n‖) / ε)
          (nhdsWithin 0 {(0 : ℝ)}ᶜ)
          (nhds (Real.cos ‖freqVec L n‖ - Real.sinc ‖freqVec L n‖)) := by
        simpa [smul_eq_mul, div_eq_inv_mul] using hder.tendsto_slope_zero
      have hsub : Set.Ioo (0 : ℝ) η ⊆ {(0 : ℝ)}ᶜ := fun x hx => hx.1.ne'
      exact tendsto_const_nhds.mul (hslope.mono_left (nhdsWithin_mono 0 hsub))
    have h_ev_bdd : ∀ᶠ ε in 𝓕, ∀ n : Fin 3 → ℤ, ‖dq ε n‖ ≤ 2 * w_n n := by
      filter_upwards [self_mem_nhdsWithin] with ε hε n
      dsimp only [dq]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm 2 (w_n n)]
      exact mul_le_mul_of_nonneg_left (abs_sinc_diff_quotient_le ‖freqVec L n‖ hε.1) (sq_nonneg _)
    have htend_tsum := tendsto_tsum_of_dominated_convergence h_dom_sum h_pt_tend h_ev_bdd
    have hev_zero : (fun ε : ℝ => ∑' n : Fin 3 → ℤ, dq ε n) =ᶠ[𝓕] fun _ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have h1ε : 1 + ε ∈ Set.Ioo (1 - η) (1 + η) := ⟨by linarith [hε.1], by linarith [hε.2]⟩
      have hsum_1ε : Summable (fun n : Fin 3 → ℤ => w_n n * Real.sinc ((1 + ε) * ‖freqVec L n‖)) := by
        refine Summable.of_norm_bounded hw_sum fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_sinc_le_one _)
      have hsum_1 : Summable (fun n : Fin 3 → ℤ => w_n n * Real.sinc ‖freqVec L n‖) := by
        refine Summable.of_norm_bounded hw_sum fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_sinc_le_one _)
      have hdq_eq : (fun n : Fin 3 → ℤ => dq ε n) =
          fun n => ε⁻¹ * (w_n n * Real.sinc ((1 + ε) * ‖freqVec L n‖) -
            w_n n * Real.sinc ‖freqVec L n‖) := by
        ext n
        dsimp only [dq]
        ring
      rw [hdq_eq, tsum_mul_left, Summable.tsum_sub hsum_1ε hsum_1]
      have hcomm : (fun n : Fin 3 → ℤ => w_n n * Real.sinc ((1 + ε) * ‖freqVec L n‖)) =
          fun n => w_n n * Real.sinc (‖freqVec L n‖ * (1 + ε)) := by
        ext n; rw [mul_comm (1 + ε)]
      rw [hcomm, h_radial_zero (1 + ε) h1ε, h_unit_zero, sub_zero, mul_zero]
    have htend0 : Tendsto (fun ε : ℝ => ∑' n : Fin 3 → ℤ, dq ε n) 𝓕 (nhds 0) :=
      tendsto_const_nhds.congr' hev_zero.symm
    have hdiff_zero : (∑' n : Fin 3 → ℤ, lim_fn n) = 0 :=
      tendsto_nhds_unique htend_tsum htend0
    have hsum_cos : Summable (fun n : Fin 3 → ℤ => w_n n * Real.cos ‖freqVec L n‖) := by
      refine Summable.of_norm_bounded hw_sum fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
    have hsum_sinc : Summable (fun n : Fin 3 → ℤ => w_n n * Real.sinc ‖freqVec L n‖) := by
      refine Summable.of_norm_bounded hw_sum fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_sinc_le_one _)
    have hlim_eq : (fun n : Fin 3 → ℤ => lim_fn n) =
        fun n => w_n n * Real.cos ‖freqVec L n‖ - w_n n * Real.sinc ‖freqVec L n‖ := by
      ext n; dsimp only [lim_fn]; ring
    rw [hlim_eq, Summable.tsum_sub hsum_cos hsum_sinc, h_unit_zero, sub_zero] at hdiff_zero
    exact hdiff_zero
  -- 3. Evaluate `∑' n, w_n n * dualProfile B a b cuts ‖freqVec L n‖` from above and below.
  let M_prof : ℝ := |B| + |a| + |b| +
    (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum
  have hsum_prof : Summable (fun n : Fin 3 → ℤ =>
      w_n n * dualProfile B a b cuts ‖freqVec L n‖) := by
    refine Summable.of_norm_bounded (hw_sum.mul_right M_prof) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_dualProfile_le B a b cuts ‖freqVec L n‖) (sq_nonneg _)
  -- Lower bound: `δ² ≤ ∑' n, w_n n * dualProfile B a b cuts ‖freqVec L n‖`.
  have h_lower : δ ^ 2 ≤ ∑' n : Fin 3 → ℤ, w_n n * dualProfile B a b cuts ‖freqVec L n‖ := by
    have hterm_nn : ∀ n : Fin 3 → ℤ,
        0 ≤ w_n n * dualProfile B a b cuts ‖freqVec L n‖ := by
      intro n
      by_cases hn : n = 0
      · subst hn
        rw [freqVec_zero, norm_zero]
        exact mul_nonneg (sq_nonneg _) (zero_le_one.trans h_zero)
      · exact mul_nonneg (sq_nonneg _) (h_pos ‖freqVec L n‖ (norm_freqVec_pos hL hn))
    have h0_le := Summable.le_tsum hsum_prof 0 (fun n _ => hterm_nn n)
    rw [freqVec_zero, norm_zero, hw_zero] at h0_le
    nlinarith [sq_nonneg δ, h_zero, h0_le]
  -- Upper bound: `∑' n, w_n n * dualProfile B a b cuts ‖freqVec L n‖ ≤ B * δ`.
  have hcuts_nonneg : ∀ cs : List ValidRealCut,
      0 ≤ ∑' n : Fin 3 → ℤ,
        w_n n * (cs.map fun C => C.weight * C.response ‖freqVec L n‖).sum := by
    intro cs
    induction cs with
    | nil => simp
    | cons C rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hMC : Summable (fun n : Fin 3 → ℤ =>
          w_n n * (C.weight * C.response ‖freqVec L n‖)) := by
        let BC : ℝ := C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|
        refine Summable.of_norm_bounded (hw_sum.mul_right BC) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul,
          abs_of_nonneg C.weight_nonneg]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (C.abs_response_le _) C.weight_nonneg) (sq_nonneg _)
      have hMrest : Summable (fun n : Fin 3 → ℤ =>
          w_n n * (rest.map fun D => D.weight * D.response ‖freqVec L n‖).sum) := by
        let Brest : ℝ :=
          (rest.map fun D => D.weight * ∑ i : Fin D.arity, ∑ j : Fin D.arity, |D.coeff i j|).sum
        refine Summable.of_norm_bounded (hw_sum.mul_right Brest) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have := abs_dualProfile_le 0 0 0 rest ‖freqVec L n‖
        simpa [dualProfile, Brest] using this
      have hsplit : (fun n : Fin 3 → ℤ =>
          w_n n * (C.weight * C.response ‖freqVec L n‖ +
            (rest.map fun D => D.weight * D.response ‖freqVec L n‖).sum)) =
          fun n => w_n n * (C.weight * C.response ‖freqVec L n‖) +
            w_n n * (rest.map fun D => D.weight * D.response ‖freqVec L n‖).sum := by
        ext n; ring
      rw [hsplit, Summable.tsum_add hMC hMrest]
      have hC0 : 0 ≤ ∑' n : Fin 3 → ℤ, w_n n * (C.weight * C.response ‖freqVec L n‖) := by
        have hmul : (fun n : Fin 3 → ℤ => w_n n * (C.weight * C.response ‖freqVec L n‖)) =
            fun n => C.weight * (w_n n * C.response ‖freqVec L n‖) := by ext n; ring
        rw [hmul, tsum_mul_left]
        exact mul_nonneg C.weight_nonneg (validRealCut_spectral_nonneg L hS_meas C)
      linarith
  have h_upper : (∑' n : Fin 3 → ℤ, w_n n * dualProfile B a b cuts ‖freqVec L n‖) ≤ B * δ := by
    have hsum_B : Summable (fun n : Fin 3 → ℤ => w_n n * B) := hw_sum.mul_right B
    have hsum_a : Summable (fun n : Fin 3 → ℤ => w_n n * (a * Real.sinc ‖freqVec L n‖)) := by
      refine Summable.of_norm_bounded (hw_sum.mul_right |a|) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)) (sq_nonneg _)
    have hsum_b : Summable (fun n : Fin 3 → ℤ => w_n n * (b * Real.cos ‖freqVec L n‖)) := by
      refine Summable.of_norm_bounded (hw_sum.mul_right |b|) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (sq_nonneg _)
    have hsum_cuts : Summable (fun n : Fin 3 → ℤ =>
        w_n n * (cuts.map fun C => C.weight * C.response ‖freqVec L n‖).sum) := by
      let Bc : ℝ :=
        (cuts.map fun D => D.weight * ∑ i : Fin D.arity, ∑ j : Fin D.arity, |D.coeff i j|).sum
      refine Summable.of_norm_bounded (hw_sum.mul_right Bc) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have := abs_dualProfile_le 0 0 0 cuts ‖freqVec L n‖
      simpa [dualProfile, Bc] using this
    have hexpand : (fun n : Fin 3 → ℤ => w_n n * dualProfile B a b cuts ‖freqVec L n‖) =
        fun n => ((w_n n * B + w_n n * (a * Real.sinc ‖freqVec L n‖)) +
          w_n n * (b * Real.cos ‖freqVec L n‖)) -
          w_n n * (cuts.map fun C => C.weight * C.response ‖freqVec L n‖).sum := by
      ext n; unfold dualProfile; ring
    rw [hexpand,
      Summable.tsum_sub ((hsum_B.add hsum_a).add hsum_b) hsum_cuts,
      Summable.tsum_add (hsum_B.add hsum_a) hsum_b,
      Summable.tsum_add hsum_B hsum_a]
    have hB_eval : (∑' n : Fin 3 → ℤ, w_n n * B) = B * δ := by
      have : (fun n : Fin 3 → ℤ => w_n n * B) = fun n => B * w_n n := by ext n; ring
      rw [this, tsum_mul_left, hw_hasSum.tsum_eq]
    have ha_eval : (∑' n : Fin 3 → ℤ, w_n n * (a * Real.sinc ‖freqVec L n‖)) = 0 := by
      have : (fun n : Fin 3 → ℤ => w_n n * (a * Real.sinc ‖freqVec L n‖)) =
          fun n => a * (w_n n * Real.sinc ‖freqVec L n‖) := by ext n; ring
      rw [this, tsum_mul_left, h_unit_zero, mul_zero]
    have hb_eval : (∑' n : Fin 3 → ℤ, w_n n * (b * Real.cos ‖freqVec L n‖)) = 0 := by
      have : (fun n : Fin 3 → ℤ => w_n n * (b * Real.cos ‖freqVec L n‖)) =
          fun n => b * (w_n n * Real.cos ‖freqVec L n‖) := by ext n; ring
      rw [this, tsum_mul_left, h_cos_zero, mul_zero]
    rw [hB_eval, ha_eval, hb_eval]
    linarith [hcuts_nonneg cuts]
  -- 4. Conclude `δ ≤ B`, hence `(volume K).toReal ≤ B * (L + 2)³`.
  have hδ2_le : δ ^ 2 ≤ B * δ := h_lower.trans h_upper
  have hδ_le_B : δ ≤ B := by
    rcases eq_or_lt_of_le hδ_nn with h0 | hpos
    · rw [← h0]; exact hB
    · nlinarith
  have hP3 : 0 < (L + 2) ^ 3 := pow_pos (by linarith) 3
  rw [hδ_eq, div_le_iff₀ hP3] at hδ_le_B
  exact hδ_le_B

/-- **Supreme 3D Unit-Distance-Avoiding Density Bound from a Radial Dual Profile**:
If `(B, a, b, cuts)` satisfies `0 ≤ B`, `1 ≤ dualProfile B a b cuts 0`, and
`∀ t > 0, 0 ≤ dualProfile B a b cuts t`, then every Lebesgue-measurable unit-distance-avoiding
set `A ⊆ ℝ³` satisfies `upperCubeDensity A ≤ B`, and `unitDistanceSupremeDensity ≤ B`. -/
theorem upperCubeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (a b : ℝ)
    (cuts : List ValidRealCut)
    (h_zero : 1 ≤ dualProfile B a b cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B a b cuts t)
    {A : Set Space3} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  upperCubeDensity_le_of_compact_volume_bound
    (fun hL _ hK_comp hK_cube hK_avoid =>
      compact_volume_le_of_dualProfile hB a b cuts h_zero h_pos hL hK_comp hK_cube hK_avoid)
    hA_meas hA_avoid

theorem unitDistanceSupremeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (a b : ℝ)
    (cuts : List ValidRealCut)
    (h_zero : 1 ≤ dualProfile B a b cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B a b cuts t) :
    unitDistanceSupremeDensity ≤ B :=
  unitDistanceSupremeDensity_le_of_compact_volume_bound
    (fun hL _ hK_comp hK_cube hK_avoid =>
      compact_volume_le_of_dualProfile hB a b cuts h_zero h_pos hL hK_comp hK_cube hK_avoid)

end

end TruthMines.UnitDistanceDensity3D
