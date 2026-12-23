module

public import TruthMines.StrongCosmicCensorship.ReflectionExtension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Super-Quadratic Pure-Vacuum Future Sobolev Extension Spectrum

Elementary four-dimensional pure Einstein vacuum (`Ric = 0`) warped-product Rosen gravitational
wave family `(futureHorizonDomain4, warpedVacuumMetric4 β hβ, warpedVacuumTimeOrient4 β hβ)`
parameterized by `β ∈ (1/2, 1)`:
`g_β = -4 du dv + (2 - (-v)^{2β})(e^{-2 ψ_vac(v)} dx² + e^{2 ψ_vac(v)} dy²)`
with closed-form polarization profile `ψ_vac(v) = -(√(2β(2β - 1)) / β) arcsin((-v)^β / √2)`.

Main Theorem II (`futureSobolevSpectrum4_warpedVacuum`,
`exists_pureVacuum_futureSobolevSpectrum4_Ico`) proves that for every `β ∈ (1/2, 1)` (equivalently
every critical Sobolev threshold `p_* = 1 / (1 - β) ∈ (2, ∞)`), `(futureHorizonDomain4, g_β)` is an
exact pure Einstein vacuum spacetime whose future continuous Sobolev extension spectrum across the
entire maximal `C^∞` atlas is `futureSobolevSpectrum4 = [1, 1 / (1 - β)) = [1, p_*)`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.StrongCosmicCensorship

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldCurvature
open TruthMines.BlackHoleUniqueness.ManifoldVacuum
open TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel

local notation "I₄" => 𝓘(ℝ, Vec4)

/-! ## Section 1: Power-Law `L^p(0, b)` Integrability and Non-Integrability Helpers -/

private lemma Ioc_ae_eq_Ioo' (a b : ℝ) :
    (Set.Ioc a b : Set ℝ) =ᵐ[volume] Set.Ioo a b := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · refine measure_mono_null (fun x hx => ?_) (measure_singleton b)
    exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 (not_lt.mp fun hlt => hx.2 ⟨hx.1.1, hlt⟩))
  · refine measure_mono_null (fun x hx => ?_) measure_empty
    exact False.elim (hx.2 ⟨hx.1.1, hx.1.2.le⟩)

/-- `x ↦ x ^ r` is integrable on `(0, b)` whenever `b > 0` and `r > -1`. -/
lemma integrableOn_rpow_Ioo {b r : ℝ} (_hb : 0 < b) (hr : -1 < r) :
    IntegrableOn (fun x : ℝ => x ^ r) (Set.Ioo 0 b) volume := by
  have hioc : IntegrableOn (fun x : ℝ => x ^ r) (Set.Ioc 0 b) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b) hr).1
  simpa only [IntegrableOn, Measure.restrict_congr_set (Ioc_ae_eq_Ioo' 0 b)] using hioc

/-- `v ↦ (-v) ^ r` is integrable on `(-b, 0)` whenever `b > 0` and `r > -1`. -/
lemma integrableOn_neg_rpow_Ioo {b r : ℝ} (hb : 0 < b) (hr : -1 < r) :
    IntegrableOn (fun v : ℝ => (-v) ^ r) (Set.Ioo (-b) 0) volume := by
  have hpos := integrableOn_rpow_Ioo hb hr
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioo 0 b = Set.Ioo (-b) 0 := by
    ext v
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [IntegrableOn, ← hpre]
  have hmap : Measure.map (Neg.neg : ℝ → ℝ) (volume.restrict ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioo 0 b)) =
      volume.restrict (Set.Ioo 0 b) := by
    ext A hA
    rw [Measure.map_apply measurable_neg hA,
      Measure.restrict_apply (measurable_neg hA),
      Measure.restrict_apply hA,
      ← Set.preimage_inter,
      hmp.measure_preimage (hA.inter isOpen_Ioo.measurableSet).nullMeasurableSet]
  have hint_map : Integrable (fun x : ℝ => x ^ r)
      (Measure.map (Neg.neg : ℝ → ℝ) (volume.restrict ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioo 0 b))) := by
    rwa [hmap]
  exact hint_map.comp_measurable measurable_neg

/-- Truncated power envelope `x ↦ if 0 < x then x ^ r else 0` lies in `L^p(0, b)` whenever
`b > 0`, `p > 0`, and `r * p > -1`. -/
lemma memLp_pos_rpow_Ioo {b r p : ℝ} (hb : 0 < b) (hp : 0 < p) (hrp : -1 < r * p) :
    MemLp (fun x : ℝ => if 0 < x then x ^ r else 0)
      (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 b)) := by
  let f : ℝ → ℝ := fun x => if 0 < x then x ^ r else 0
  have hf_meas : Measurable f :=
    Measurable.ite isOpen_Ioi.measurableSet (measurable_id.pow_const r) measurable_const
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le.mpr hp]
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hp_top hf_meas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  have hint : IntegrableOn (fun x : ℝ => x ^ (r * p)) (Set.Ioo 0 b) volume :=
    integrableOn_rpow_Ioo hb hrp
  have hfin : ∫⁻ x in Set.Ioo 0 b, ‖x ^ (r * p)‖ₑ ∂volume < ⊤ :=
    hint.hasFiniteIntegral
  have heq : ∫⁻ x in Set.Ioo 0 b, ‖f x‖ₑ ^ p ∂volume =
      ∫⁻ x in Set.Ioo 0 b, ‖x ^ (r * p)‖ₑ ∂volume := by
    refine setLIntegral_congr_fun isOpen_Ioo.measurableSet fun x hx => ?_
    dsimp only [f]
    simp only [hx.1, ↓reduceIte]
    have h1 : 0 ≤ x ^ r := Real.rpow_nonneg hx.1.le r
    have h2 : 0 ≤ x ^ (r * p) := Real.rpow_nonneg hx.1.le (r * p)
    rw [Real.enorm_eq_ofReal h1, Real.enorm_eq_ofReal h2,
      ENNReal.ofReal_rpow_of_nonneg h1 hp.le, ← Real.rpow_mul hx.1.le]
  rwa [heq]

/-- Truncated negative-side power envelope `v ↦ if v < 0 then (-v) ^ r else 0` lies in
`L^p(-b, 0)` whenever `b > 0`, `p > 0`, and `r * p > -1`. -/
lemma memLp_neg_rpow_Ioo {b r p : ℝ} (hb : 0 < b) (hp : 0 < p) (hrp : -1 < r * p) :
    MemLp (fun v : ℝ => if v < 0 then (-v) ^ r else 0)
      (ENNReal.ofReal p) (volume.restrict (Set.Ioo (-b) 0)) := by
  let f : ℝ → ℝ := fun v => if v < 0 then (-v) ^ r else 0
  have hf_meas : Measurable f :=
    Measurable.ite isOpen_Iio.measurableSet (measurable_neg.pow_const r) measurable_const
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le.mpr hp]
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hp_top hf_meas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  have hint : IntegrableOn (fun v : ℝ => (-v) ^ (r * p)) (Set.Ioo (-b) 0) volume :=
    integrableOn_neg_rpow_Ioo hb hrp
  have hfin : ∫⁻ v in Set.Ioo (-b) 0, ‖(-v) ^ (r * p)‖ₑ ∂volume < ⊤ :=
    hint.hasFiniteIntegral
  have heq : ∫⁻ v in Set.Ioo (-b) 0, ‖f v‖ₑ ^ p ∂volume =
      ∫⁻ v in Set.Ioo (-b) 0, ‖(-v) ^ (r * p)‖ₑ ∂volume := by
    refine setLIntegral_congr_fun isOpen_Ioo.measurableSet fun v hv => ?_
    dsimp only [f]
    have hnv : 0 < -v := neg_pos.mpr hv.2
    simp only [hv.2, ↓reduceIte]
    have h1 : 0 ≤ (-v) ^ r := Real.rpow_nonneg hnv.le r
    have h2 : 0 ≤ (-v) ^ (r * p) := Real.rpow_nonneg hnv.le (r * p)
    rw [Real.enorm_eq_ofReal h1, Real.enorm_eq_ofReal h2,
      ENNReal.ofReal_rpow_of_nonneg h1 hp.le, ← Real.rpow_mul hnv.le]
  rwa [heq]

/-- `x ↦ x⁻¹` is not integrable on `(0, δ)` for any `δ > 0`. -/
lemma not_integrableOn_inv_Ioo {δ : ℝ} (hδ : 0 < δ) :
    ¬ IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioo 0 δ) volume := by
  intro hint
  let M : ℝ := ∫ x in Set.Ioo 0 δ, x⁻¹
  let L : ℝ := max 0 M + 1
  have hL_pos : 0 < L := by dsimp [L]; positivity
  let ε : ℝ := δ * Real.exp (-L)
  have hε_pos : 0 < ε := mul_pos hδ (Real.exp_pos _)
  have hε_lt : ε < δ := by
    have hexp_lt : Real.exp (-L) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    calc ε = δ * Real.exp (-L) := rfl
      _ < δ * 1 := mul_lt_mul_of_pos_left hexp_lt hδ
      _ = δ := mul_one δ
  have hsub : Set.Ioo ε δ ⊆ Set.Ioo 0 δ := fun x hx => ⟨lt_trans hε_pos hx.1, hx.2⟩
  have hmono : ∫ x in Set.Ioo ε δ, x⁻¹ ≤ M := by
    refine setIntegral_mono_set hint ?_ hsub.eventuallyLE
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
    exact inv_nonneg.mpr hx.1.le
  have hftc : ∫ x in ε..δ, x⁻¹ = Real.log δ - Real.log ε := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Real.log) (f' := fun x => x⁻¹) (fun x hx => ?_) ?_
    · rw [Set.uIcc_of_le hε_lt.le] at hx
      exact Real.hasDerivAt_log (lt_of_lt_of_le hε_pos hx.1).ne'
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hε_lt.le]
      exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hε_pos hx.1).ne'
  have hint_eq : ∫ x in ε..δ, x⁻¹ = ∫ x in Set.Ioo ε δ, x⁻¹ := by
    rw [intervalIntegral.integral_of_le hε_lt.le, Measure.restrict_congr_set (Ioc_ae_eq_Ioo' _ _)]
  have hlog_val : Real.log δ - Real.log ε = L := by
    dsimp [ε]
    rw [Real.log_mul hδ.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hint_eq] at hftc
  have hLM : L ≤ M := by linarith [hmono, hftc, hlog_val]
  have hML : M < L := by
    have : M ≤ max 0 M := le_max_right 0 M
    dsimp [L]; linarith
  linarith

/-- `x ↦ x ^ r` does not lie in `L^p(0, δ)` whenever `0 < δ ≤ 1`, `1 ≤ p`, and `r * p ≤ -1`. -/
lemma not_memLp_rpow_Ioo_of_le {δ r p : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hp1 : 1 ≤ p) (hrp : r * p ≤ -1) :
    ¬ MemLp (fun x : ℝ => x ^ r) (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 δ)) := by
  intro hLp
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le.mpr hp_pos]
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp_top hLp.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hp_pos.le] at hfin
  have heq : ∫⁻ x in Set.Ioo 0 δ, ‖x ^ (r * p)‖ₑ ∂volume =
      ∫⁻ x in Set.Ioo 0 δ, ‖x ^ r‖ₑ ^ p ∂volume := by
    refine setLIntegral_congr_fun isOpen_Ioo.measurableSet fun x hx => ?_
    have h1 : 0 ≤ x ^ r := Real.rpow_nonneg hx.1.le r
    have h2 : 0 ≤ x ^ (r * p) := Real.rpow_nonneg hx.1.le (r * p)
    rw [Real.enorm_eq_ofReal h1, Real.enorm_eq_ofReal h2,
      Real.rpow_mul hx.1.le, ← ENNReal.ofReal_rpow_of_nonneg h1 hp_pos.le]
  have hrp_int : IntegrableOn (fun x : ℝ => x ^ (r * p)) (Set.Ioo 0 δ) volume := by
    refine ⟨?_, ?_⟩
    · have hc : ContinuousOn (fun x : ℝ => x ^ (r * p)) (Set.Ioo 0 δ) :=
        fun x hx => (Real.continuousAt_rpow_const x (r * p) (Or.inl hx.1.ne')).continuousWithinAt
      exact hc.aestronglyMeasurable isOpen_Ioo.measurableSet
    · change ∫⁻ x in Set.Ioo 0 δ, ‖x ^ (r * p)‖ₑ ∂volume < ⊤
      rwa [heq]
  have hinv_int : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioo 0 δ) volume := by
    have hinv_c : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Ioo 0 δ) :=
      continuousOn_inv₀.mono fun x hx => hx.1.ne'
    refine hrp_int.mono' (hinv_c.aestronglyMeasurable isOpen_Ioo.measurableSet) ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
    have hx_le1 : x ≤ 1 := hx.2.le.trans hδ1
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx.1), ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx_le1 hrp
  exact not_integrableOn_inv_Ioo hδ0 hinv_int

/-! ## Section 2: Elementary Pure-Vacuum Super-Quadratic Rosen Plane-Wave Family -/

/-- Super-quadratic polarization amplitude `c_β = √(2β(2β - 1))` (`β ∈ (1/2, 1)`). -/
def cVac (β : ℝ) : ℝ :=
  Real.sqrt (2 * β * (2 * β - 1))

lemma cVac_pos {β : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) : 0 < cVac β := by
  unfold cVac
  apply Real.sqrt_pos.mpr
  nlinarith [hβ.1, hβ.2]

lemma cVac_sq {β : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    (cVac β) ^ 2 = 2 * β * (2 * β - 1) := by
  unfold cVac
  exact Real.sq_sqrt (by nlinarith [hβ.1, hβ.2])

/-- Area-element base `g_σ(v) = 2 - (-v)^{2β}` on `[-1, 0]`, taking values in `[1, 2]`. -/
def gSigma (β v : ℝ) : ℝ :=
  2 - (-v) ^ (2 * β)

lemma gSigma_mem_Icc {β v : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hv : v ∈ Set.Icc (-1 : ℝ) 0) :
    gSigma β v ∈ Set.Icc (1 : ℝ) 2 := by
  unfold gSigma
  have hnv0 : 0 ≤ -v := by linarith [hv.2]
  have hnv1 : -v ≤ 1 := by linarith [hv.1]
  have h2β_pos : 0 < 2 * β := by linarith [hβ.1]
  have hrp0 : 0 ≤ (-v) ^ (2 * β) := Real.rpow_nonneg hnv0 (2 * β)
  have hrp1 : (-v) ^ (2 * β) ≤ 1 := Real.rpow_le_one hnv0 hnv1 h2β_pos.le
  exact ⟨by linarith, by linarith⟩

lemma gSigma_pos {β v : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hv : v ∈ Set.Icc (-1 : ℝ) 0) :
    0 < gSigma β v :=
  lt_of_lt_of_le zero_lt_one (gSigma_mem_Icc hβ hv).1

lemma continuousOn_gSigma {β : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ContinuousOn (gSigma β) (Set.Icc (-1) 0) := by
  have h2β_nn : 0 ≤ 2 * β := by linarith [hβ.1]
  intro v _hv
  have hc : ContinuousAt (fun s : ℝ => (-s) ^ (2 * β)) v :=
    (Real.continuousAt_rpow_const (-v) (2 * β) (Or.inr h2β_nn)).comp continuous_neg.continuousAt
  exact (continuousAt_const.sub hc).continuousWithinAt

lemma contDiffOn_gSigma {β : ℝ} (_hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ContDiffOn ℝ (⊤ : ℕ∞) (gSigma β) (Set.Ioo (-1) 0) := by
  intro v hv
  have hnv : -v ≠ 0 := by linarith [hv.2]
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => (-s) ^ (2 * β)) v :=
    (Real.contDiffAt_rpow_const_of_ne hnv).comp v contDiff_neg.contDiffAt
  exact (contDiffAt_const.sub hc).contDiffWithinAt

lemma hasDerivAt_gSigma {β v : ℝ} (_hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    HasDerivAt (gSigma β) (2 * β * (-v) ^ (2 * β - 1)) v := by
  unfold gSigma
  have hnv : -v ≠ 0 := by linarith [hv.2]
  have hrp : HasDerivAt (fun s : ℝ => (-s) ^ (2 * β))
      (2 * β * (-v) ^ (2 * β - 1) * (-1)) v :=
    (Real.hasDerivAt_rpow_const (p := 2 * β) (Or.inl hnv)).comp v (hasDerivAt_neg v)
  convert (hasDerivAt_const v (2 : ℝ)).sub hrp using 1
  ring

lemma deriv_gSigma_eq {β v : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    deriv (gSigma β) v = 2 * β * (-v) ^ (2 * β - 1) :=
  (hasDerivAt_gSigma hβ hv).deriv

lemma hasDerivAt_deriv_gSigma {β v : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    HasDerivAt (deriv (gSigma β)) (-2 * β * (2 * β - 1) * (-v) ^ (2 * β - 2)) v := by
  have hev : deriv (gSigma β) =ᶠ[𝓝 v] fun s : ℝ => 2 * β * (-s) ^ (2 * β - 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with s hs
    exact deriv_gSigma_eq hβ hs
  have hnv : -v ≠ 0 := by linarith [hv.2]
  have hrp : HasDerivAt (fun s : ℝ => (-s) ^ (2 * β - 1))
      ((2 * β - 1) * (-v) ^ ((2 * β - 1) - 1) * (-1)) v :=
    (Real.hasDerivAt_rpow_const (p := 2 * β - 1) (Or.inl hnv)).comp v (hasDerivAt_neg v)
  have hmul := hrp.const_mul (2 * β)
  have hexp : (2 * β - 1) - 1 = 2 * β - 2 := by ring
  rw [hexp] at hmul
  have htarget : HasDerivAt (fun s : ℝ => 2 * β * (-s) ^ (2 * β - 1))
      (-2 * β * (2 * β - 1) * (-v) ^ (2 * β - 2)) v := by
    convert hmul using 1
    ring
  exact htarget.congr_of_eventuallyEq hev

/-- Logarithmic area factor `σ_vac(v) = log(2 - (-v)^{2β})`. -/
def sigmaVac (β v : ℝ) : ℝ :=
  Real.log (gSigma β v)

lemma continuousOn_sigmaVac {β : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ContinuousOn (sigmaVac β) (Set.Icc (-1) 0) :=
  (continuousOn_gSigma hβ).log fun _ hv => (gSigma_pos hβ hv).ne'

lemma contDiffOn_sigmaVac {β : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ContDiffOn ℝ (⊤ : ℕ∞) (sigmaVac β) (Set.Ioo (-1) 0) :=
  (contDiffOn_gSigma hβ).log fun _ hv => (gSigma_pos hβ ⟨hv.1.le, hv.2.le⟩).ne'

lemma hasDerivAt_sigmaVac {β v : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    HasDerivAt (sigmaVac β) (2 * β * (-v) ^ (2 * β - 1) / gSigma β v) v :=
  (hasDerivAt_gSigma hβ hv).log (gSigma_pos hβ ⟨hv.1.le, hv.2.le⟩).ne'

lemma deriv_sigmaVac_eq {β v : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    deriv (sigmaVac β) v = 2 * β * (-v) ^ (2 * β - 1) / gSigma β v :=
  (hasDerivAt_sigmaVac hβ hv).deriv

lemma deriv_sigmaVac_pos {β v : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    0 < deriv (sigmaVac β) v := by
  rw [deriv_sigmaVac_eq hβ hv]
  have hnv : 0 < -v := by linarith [hv.2]
  have hβ_pos : 0 < 2 * β := by linarith [hβ.1]
  have hrp : 0 < (-v) ^ (2 * β - 1) := Real.rpow_pos_of_pos hnv _
  exact div_pos (mul_pos hβ_pos hrp) (gSigma_pos hβ ⟨hv.1.le, hv.2.le⟩)

lemma deriv_sigmaVac_le_two {β v : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    deriv (sigmaVac β) v ≤ 2 := by
  rw [deriv_sigmaVac_eq hβ hv]
  have hg := gSigma_mem_Icc hβ ⟨hv.1.le, hv.2.le⟩
  have hnv0 : 0 ≤ -v := by linarith [hv.2]
  have hnv1 : -v ≤ 1 := by linarith [hv.1]
  have hrp1 : (-v) ^ (2 * β - 1) ≤ 1 := Real.rpow_le_one hnv0 hnv1 (by linarith [hβ.1])
  have hnum : 2 * β * (-v) ^ (2 * β - 1) ≤ 2 := by nlinarith [hβ.1, hβ.2, hrp1]
  calc 2 * β * (-v) ^ (2 * β - 1) / gSigma β v
      ≤ 2 * β * (-v) ^ (2 * β - 1) / 1 := by
        have hnn : 0 ≤ 2 * β * (-v) ^ (2 * β - 1) :=
          mul_nonneg (by linarith [hβ.1]) (Real.rpow_nonneg hnv0 _)
        exact div_le_div_of_nonneg_left hnn zero_lt_one hg.1
    _ ≤ 2 := by linarith

lemma deriv2_sigmaVac_add_sq {β v : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    deriv (deriv (sigmaVac β)) v + (deriv (sigmaVac β) v) ^ 2 =
      -2 * β * (2 * β - 1) * (-v) ^ (2 * β - 2) / gSigma β v := by
  have hev : deriv (sigmaVac β) =ᶠ[𝓝 v] fun s : ℝ => deriv (gSigma β) s / gSigma β s := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with s hs
    rw [deriv_sigmaVac_eq hβ hs, deriv_gSigma_eq hβ hs]
  have hg_pos : 0 < gSigma β v := gSigma_pos hβ ⟨hv.1.le, hv.2.le⟩
  have hquot := (hasDerivAt_deriv_gSigma hβ hv).div (hasDerivAt_gSigma hβ hv) hg_pos.ne'
  have hd2 : deriv (deriv (sigmaVac β)) v =
      ((-2 * β * (2 * β - 1) * (-v) ^ (2 * β - 2)) * gSigma β v -
        (2 * β * (-v) ^ (2 * β - 1)) * (2 * β * (-v) ^ (2 * β - 1))) / (gSigma β v) ^ 2 := by
    rw [hev.deriv_eq, ← deriv_gSigma_eq hβ hv]
    exact (hquot.congr_deriv (by rw [deriv_gSigma_eq hβ hv])).deriv
  rw [hd2, deriv_sigmaVac_eq hβ hv]
  have hne : gSigma β v ≠ 0 := hg_pos.ne'
  field_simp [hne]
  ring

/-- Elementary closed-form shear profile
`ψ_vac(v) = -(√(2β(2β - 1)) / β) * arcsin((-v)^β / √2)` and its derivative
`dψ_vac(v) = √(2β(2β - 1)) * (-v)^{β - 1} / √(2 - (-v)^{2β})`. -/
def psiVac (β v : ℝ) : ℝ :=
  -(cVac β / β) * Real.arcsin ((-v) ^ β / Real.sqrt 2)

def dpsiVac (β v : ℝ) : ℝ :=
  cVac β * (-v) ^ (β - 1) / Real.sqrt (gSigma β v)

private lemma arcsinArg_abs_lt_one {β v : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hv : v ∈ Set.Icc (-1 : ℝ) 0) :
    |(-v) ^ β / Real.sqrt 2| < 1 := by
  have hnv0 : 0 ≤ -v := by linarith [hv.2]
  have hnv1 : -v ≤ 1 := by linarith [hv.1]
  have hβ_pos : 0 < β := by linarith [hβ.1]
  have hrp_nn : 0 ≤ (-v) ^ β := Real.rpow_nonneg hnv0 β
  have hrp_le1 : (-v) ^ β ≤ 1 := Real.rpow_le_one hnv0 hnv1 hβ_pos.le
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [abs_of_nonneg (div_nonneg hrp_nn hsq2_pos.le), div_lt_one hsq2_pos]
  exact lt_of_le_of_lt hrp_le1 hsq2_gt1

lemma continuousOn_psiVac {β : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ContinuousOn (psiVac β) (Set.Icc (-1) 0) := by
  unfold psiVac
  have hβ_nn : 0 ≤ β := by linarith [hβ.1]
  refine continuousOn_const.mul (Real.continuous_arcsin.comp_continuousOn ?_)
  intro v _hv
  have hc : ContinuousAt (fun s : ℝ => (-s) ^ β) v :=
    (Real.continuousAt_rpow_const (-v) β (Or.inr hβ_nn)).comp continuous_neg.continuousAt
  exact (hc.div_const (Real.sqrt 2)).continuousWithinAt

lemma contDiffOn_psiVac {β : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ContDiffOn ℝ (⊤ : ℕ∞) (psiVac β) (Set.Ioo (-1) 0) := by
  unfold psiVac
  intro v hv
  have hnv : -v ≠ 0 := by linarith [hv.2]
  have habs := arcsinArg_abs_lt_one hβ ⟨hv.1.le, hv.2.le⟩
  have hne_neg1 : (-v) ^ β / Real.sqrt 2 ≠ -1 := (abs_lt.mp habs).1.ne'
  have hne_pos1 : (-v) ^ β / Real.sqrt 2 ≠ 1 := (abs_lt.mp habs).2.ne
  have harg : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => (-s) ^ β / Real.sqrt 2) v :=
    ((Real.contDiffAt_rpow_const_of_ne hnv).comp v contDiff_neg.contDiffAt).div_const (Real.sqrt 2)
  have harc0 : ContDiffAt ℝ (⊤ : ℕ∞) Real.arcsin ((-v) ^ β / Real.sqrt 2) :=
    Real.contDiffAt_arcsin hne_neg1 hne_pos1
  have harc : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.arcsin ((-s) ^ β / Real.sqrt 2)) v :=
    ContDiffAt.comp (g := Real.arcsin) v harc0 harg
  exact (contDiffAt_const.mul harc).contDiffWithinAt

lemma hasDerivAt_psiVac {β v : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    HasDerivAt (psiVac β) (dpsiVac β v) v := by
  unfold psiVac dpsiVac
  have hnv_pos : 0 < -v := by linarith [hv.2]
  have hβ_pos : 0 < β := by linarith [hβ.1]
  have habs := arcsinArg_abs_lt_one hβ ⟨hv.1.le, hv.2.le⟩
  have hne_neg1 : (-v) ^ β / Real.sqrt 2 ≠ -1 := (abs_lt.mp habs).1.ne'
  have hne_pos1 : (-v) ^ β / Real.sqrt 2 ≠ 1 := (abs_lt.mp habs).2.ne
  have hrp : HasDerivAt (fun s : ℝ => (-s) ^ β) (β * (-v) ^ (β - 1) * (-1)) v :=
    (Real.hasDerivAt_rpow_const (p := β) (Or.inl hnv_pos.ne')).comp v (hasDerivAt_neg v)
  have harg : HasDerivAt (fun s : ℝ => (-s) ^ β / Real.sqrt 2)
      ((β * (-v) ^ (β - 1) * (-1)) / Real.sqrt 2) v :=
    hrp.div_const (Real.sqrt 2)
  have harc := (Real.hasDerivAt_arcsin hne_neg1 hne_pos1).comp v harg
  have hmul := harc.const_mul (-(cVac β / β))
  change HasDerivAt (fun s => -(cVac β / β) * Real.arcsin ((-s) ^ β / Real.sqrt 2)) _ v at hmul
  refine hmul.congr_deriv ?_
  symm
  have hrp_sq : ((-v) ^ β) ^ 2 = (-v) ^ (2 * β) := by
    rw [← Real.rpow_natCast ((-v) ^ β) 2, ← Real.rpow_mul hnv_pos.le]
    push_cast
    ring_nf
  have h1_sub : 1 - ((-v) ^ β / Real.sqrt 2) ^ 2 = gSigma β v / 2 := by
    unfold gSigma
    rw [div_pow, hrp_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hg_pos : 0 < gSigma β v := gSigma_pos hβ ⟨hv.1.le, hv.2.le⟩
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hden_eq : Real.sqrt (1 - ((-v) ^ β / Real.sqrt 2) ^ 2) * Real.sqrt 2 =
      Real.sqrt (gSigma β v) := by
    rw [h1_sub, Real.sqrt_div hg_pos.le, div_mul_cancel₀ _ hsq2_pos.ne']
  have hsq_g_ne : Real.sqrt (gSigma β v) ≠ 0 := (Real.sqrt_pos.mpr hg_pos).ne'
  have hsq_1_ne : Real.sqrt (1 - ((-v) ^ β / Real.sqrt 2) ^ 2) ≠ 0 := by
    rw [h1_sub]
    exact (Real.sqrt_pos.mpr (half_pos hg_pos)).ne'
  rw [← hden_eq] at hsq_g_ne ⊢
  field_simp [hβ_pos.ne', hsq2_pos.ne', hsq_1_ne]

lemma deriv_psiVac_eq {β v : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    deriv (psiVac β) v = dpsiVac β v :=
  (hasDerivAt_psiVac hβ hv).deriv

lemma dpsiVac_pos {β v : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    0 < dpsiVac β v := by
  unfold dpsiVac
  have hnv_pos : 0 < -v := by linarith [hv.2]
  exact div_pos (mul_pos (cVac_pos hβ) (Real.rpow_pos_of_pos hnv_pos _))
    (Real.sqrt_pos.mpr (gSigma_pos hβ ⟨hv.1.le, hv.2.le⟩))

lemma dpsiVac_le {β v : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    dpsiVac β v ≤ cVac β * (-v) ^ (β - 1) := by
  unfold dpsiVac
  have hnv_pos : 0 < -v := by linarith [hv.2]
  have hnum_nn : 0 ≤ cVac β * (-v) ^ (β - 1) :=
    mul_nonneg (cVac_pos hβ).le (Real.rpow_nonneg hnv_pos.le _)
  have hsq_ge1 : 1 ≤ Real.sqrt (gSigma β v) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (gSigma_mem_Icc hβ ⟨hv.1.le, hv.2.le⟩).1
  calc cVac β * (-v) ^ (β - 1) / Real.sqrt (gSigma β v)
      ≤ cVac β * (-v) ^ (β - 1) / 1 := div_le_div_of_nonneg_left hnum_nn zero_lt_one hsq_ge1
    _ = cVac β * (-v) ^ (β - 1) := div_one _

lemma dpsiVac_sq {β v : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    (dpsiVac β v) ^ 2 = 2 * β * (2 * β - 1) * (-v) ^ (2 * β - 2) / gSigma β v := by
  unfold dpsiVac
  have hnv_pos : 0 < -v := by linarith [hv.2]
  have hg_pos : 0 < gSigma β v := gSigma_pos hβ ⟨hv.1.le, hv.2.le⟩
  rw [div_pow, mul_pow, cVac_sq hβ, Real.sq_sqrt hg_pos.le,
    ← Real.rpow_natCast ((-v) ^ (β - 1)) 2, ← Real.rpow_mul hnv_pos.le]
  have hexp : (β - 1) * ((2 : ℕ) : ℝ) = 2 * β - 2 := by push_cast; ring
  rw [hexp]

/-- Key Einstein pure-vacuum ODE cancellation:
`σ_vac''(v) + (σ_vac'(v))² + (ψ_vac'(v))² = 0` on `(-1, 0)`. -/
lemma warped_vacuum_ode {β v : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    deriv (deriv (sigmaVac β)) v + (deriv (sigmaVac β) v) ^ 2 + (deriv (psiVac β) v) ^ 2 = 0 := by
  rw [deriv2_sigmaVac_add_sq hβ hv, deriv_psiVac_eq hβ hv, dpsiVac_sq hβ hv]
  ring

lemma deriv2_psiVac_eq {β v : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    deriv (deriv (psiVac β)) v =
      cVac β * (1 - β) * (-v) ^ (β - 2) / Real.sqrt (gSigma β v) -
        (1 / 2 : ℝ) * deriv (sigmaVac β) v * dpsiVac β v := by
  have hev : deriv (psiVac β) =ᶠ[𝓝 v] dpsiVac β := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with s hs
    exact deriv_psiVac_eq hβ hs
  rw [hev.deriv_eq]
  unfold dpsiVac
  have hnv_pos : 0 < -v := by linarith [hv.2]
  have hg_pos : 0 < gSigma β v := gSigma_pos hβ ⟨hv.1.le, hv.2.le⟩
  have hsq_pos : 0 < Real.sqrt (gSigma β v) := Real.sqrt_pos.mpr hg_pos
  have hrp : HasDerivAt (fun s : ℝ => (-s) ^ (β - 1))
      ((β - 1) * (-v) ^ ((β - 1) - 1) * (-1)) v :=
    (Real.hasDerivAt_rpow_const (p := β - 1) (Or.inl hnv_pos.ne')).comp v (hasDerivAt_neg v)
  have hnum : HasDerivAt (fun s : ℝ => cVac β * (-s) ^ (β - 1))
      (cVac β * (1 - β) * (-v) ^ (β - 2)) v := by
    have hm := hrp.const_mul (cVac β)
    have hexp : (β - 1) - 1 = β - 2 := by ring
    rw [hexp] at hm
    convert hm using 1
    ring
  have hden : HasDerivAt (fun s : ℝ => Real.sqrt (gSigma β s))
      ((2 * β * (-v) ^ (2 * β - 1)) / (2 * Real.sqrt (gSigma β v))) v :=
    (hasDerivAt_gSigma hβ hv).sqrt hg_pos.ne'
  have hquot := hnum.div hden hsq_pos.ne'
  change HasDerivAt (fun s => cVac β * (-s) ^ (β - 1) / Real.sqrt (gSigma β s)) _ v at hquot
  rw [hquot.deriv, deriv_sigmaVac_eq hβ hv]
  have hsq_sq : (Real.sqrt (gSigma β v)) ^ 2 = gSigma β v := Real.sq_sqrt hg_pos.le
  rw [hsq_sq]
  have hg_ne : gSigma β v ≠ 0 := hg_pos.ne'
  have hsq_ne : Real.sqrt (gSigma β v) ≠ 0 := hsq_pos.ne'
  field_simp [hg_ne, hsq_ne]
  rw [hsq_sq]

/-- Exponential diagonal double-null metric data for the pure-vacuum super-quadratic warped-product
(Rosen gravitational wave) spacetime on `futureHorizonDomain4 = (-1, +∞)_u × (-1, 0)_v × ℝ²`:
`g_β = -4 du dv + (2 - (-v)^{2β})(e^{-2 ψ_vac(v)} dx² + e^{2 ψ_vac(v)} dy²)`. -/
def warpedVacuumExpData4 (β : ℝ) (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ExpDiagDoubleNullData4 where
  η _ _ := 0
  f₁ _ v := sigmaVac β v - psiVac β v
  f₂ _ v := sigmaVac β v + psiVac β v
  hη_smooth := contDiffOn_const
  hf₁_smooth :=
    ((contDiffOn_sigmaVac hβ).sub (contDiffOn_psiVac hβ)).comp
      contDiff_snd.contDiffOn (fun _ hp => hp.2)
  hf₂_smooth :=
    ((contDiffOn_sigmaVac hβ).add (contDiffOn_psiVac hβ)).comp
      contDiff_snd.contDiffOn (fun _ hp => hp.2)

/-- Intrinsic smooth pure-vacuum Lorentzian metric `g_β` on `futureHorizonDomain4`. -/
def warpedVacuumMetric4 (β : ℝ) (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    LorentzianMetric I₄ futureHorizonDomain4 :=
  (warpedVacuumExpData4 β hβ).toDiag.metric

/-- Global time orientation `T = ∂_u + ∂_v` on `(futureHorizonDomain4, warpedVacuumMetric4 β hβ)`. -/
def warpedVacuumTimeOrient4 (β : ℝ) (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    TimeOrientation4 (warpedVacuumMetric4 β hβ) :=
  (warpedVacuumExpData4 β hβ).toDiag.timeOrient

section WarpedCoordPartials

private lemma pderiv4_comp_coord1 {ϕ : ℝ → ℝ} {z : Vec4}
    (hϕ : DifferentiableAt ℝ ϕ (z 1)) (μ : Fin 4) :
    pderiv4 μ (fun w : Vec4 => ϕ (w 1)) z = if μ = 1 then deriv ϕ (z 1) else 0 := by
  unfold pderiv4
  have hcomp : HasFDerivAt (fun w : Vec4 => ϕ (w 1))
      (deriv ϕ (z 1) • (coordCLM4 1)) z :=
    HasDerivAt.comp_hasFDerivAt (h₂ := ϕ) (f := fun w : Vec4 => w 1) z
      hϕ.hasDerivAt (coordCLM4 1).hasFDerivAt
  rw [hcomp.fderiv, smul_apply, coordCLM4_apply, basisVec4_apply, smul_eq_mul]
  fin_cases μ <;> simp

private lemma pderiv4_second_comp_coord1 {ϕ : ℝ → ℝ}
    (hϕ : ContDiffOn ℝ (⊤ : ℕ∞) ϕ (Set.Ioo (-1) 0))
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4)) :
    pderiv4 0 (fun w : Vec4 => ϕ (w 1)) z = 0 ∧
    pderiv4 1 (fun w : Vec4 => ϕ (w 1)) z = deriv ϕ (z 1) ∧
    pderiv4 0 (pderiv4 0 (fun w : Vec4 => ϕ (w 1))) z = 0 ∧
    pderiv4 0 (pderiv4 1 (fun w : Vec4 => ϕ (w 1))) z = 0 ∧
    pderiv4 1 (pderiv4 1 (fun w : Vec4 => ϕ (w 1))) z = deriv (deriv ϕ) (z 1) := by
  have hv : z 1 ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hz.2.1, hz.2.2⟩
  have hdϕ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv ϕ) (Set.Ioo (-1) 0) :=
    hϕ.deriv_of_isOpen isOpen_Ioo (by simp)
  have hϕ_diff : ∀ w ∈ (futureHorizonDomain4 : Set Vec4), DifferentiableAt ℝ ϕ (w 1) :=
    fun w hw => (hϕ.contDiffAt (isOpen_Ioo.mem_nhds ⟨hw.2.1, hw.2.2⟩)).differentiableAt (by simp)
  have hdϕ_diff : DifferentiableAt ℝ (deriv ϕ) (z 1) :=
    (hdϕ_sm.contDiffAt (isOpen_Ioo.mem_nhds hv)).differentiableAt (by simp)
  have hev0 : pderiv4 0 (fun w : Vec4 => ϕ (w 1)) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [futureHorizonDomain4.isOpen.mem_nhds hz] with w hw
    simpa using pderiv4_comp_coord1 (hϕ_diff w hw) 0
  have hev1 : pderiv4 1 (fun w : Vec4 => ϕ (w 1)) =ᶠ[𝓝 z] fun w : Vec4 => deriv ϕ (w 1) := by
    filter_upwards [futureHorizonDomain4.isOpen.mem_nhds hz] with w hw
    simpa using pderiv4_comp_coord1 (hϕ_diff w hw) 1
  refine ⟨by simpa using pderiv4_comp_coord1 (hϕ_diff z hz) 0,
    by simpa using pderiv4_comp_coord1 (hϕ_diff z hz) 1,
    by rw [pderiv4_eq_of_eventuallyEq hev0 0, pderiv4_const],
    by rw [pderiv4_eq_of_eventuallyEq hev1 0]; simpa using pderiv4_comp_coord1 hdϕ_diff 0,
    by rw [pderiv4_eq_of_eventuallyEq hev1 1]; simpa using pderiv4_comp_coord1 hdϕ_diff 1⟩

lemma warpedVacuumExpData4_partials {β : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1)
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4)) :
    let E := warpedVacuumExpData4 β hβ
    pderiv4 0 E.η4 z = 0 ∧
    pderiv4 1 E.η4 z = 0 ∧
    pderiv4 0 (pderiv4 1 E.η4) z = 0 ∧
    pderiv4 0 E.f₁4 z = 0 ∧
    pderiv4 0 E.f₂4 z = 0 ∧
    pderiv4 1 E.f₁4 z = deriv (sigmaVac β) (z 1) - deriv (psiVac β) (z 1) ∧
    pderiv4 1 E.f₂4 z = deriv (sigmaVac β) (z 1) + deriv (psiVac β) (z 1) ∧
    pderiv4 0 (pderiv4 0 E.f₁4) z = 0 ∧
    pderiv4 0 (pderiv4 0 E.f₂4) z = 0 ∧
    pderiv4 0 (pderiv4 1 E.f₁4) z = 0 ∧
    pderiv4 0 (pderiv4 1 E.f₂4) z = 0 ∧
    pderiv4 1 (pderiv4 1 E.f₁4) z =
      deriv (deriv (sigmaVac β)) (z 1) - deriv (deriv (psiVac β)) (z 1) ∧
    pderiv4 1 (pderiv4 1 E.f₂4) z =
      deriv (deriv (sigmaVac β)) (z 1) + deriv (deriv (psiVac β)) (z 1) := by
  intro E
  have hη : E.η4 = fun _ => (0 : ℝ) := rfl
  have hf₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun v => sigmaVac β v - psiVac β v) (Set.Ioo (-1) 0) :=
    (contDiffOn_sigmaVac hβ).sub (contDiffOn_psiVac hβ)
  have hf₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun v => sigmaVac β v + psiVac β v) (Set.Ioo (-1) 0) :=
    (contDiffOn_sigmaVac hβ).add (contDiffOn_psiVac hβ)
  have h1 := pderiv4_second_comp_coord1 hf₁_sm hz
  have h2 := pderiv4_second_comp_coord1 hf₂_sm hz
  have hv : z 1 ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hz.2.1, hz.2.2⟩
  have hσ_d1 : ∀ s ∈ Set.Ioo (-1 : ℝ) 0, DifferentiableAt ℝ (sigmaVac β) s :=
    fun s hs => ((contDiffOn_sigmaVac hβ).contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)
  have hψ_d1 : ∀ s ∈ Set.Ioo (-1 : ℝ) 0, DifferentiableAt ℝ (psiVac β) s :=
    fun s hs => ((contDiffOn_psiVac hβ).contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)
  have hσ_d1_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (sigmaVac β)) (Set.Ioo (-1) 0) :=
    (contDiffOn_sigmaVac hβ).deriv_of_isOpen isOpen_Ioo (by simp)
  have hψ_d1_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (psiVac β)) (Set.Ioo (-1) 0) :=
    (contDiffOn_psiVac hβ).deriv_of_isOpen isOpen_Ioo (by simp)
  have hσ_d2 : DifferentiableAt ℝ (deriv (sigmaVac β)) (z 1) :=
    (hσ_d1_sm.contDiffAt (isOpen_Ioo.mem_nhds hv)).differentiableAt (by simp)
  have hψ_d2 : DifferentiableAt ℝ (deriv (psiVac β)) (z 1) :=
    (hψ_d1_sm.contDiffAt (isOpen_Ioo.mem_nhds hv)).differentiableAt (by simp)
  have hd_sub : deriv (fun v => sigmaVac β v - psiVac β v) (z 1) =
      deriv (sigmaVac β) (z 1) - deriv (psiVac β) (z 1) :=
    deriv_sub (hσ_d1 (z 1) hv) (hψ_d1 (z 1) hv)
  have hd_add : deriv (fun v => sigmaVac β v + psiVac β v) (z 1) =
      deriv (sigmaVac β) (z 1) + deriv (psiVac β) (z 1) :=
    deriv_add (hσ_d1 (z 1) hv) (hψ_d1 (z 1) hv)
  have hd2_sub : deriv (deriv (fun v => sigmaVac β v - psiVac β v)) (z 1) =
      deriv (deriv (sigmaVac β)) (z 1) - deriv (deriv (psiVac β)) (z 1) := by
    have hev : deriv (fun v => sigmaVac β v - psiVac β v) =ᶠ[𝓝 (z 1)]
        fun s => deriv (sigmaVac β) s - deriv (psiVac β) s := by
      filter_upwards [isOpen_Ioo.mem_nhds hv] with s hs
      exact deriv_sub (hσ_d1 s hs) (hψ_d1 s hs)
    rw [hev.deriv_eq]
    exact deriv_sub hσ_d2 hψ_d2
  have hd2_add : deriv (deriv (fun v => sigmaVac β v + psiVac β v)) (z 1) =
      deriv (deriv (sigmaVac β)) (z 1) + deriv (deriv (psiVac β)) (z 1) := by
    have hev : deriv (fun v => sigmaVac β v + psiVac β v) =ᶠ[𝓝 (z 1)]
        fun s => deriv (sigmaVac β) s + deriv (psiVac β) s := by
      filter_upwards [isOpen_Ioo.mem_nhds hv] with s hs
      exact deriv_add (hσ_d1 s hs) (hψ_d1 s hs)
    rw [hev.deriv_eq]
    exact deriv_add hσ_d2 hψ_d2
  have hpη0 : pderiv4 0 E.η4 z = 0 := by rw [hη, pderiv4_const]
  have hpη1 : pderiv4 1 E.η4 z = 0 := by rw [hη, pderiv4_const]
  have hpη01 : pderiv4 0 (pderiv4 1 E.η4) z = 0 := by
    have : pderiv4 1 E.η4 = fun _ => (0 : ℝ) := by
      ext w; rw [hη, pderiv4_const]
    rw [this, pderiv4_const]
  exact ⟨hpη0, hpη1, hpη01, h1.1, h2.1,
    h1.2.1.trans hd_sub, h2.2.1.trans hd_add,
    h1.2.2.1, h2.2.2.1, h1.2.2.2.1, h2.2.2.2.1,
    h1.2.2.2.2.trans hd2_sub, h2.2.2.2.2.trans hd2_add⟩

end WarpedCoordPartials

/-- Every member of the super-quadratic warped-product Rosen gravitational wave family
`(futureHorizonDomain4, warpedVacuumMetric4 β hβ)` (`β ∈ (1/2, 1)`) is an exact four-dimensional
pure Einstein vacuum spacetime (`Ric = 0`). -/
theorem warpedVacuumMetric4_isVacuum (β : ℝ) (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    (warpedVacuumMetric4 β hβ).IsVacuum := by
  unfold warpedVacuumMetric4
  rw [ExpDiagDoubleNullData4.isVacuum_iff_ricciVal_zero]
  intro z hz
  obtain ⟨hη0, hη1, hη01, hf₁0, hf₂0, hf₁1, hf₂1, hf₁00, hf₂00, hf₁01, hf₂01, hf₁11, hf₂11⟩ :=
    warpedVacuumExpData4_partials hβ hz
  have hv : z 1 ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hz.2.1, hz.2.2⟩
  have hode := warped_vacuum_ode hβ hv
  unfold ExpDiagDoubleNullData4.ricciVal
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hη0, hη1, hη01, hf₁0, hf₂0, hf₁1, hf₂1, hf₁00, hf₂00, hf₁01, hf₂01, hf₁11, hf₂11]
  refine ⟨by ring, by ring, ?_, ?_, ?_⟩
  · linarith [hode]
  · simp
  · simp

/-! ## Section 3: Supercritical Tidal Curvature Blow-Up (`p ≥ 1 / (1 - β)`) -/

/-- Exact semi-orthonormal tidal curvature lower bound on `futureHorizonDomain4` for
`warpedVacuumExpData4 β hβ` with `v_opt(v) = v` (`vp = 1`). -/
lemma warpedVacuum_orthRiemann1313_ge {β : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1)
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4)) :
    (cVac β * (1 - β) / Real.sqrt 2) * (-z 1) ^ (β - 2) ≤
      (warpedVacuumExpData4 β hβ).orthRiemann1313 1 z := by
  obtain ⟨_, hη1, _, _, _, _, hf₂1, _, _, _, _, _, hf₂11⟩ :=
    warpedVacuumExpData4_partials hβ hz
  have hv : z 1 ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hz.2.1, hz.2.2⟩
  have hode := warped_vacuum_ode hβ hv
  unfold ExpDiagDoubleNullData4.orthRiemann1313
  rw [hη1, hf₂1, hf₂11]
  have halg : (deriv (deriv (sigmaVac β)) (z 1) + deriv (deriv (psiVac β)) (z 1) +
      (deriv (sigmaVac β) (z 1) + deriv (psiVac β) (z 1)) ^ 2 -
      2 * 0 * (deriv (sigmaVac β) (z 1) + deriv (psiVac β) (z 1))) / 1 ^ 2 =
      (deriv (deriv (sigmaVac β)) (z 1) + (deriv (sigmaVac β) (z 1)) ^ 2 +
        (deriv (psiVac β) (z 1)) ^ 2) +
      deriv (deriv (psiVac β)) (z 1) + 2 * deriv (sigmaVac β) (z 1) * deriv (psiVac β) (z 1) := by
    ring
  rw [halg, hode, zero_add, deriv2_psiVac_eq hβ hv, deriv_psiVac_eq hβ hv]
  have hcross_nn : 0 ≤ (3 / 2 : ℝ) * deriv (sigmaVac β) (z 1) * dpsiVac β (z 1) :=
    mul_nonneg (mul_nonneg (by norm_num) (deriv_sigmaVac_pos hβ hv).le) (dpsiVac_pos hβ hv).le
  have hnv_pos : 0 < -z 1 := by linarith [hv.2]
  have hnum_nn : 0 ≤ cVac β * (1 - β) * (-z 1) ^ (β - 2) :=
    mul_nonneg (mul_nonneg (cVac_pos hβ).le (by linarith [hβ.2]))
      (Real.rpow_nonneg hnv_pos.le _)
  have hg_pos : 0 < gSigma β (z 1) := gSigma_pos hβ ⟨hv.1.le, hv.2.le⟩
  have hsq_le : Real.sqrt (gSigma β (z 1)) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (gSigma_mem_Icc hβ ⟨hv.1.le, hv.2.le⟩).2
  have hdiv_ge : (cVac β * (1 - β) / Real.sqrt 2) * (-z 1) ^ (β - 2) ≤
      cVac β * (1 - β) * (-z 1) ^ (β - 2) / Real.sqrt (gSigma β (z 1)) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left hnum_nn (Real.sqrt_pos.mpr hg_pos) hsq_le
  linarith

/-- `TidalGaugeSpec4` instantiation for `warpedVacuumExpData4 β hβ` with `V_max = 1`,
`v_opt(v) = v`, and `u_aff(u) = 3 + u`. -/
def warpedTidalSpec4 (β : ℝ) (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ExpDiagDoubleNullData4.TidalGaugeSpec4 (warpedVacuumExpData4 β hβ) :=
  let H_env : ℝ → ℝ := fun v => if v < 0 then (8 + 4 * cVac β) * (-v) ^ (β - 1) else 0
  let R_env : ℝ → ℝ := fun v => if v < 0 then (-v) ^ (β - 2) else 0
  have hdu_aff : ∀ u : ℝ, deriv (fun t : ℝ => 3 + t) u = 1 := by
    intro u; exact ((hasDerivAt_id u).const_add (3 : ℝ)).deriv
  have hdu_aff2 : ∀ u : ℝ, deriv (deriv (fun t : ℝ => 3 + t)) u = 0 := by
    intro u
    have : deriv (fun t : ℝ => 3 + t) = fun _ => (1 : ℝ) := funext hdu_aff
    rw [this, deriv_const]
  have hdv_opt : ∀ v : ℝ, deriv (fun s : ℝ => s) v = 1 := fun v => congrFun deriv_id'' v
  have hdv_opt2 : ∀ v : ℝ, deriv (deriv (fun s : ℝ => s)) v = 0 := by
    intro v
    have : deriv (fun s : ℝ => s) = fun _ => (1 : ℝ) := funext hdv_opt
    rw [this, deriv_const]
  have hH_meas : Measurable H_env :=
    Measurable.ite isOpen_Iio.measurableSet
      (measurable_const.mul (measurable_neg.pow_const (β - 1))) measurable_const
  have hH_l2 : MemLp H_env (ENNReal.ofReal 2) (volume.restrict (Set.Ioo (-1) 0)) := by
    have hpow := memLp_neg_rpow_Ioo (b := 1) (r := β - 1) (p := 2) zero_lt_one
      (by norm_num) (by linarith [hβ.1])
    have hmul := hpow.const_mul (8 + 4 * cVac β)
    refine hmul.ae_eq (Filter.Eventually.of_forall fun v => ?_)
    dsimp only [H_env]
    by_cases hv : v < 0 <;> simp [hv]
  have hH_int : Integrable H_env (volume.restrict (Set.Ioo (-1) 0)) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 0)) :=
      ⟨lt_of_le_of_lt
        ((volume.restrict_apply_univ _).trans_le (measure_mono Set.Ioo_subset_Icc_self))
        (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 0)).measure_lt_top⟩
    exact (hH_l2.mono_exponent (by norm_num : ENNReal.ofReal 1 ≤ ENNReal.ofReal 2)).integrable
      (by simp)
  have hf_sum_le : ∀ z ∈ (futureHorizonDomain4 : Set Vec4),
      |pderiv4 1 (warpedVacuumExpData4 β hβ).f₁4 z| +
        |pderiv4 1 (warpedVacuumExpData4 β hβ).f₂4 z| ≤ H_env (z 1) / 2 := by
    intro z hz
    obtain ⟨_, _, _, _, _, hf₁1, hf₂1, _, _, _, _, _, _⟩ :=
      warpedVacuumExpData4_partials hβ hz
    have hv : z 1 ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hz.2.1, hz.2.2⟩
    rw [hf₁1, hf₂1, deriv_psiVac_eq hβ hv]
    dsimp only [H_env]
    simp only [hv.2, ↓reduceIte]
    have hσ_pos := deriv_sigmaVac_pos hβ hv
    have hσ_le2 := deriv_sigmaVac_le_two hβ hv
    have hψ_pos := dpsiVac_pos hβ hv
    have hψ_le := dpsiVac_le hβ hv
    have hnv_pos : 0 < -z 1 := by linarith [hv.2]
    have hnv_le1 : -z 1 ≤ 1 := by linarith [hv.1]
    have hrp_ge1 : 1 ≤ (-z 1) ^ (β - 1) := by
      have : (-z 1) ^ (1 - β) ≤ 1 := Real.rpow_le_one hnv_pos.le hnv_le1 (by linarith [hβ.2])
      have hinv : ((-z 1) ^ (1 - β))⁻¹ = (-z 1) ^ (β - 1) := by
        rw [← Real.rpow_neg hnv_pos.le]; ring_nf
      rw [← hinv]
      exact one_le_inv₀ (Real.rpow_pos_of_pos hnv_pos _) |>.mpr this
    have htri1 : |deriv (sigmaVac β) (z 1) - dpsiVac β (z 1)| ≤
        deriv (sigmaVac β) (z 1) + dpsiVac β (z 1) := by
      have := abs_add_le (deriv (sigmaVac β) (z 1)) (-dpsiVac β (z 1))
      rwa [← sub_eq_add_neg, abs_of_pos hσ_pos, abs_neg, abs_of_pos hψ_pos] at this
    have htri2 : |deriv (sigmaVac β) (z 1) + dpsiVac β (z 1)| =
        deriv (sigmaVac β) (z 1) + dpsiVac β (z 1) :=
      abs_of_pos (add_pos hσ_pos hψ_pos)
    have hσ_rpow : deriv (sigmaVac β) (z 1) ≤ 2 * (-z 1) ^ (β - 1) := by
      nlinarith [hσ_le2, hrp_ge1]
    have hexpand : (8 + 4 * cVac β) * (-z 1) ^ (β - 1) / 2 =
        4 * (-z 1) ^ (β - 1) + 2 * (cVac β * (-z 1) ^ (β - 1)) := by ring
    linarith
  { V_max := 1
    hV_max_pos := zero_lt_one
    v_opt := fun v => v
    u_aff := fun u => 3 + u
    hv_opt_smooth := contDiffOn_id
    hu_aff_smooth := contDiffOn_const.add contDiffOn_id
    hv_opt_range := fun _ hv => hv
    hv_opt_deriv_pos := fun v _ => by rw [hdv_opt v]; exact zero_lt_one
    hv_opt_tendsto_zero := nhdsWithin_le_nhds
    hu_aff_pos := fun u hu => by linarith
    hu_aff_deriv_pos := fun u _ => by rw [hdu_aff u]; exact zero_lt_one
    hu_aff_tendsto_top := Filter.tendsto_atTop_add_const_left _ 3 Filter.tendsto_id
    Φ_lapse := fun _ => 2
    hΦ_cont := continuous_const
    hlam_le := fun z _ => by
      rw [hdv_opt (z 1), hdu_aff (z 0)]
      change 2 * Real.exp (2 * 0) / (1 * 1) ≤ 2
      simp
    H_opt := H_env
    C_opt := 0
    hH_opt_meas := hH_meas
    hH_opt_nn := fun v => by
      dsimp only [H_env]
      split_ifs with hv
      · exact mul_nonneg (by linarith [cVac_pos hβ]) (Real.rpow_nonneg (by linarith) _)
      · exact le_rfl
    hH_opt_int := hH_int
    hC_opt_nn := le_rfl
    hray_U_v := fun z hz => by
      rw [hdv_opt (z 1), div_one]
      have := hf_sum_le z hz
      linarith
    hray_U_u := fun z hz => by
      obtain ⟨hη0, _, _, _, _, _, _, _, _, _, _, _, _⟩ := warpedVacuumExpData4_partials hβ hz
      rw [hdu_aff2 (z 0), hη0, hdu_aff (z 0)]
      simp
    hray_V_v := fun z hz => by
      obtain ⟨_, hη1, _, _, _, _, _, _, _, _, _, _, _⟩ := warpedVacuumExpData4_partials hβ hz
      rw [hdv_opt2 (z 1), hη1, hdv_opt (z 1)]
      have hnn : 0 ≤ H_env (z 1) := by
        dsimp only [H_env]; simp only [hz.2.2, ↓reduceIte]
        exact mul_nonneg (by linarith [cVac_pos hβ]) (Real.rpow_nonneg (by linarith [hz.2.2]) _)
      simpa using hnn
    hray_V_u := fun z hz => by
      obtain ⟨_, _, _, hf₁0, hf₂0, _, _, _, _, _, _, _, _⟩ := warpedVacuumExpData4_partials hβ hz
      rw [hf₁0, hf₂0, hdu_aff (z 0)]
      simp
    H_conn := H_env
    hH_conn_meas := hH_meas
    hH_conn_nn := fun v => by
      dsimp only [H_env]
      split_ifs with hv
      · exact mul_nonneg (by linarith [cVac_pos hβ]) (Real.rpow_nonneg (by linarith) _)
      · exact le_rfl
    hH_conn_l2 := hH_l2
    hconn_band_scalar := fun _U₁ _U₂ _ _ => by
      refine ⟨1, zero_le_one, fun z hz _ => ?_⟩
      obtain ⟨hη0, hη1, _, hf₁0, hf₂0, _, _, _, _, _, _, _, _⟩ :=
        warpedVacuumExpData4_partials hβ hz
      unfold ExpDiagDoubleNullData4.connCoeffSum
      rw [hdv_opt (z 1), hdv_opt2 (z 1), hdu_aff (z 0), hdu_aff2 (z 0), hη0, hη1, hf₁0, hf₂0]
      change |0 - 2 * 0 * 1| / 1 ^ 2 + 1 / 2 * 1 / Real.exp (2 * 0) * (|0| + |0|) +
        |0 - 2 * 0 * 1| / 1 ^ 2 +
        1 / 2 * 1 / Real.exp (2 * 0) *
          (|pderiv4 1 (warpedVacuumExpData4 β hβ).f₁4 z| +
            |pderiv4 1 (warpedVacuumExpData4 β hβ).f₂4 z|) +
        (|0| + |0|) / 1 +
        (|pderiv4 1 (warpedVacuumExpData4 β hβ).f₁4 z| +
          |pderiv4 1 (warpedVacuumExpData4 β hβ).f₂4 z|) / 1 ≤ 1 * (1 + H_env (z 1))
      simp only [Real.exp_zero, mul_zero, abs_zero, add_zero, div_one, one_mul]
      have hsum := hf_sum_le z hz
      have hH_nn : 0 ≤ H_env (z 1) := by
        dsimp only [H_env]; simp only [hz.2.2, ↓reduceIte]
        exact mul_nonneg (by linarith [cVac_pos hβ]) (Real.rpow_nonneg (by linarith [hz.2.2]) _)
      linarith
    hricci11 := fun z hz => by
      have hv_vac := warpedVacuumMetric4_isVacuum β hβ
      unfold warpedVacuumMetric4 at hv_vac
      exact ((ExpDiagDoubleNullData4.isVacuum_iff_ricciVal_zero _).mp hv_vac z hz).2.2.1
    R_low := R_env
    hR_low_cont := fun v hv => by
      have hc : ContinuousAt (fun s : ℝ => (-s) ^ (β - 2)) v :=
        (Real.continuousAt_rpow_const (-v) (β - 2) (Or.inl (by linarith [hv.2]))).comp
          continuous_neg.continuousAt
      have hev : R_env =ᶠ[𝓝 v] fun s : ℝ => (-s) ^ (β - 2) := by
        filter_upwards [isOpen_Ioo.mem_nhds hv] with s hs
        simp [R_env, hs.2]
      exact (hc.congr hev.symm).continuousWithinAt
    hR_low_nn := fun v => by
      dsimp only [R_env]
      split_ifs with hv
      · exact Real.rpow_nonneg (by linarith) _
      · exact le_rfl
    H_rem := fun _ => 0
    hH_rem_meas := measurable_const
    hH_rem_nn := fun _ => le_rfl
    hH_rem_int := integrable_zero _ _ _
    hR_band_scalar := fun _U₁ _U₂ _ _ => by
      have hc_low_pos : 0 < cVac β * (1 - β) / Real.sqrt 2 :=
        div_pos (mul_pos (cVac_pos hβ) (by linarith [hβ.2]))
          (Real.sqrt_pos.mpr (by norm_num))
      refine ⟨cVac β * (1 - β) / Real.sqrt 2, 0, hc_low_pos, le_rfl, fun z hz _ => ?_⟩
      dsimp only
      rw [hdv_opt (z 1)]
      refine ⟨?_, ?_⟩
      · dsimp only [R_env]
        simp only [hz.2.2, ↓reduceIte]
        exact warpedVacuum_orthRiemann1313_ge hβ hz
      · obtain ⟨hη0, _, hη01, hf₁0, hf₂0, _, _, hf₁00, hf₂00, hf₁01, hf₂01, _, _⟩ :=
          warpedVacuumExpData4_partials hβ hz
        unfold ExpDiagDoubleNullData4.orthRiemann0101 ExpDiagDoubleNullData4.orthRiemann0202
          ExpDiagDoubleNullData4.orthRiemann0303 ExpDiagDoubleNullData4.orthRiemann2323
          ExpDiagDoubleNullData4.orthRiemann0212 ExpDiagDoubleNullData4.orthRiemann0313
        simp [hη0, hη01, hf₁0, hf₂0, hf₁00, hf₂00, hf₁01, hf₂01] }

/-- Supercritical and critical future `C⁰ ∩ W^{1,p}_{loc}` inextendibility of
`(futureHorizonDomain4, warpedVacuumMetric4 β hβ, warpedVacuumTimeOrient4 β hβ)` across all
`p ≥ 1 / (1 - β)`. -/
theorem not_isFutureC0W1pLocExtendible4_warpedVacuum
    {β : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) {p : ℝ}
    (hp : 1 / (1 - β) ≤ p) :
    ¬ IsFutureC0W1pLocExtendible4 (warpedVacuumMetric4 β hβ) (warpedVacuumTimeOrient4 β hβ) p := by
  have h1mβ_pos : 0 < 1 - β := by linarith [hβ.2]
  have hp2 : 2 ≤ p := by
    have hgt2 : 2 < 1 / (1 - β) := by
      rw [lt_div_iff₀ h1mβ_pos]; linarith [hβ.1]
    linarith
  apply ExpDiagDoubleNullData4.not_isFutureC0W1pLocExtendible4_of_spec
    (warpedVacuumExpData4 β hβ) (warpedTidalSpec4 β hβ) hp2
  intro δ hδ hLp
  change δ ∈ Set.Ioo (0 : ℝ) 1 at hδ
  -- Evaluate ∫ v in Set.Ioo (-δ) (-σ), R_low v = (σ ^ (β - 1) - δ ^ (β - 1)) / (1 - β) on σ ∈ Ioo 0 δ
  have hint_eval : ∀ σ ∈ Set.Ioo (0 : ℝ) δ,
      (∫ v in Set.Ioo (-δ) (-σ), (warpedTidalSpec4 β hβ).R_low v) =
        (σ ^ (β - 1) - δ ^ (β - 1)) / (1 - β) := by
    intro σ hσ
    have hlt : -δ < -σ := by linarith [hσ.2]
    let F : ℝ → ℝ := fun v => (-v) ^ (β - 1) / (1 - β)
    have hftc : (∫ v in (-δ)..(-σ), (-v) ^ (β - 2)) = F (-σ) - F (-δ) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
        (f' := fun v => (-v) ^ (β - 2)) (fun v hv => ?_) ?_
      · rw [Set.uIcc_of_le hlt.le] at hv
        have hnv : 0 < -v := by linarith [hv.2, hσ.1]
        have hrp : HasDerivAt (fun s : ℝ => (-s) ^ (β - 1))
            ((β - 1) * (-v) ^ ((β - 1) - 1) * (-1)) v :=
          (Real.hasDerivAt_rpow_const (p := β - 1) (Or.inl hnv.ne')).comp v (hasDerivAt_neg v)
        have hdiv := hrp.div_const (1 - β)
        convert hdiv using 1
        have hexp : (β - 1) - 1 = β - 2 := by ring
        rw [hexp]
        field_simp [h1mβ_pos.ne']
        ring
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hlt.le]
        intro v hv
        have hnv : -v ≠ 0 := by linarith [hv.2, hσ.1]
        exact ((Real.continuousAt_rpow_const (-v) (β - 2) (Or.inl hnv)).comp
          continuous_neg.continuousAt).continuousWithinAt
    have heq_int : (∫ v in Set.Ioo (-δ) (-σ), (warpedTidalSpec4 β hβ).R_low v) =
        ∫ v in (-δ)..(-σ), (-v) ^ (β - 2) := by
      rw [intervalIntegral.integral_of_le hlt.le, Measure.restrict_congr_set (Ioc_ae_eq_Ioo' _ _)]
      refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun v hv => ?_
      have hv_neg : v < 0 := lt_trans hv.2 (neg_lt_zero.mpr hσ.1)
      change (if v < 0 then (-v) ^ (β - 2) else 0) = (-v) ^ (β - 2)
      simp [hv_neg]
    rw [heq_int, hftc]
    dsimp [F]
    rw [neg_neg, neg_neg, sub_div]
  -- Deduce MemLp (fun σ => σ ^ (β - 1)) on Ioo 0 δ, contradicting not_memLp_rpow_Ioo_of_le!
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) δ)) :=
    ⟨lt_of_le_of_lt
      ((volume.restrict_apply_univ _).trans_le (measure_mono Set.Ioo_subset_Icc_self))
      (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) δ)).measure_lt_top⟩
  have hLp_lin : MemLp
      (fun σ : ℝ => (1 - β) * ((∫ v in Set.Ioo (-δ) (-σ), (warpedTidalSpec4 β hβ).R_low v) +
        δ ^ (β - 1) / (1 - β)))
      (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 δ)) :=
    (hLp.add (memLp_const (δ ^ (β - 1) / (1 - β)))).const_mul (1 - β)
  have hLp_rpow : MemLp (fun σ : ℝ => σ ^ (β - 1))
      (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 δ)) := by
    refine hLp_lin.ae_eq ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with σ hσ
    rw [hint_eval σ hσ]
    field_simp [h1mβ_pos.ne']
    ring
  have hrp_le : (β - 1) * p ≤ -1 := by
    have h1 : 1 ≤ p * (1 - β) := (div_le_iff₀ h1mβ_pos).mp hp
    linarith
  exact not_memLp_rpow_Ioo_of_le hδ.1 hδ.2.le (by linarith) hrp_le hLp_rpow

/-! ## Section 4: Subcritical Even-Reflection Extension (`1 ≤ p < 1 / (1 - β)`) and Exact Spectrum -/

/-- Identity horizon coordinate re-indexing `W_emb(u, v) = v` on `(-1, +∞)_u × [-1, 0]_v`
(`V_max = 1`). -/
def idHorizonCoordChange4 : HorizonCoordChange4 1 where
  hV_max := zero_lt_one
  W_emb _ v := v
  hW_cont := continuousOn_snd
  hW_smooth := contDiffOn_snd
  hW_bot _ _ := rfl
  hW_top _ _ := rfl
  hW_deriv_pos _ _ v _ := by rw [congrFun deriv_id'' v]; exact zero_lt_one

/-- `EvenReflectionExtensionSpec4` instantiation for `warpedVacuumExpData4 β hβ` at every
subcritical exponent `1 ≤ p < 1 / (1 - β)`. -/
def warpedEvenReflectionSpec4 (β : ℝ) (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1)
    {p : ℝ} (hp1 : 1 ≤ p) (hp_lt : p < 1 / (1 - β)) :
    EvenReflectionExtensionSpec4 (warpedVacuumExpData4 β hβ).toDiag p :=
  let E_dom : ℝ → ℝ := fun r => if 0 < r then r ^ (β - 1) else 0
  have h1mβ_pos : 0 < 1 - β := by linarith [hβ.2]
  have hE_meas : Measurable E_dom :=
    Measurable.ite isOpen_Ioi.measurableSet (measurable_id.pow_const (β - 1)) measurable_const
  have hE_anti : AntitoneOn E_dom (Set.Ioo 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hle
    dsimp only [E_dom]
    simp only [hr₁.1, hr₂.1, ↓reduceIte]
    have hinv1 : r₁ ^ (β - 1) = (r₁ ^ (1 - β))⁻¹ := by
      rw [← Real.rpow_neg hr₁.1.le]; ring_nf
    have hinv2 : r₂ ^ (β - 1) = (r₂ ^ (1 - β))⁻¹ := by
      rw [← Real.rpow_neg hr₂.1.le]; ring_nf
    rw [hinv1, hinv2]
    exact inv_anti₀ (Real.rpow_pos_of_pos hr₁.1 _)
      (Real.rpow_le_rpow hr₁.1.le hle (by linarith [hβ.2]))
  have hE_Lp : MemLp E_dom (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 1)) := by
    have hrp : -1 < (β - 1) * p := by
      have : (1 - β) * p < 1 := by
        have := (lt_div_iff₀ h1mβ_pos).mp hp_lt
        linarith
      linarith
    exact memLp_pos_rpow_Ioo zero_lt_one (lt_of_lt_of_le zero_lt_one hp1) hrp
  -- Helper proving ReflectedHalfCoeffSpec4 1 E_dom for w ↦ exp(2 * (sigmaVac β w ± psiVac β w))
  have hF_spec : ∀ sgn : ℝ, |sgn| = 1 →
      ReflectedHalfCoeffSpec4 1 E_dom
        (fun _u w => Real.exp (2 * (sigmaVac β w + sgn * psiVac β w))) := by
    intro sgn hsgn
    let φ : ℝ → ℝ := fun w => 2 * (sigmaVac β w + sgn * psiVac β w)
    have hφ_cont : ContinuousOn φ (Set.Icc (-1) 0) :=
      continuousOn_const.mul ((continuousOn_sigmaVac hβ).add
        (continuousOn_const.mul (continuousOn_psiVac hβ)))
    have hφ_sm : ContDiffOn ℝ (⊤ : ℕ∞) φ (Set.Ioo (-1) 0) :=
      contDiffOn_const.mul ((contDiffOn_sigmaVac hβ).add
        (contDiffOn_const.mul (contDiffOn_psiVac hβ)))
    have hφ_exp_cont : ContinuousOn (fun w => Real.exp (φ w)) (Set.Icc (-1) 0) :=
      Real.continuous_exp.comp_continuousOn hφ_cont
    have hφ_exp_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => Real.exp (φ w)) (Set.Ioo (-1) 0) :=
      Real.contDiff_exp.comp_contDiffOn hφ_sm
    obtain ⟨M_exp, hM_exp⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_exp_cont
    refine
      { h_cont := (hφ_exp_cont.mono Set.Ioc_subset_Icc_self).comp
          continuousOn_snd (fun _ hq => hq.2)
        h_c1 := (hφ_exp_sm.of_le (by simp)).comp
          contDiffOn_snd (fun _ hq => hq.2)
        h_bound := fun _u₁ _u₂ w_max _ _ _ hw_lt => by
          let C_box : ℝ := |M_exp| * (4 + 2 * cVac β)
          have hC_nn : 0 ≤ C_box :=
            mul_nonneg (abs_nonneg _) (by linarith [cVac_pos hβ])
          refine ⟨C_box, hC_nn, fun u _hu w hw => ?_⟩
          have hnw : 0 < -w := neg_pos.mpr hw.2
          have h1pE_nn : 0 ≤ 1 + E_dom (-w) := by
            have hE_nn : 0 ≤ E_dom (-w) := by
              change 0 ≤ if 0 < -w then (-w) ^ (β - 1) else 0
              simp only [hnw, ↓reduceIte]
              exact Real.rpow_nonneg hnw.le (β - 1)
            linarith
          refine ⟨by rw [deriv_const, abs_zero]; exact mul_nonneg hC_nn h1pE_nn, ?_⟩
          have hw_Ioo : w ∈ Set.Ioo (-1 : ℝ) 0 := ⟨lt_trans (neg_lt_neg hw_lt) hw.1, hw.2⟩
          have hdφ : HasDerivAt (fun s => Real.exp (φ s))
              (Real.exp (φ w) * (2 * (deriv (sigmaVac β) w + sgn * dpsiVac β w))) w := by
            have hd1 := ((hasDerivAt_sigmaVac hβ hw_Ioo).add
              ((hasDerivAt_psiVac hβ hw_Ioo).const_mul sgn)).const_mul 2
            rw [← deriv_sigmaVac_eq hβ hw_Ioo] at hd1
            exact hd1.exp
          rw [hdφ.deriv, abs_mul, abs_mul]
          have hexp_le : |Real.exp (φ w)| ≤ |M_exp| :=
            (Real.norm_eq_abs _ ▸ hM_exp w ⟨hw_Ioo.1.le, hw_Ioo.2.le⟩).trans (le_abs_self _)
          have hsum_le : |(2 : ℝ)| * |deriv (sigmaVac β) w + sgn * dpsiVac β w| ≤
              (4 + 2 * cVac β) * (1 + E_dom (-w)) := by
            dsimp only [E_dom]
            simp only [hnw, ↓reduceIte]
            have htri : |deriv (sigmaVac β) w + sgn * dpsiVac β w| ≤
                |deriv (sigmaVac β) w| + |sgn| * |dpsiVac β w| :=
              (abs_add_le _ _).trans (by rw [abs_mul])
            rw [hsgn, one_mul, abs_of_pos (deriv_sigmaVac_pos hβ hw_Ioo),
              abs_of_pos (dpsiVac_pos hβ hw_Ioo)] at htri
            have hσ2 := deriv_sigmaVac_le_two hβ hw_Ioo
            have hψ_le := dpsiVac_le hβ hw_Ioo
            have h2_abs : |(2 : ℝ)| = 2 := by norm_num
            rw [h2_abs]
            have hE_nn : 0 ≤ (-w) ^ (β - 1) := Real.rpow_nonneg hnw.le _
            have hc_pos := cVac_pos hβ
            nlinarith
          calc |Real.exp (φ w)| * (|(2 : ℝ)| * |deriv (sigmaVac β) w + sgn * dpsiVac β w|)
              ≤ |M_exp| * ((4 + 2 * cVac β) * (1 + E_dom (-w))) :=
                mul_le_mul hexp_le hsum_le (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
            _ = C_box * (1 + E_dom (-w)) := by ring }
  { hp1 := hp1
    V_max := 1
    coord := idHorizonCoordChange4
    s₀_half := fun _ _ => 0
    A_half := fun _ _ => 1
    F₁_half := fun _ w => Real.exp (2 * (sigmaVac β w - psiVac β w))
    F₂_half := fun _ w => Real.exp (2 * (sigmaVac β w + psiVac β w))
    E_dom := E_dom
    hE_meas := hE_meas
    hE_nonneg := fun r hr => by
      dsimp only [E_dom]; simp only [hr.1, ↓reduceIte]
      exact Real.rpow_nonneg hr.1.le _
    hE_anti := hE_anti
    hE_Lp := hE_Lp
    hs₀_spec := reflectedHalfCoeffSpec4_zero 1 E_dom
    hA_spec :=
      { h_cont := continuousOn_const
        h_c1 := contDiffOn_const
        h_bound := fun _ _ _ _ _ _ _ => ⟨0, le_rfl, fun _ _ _ _ => by simp⟩ }
    hF₁_spec := by
      convert hF_spec (-1) (by norm_num) using 1
      ext u w; ring_nf
    hF₂_spec := by
      convert hF_spec 1 (by norm_num) using 1
      ext u w; ring_nf
    hA_half_pos := fun _ _ _ _ => zero_lt_one
    hF₁_half_pos := fun _ _ _ _ => Real.exp_pos _
    hF₂_half_pos := fun _ _ _ _ => Real.exp_pos _
    hisom_uu := fun _ _ v _ => by
      change (0 : ℝ) = 4 * 1 * deriv (fun _t : ℝ => v) _
      rw [deriv_const]; ring
    hisom_uv := fun _ _ v _ => by
      change 1 * deriv (fun s : ℝ => s) v = Real.exp (2 * 0)
      rw [deriv_id'']; simp
    hisom_11 := fun _ _ _ _ => rfl
    hisom_22 := fun _ _ _ _ => rfl }

/-- Subcritical future `C⁰ ∩ W^{1,p}_{loc}` extendibility of
`(futureHorizonDomain4, warpedVacuumMetric4 β hβ, warpedVacuumTimeOrient4 β hβ)` across all
`1 ≤ p < 1 / (1 - β)`. -/
theorem isFutureC0W1pLocExtendible4_warpedVacuum
    {β : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) {p : ℝ}
    (hp1 : 1 ≤ p) (hp_lt : p < 1 / (1 - β)) :
    IsFutureC0W1pLocExtendible4 (warpedVacuumMetric4 β hβ) (warpedVacuumTimeOrient4 β hβ) p :=
  isFutureC0W1pLocExtendible4_of_evenReflection (warpedEvenReflectionSpec4 β hβ hp1 hp_lt)

/-- **Main Theorem II (Exact Super-Quadratic Pure-Vacuum Future Sobolev Extension Spectrum):**
For every `β ∈ (1/2, 1)`, the four-dimensional pure Einstein vacuum warped-product Rosen
gravitational wave spacetime
`(futureHorizonDomain4, warpedVacuumMetric4 β hβ, warpedVacuumTimeOrient4 β hβ)` satisfies
`IsVacuum` and has exact future continuous Sobolev extension spectrum
`futureSobolevSpectrum4 = [1, 1 / (1 - β))` (`p_* = 1 / (1 - β) ∈ (2, ∞)`). -/
theorem futureSobolevSpectrum4_warpedVacuum
    (β : ℝ) (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    (warpedVacuumMetric4 β hβ).IsVacuum ∧
    futureSobolevSpectrum4 (warpedVacuumMetric4 β hβ) (warpedVacuumTimeOrient4 β hβ) =
      Set.Ico 1 (1 / (1 - β)) := by
  refine ⟨warpedVacuumMetric4_isVacuum β hβ, ?_⟩
  ext p
  simp only [futureSobolevSpectrum4, Set.mem_Ico]; change (1 ≤ p ∧ IsFutureC0W1pLocExtendible4 _ _ p) ↔ _
  constructor
  · rintro ⟨hp1, hext⟩
    refine ⟨hp1, ?_⟩
    by_contra hnot_lt
    push Not at hnot_lt
    exact not_isFutureC0W1pLocExtendible4_warpedVacuum hβ hnot_lt hext
  · rintro ⟨hp1, hp_lt⟩
    exact ⟨hp1, isFutureC0W1pLocExtendible4_warpedVacuum hβ hp1 hp_lt⟩

/-- Equivalent parameterization by any prescribed critical Sobolev threshold `p_* ∈ (2, ∞)`:
setting `β = 1 - 1 / p_* ∈ (1/2, 1)` produces a pure four-dimensional Einstein vacuum spacetime
with exact future Sobolev extension spectrum `[1, p_*)`. -/
theorem exists_pureVacuum_futureSobolevSpectrum4_Ico
    (p_star : ℝ) (hp_star : 2 < p_star) :
    let β : ℝ := 1 - 1 / p_star
    ∃ hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1,
      (warpedVacuumMetric4 β hβ).IsVacuum ∧
      futureSobolevSpectrum4 (warpedVacuumMetric4 β hβ) (warpedVacuumTimeOrient4 β hβ) =
        Set.Ico 1 p_star := by
  intro β
  have hp_pos : 0 < p_star := by linarith
  have hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
    dsimp [β]
    refine ⟨?_, ?_⟩
    · have : 1 / p_star < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hp_star
      linarith
    · have : 0 < 1 / p_star := one_div_pos.mpr hp_pos
      linarith
  refine ⟨hβ, warpedVacuumMetric4_isVacuum β hβ, ?_⟩
  rw [(futureSobolevSpectrum4_warpedVacuum β hβ).2]
  have hp_eq : 1 / (1 - β) = p_star := by
    dsimp [β]
    field_simp [hp_pos.ne']
    ring
  rw [hp_eq]

end TruthMines.StrongCosmicCensorship
