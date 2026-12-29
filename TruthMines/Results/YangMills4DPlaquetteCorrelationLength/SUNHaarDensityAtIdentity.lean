module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.PeriodicWeakCouplingPressure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The chart normalization is the actual local Haar density
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory Set
open scoped BigOperators ENNReal

/-- The positive constant of a genuine normalized Haar chart is the
small-ball density required by the pressure theorem. -/
theorem isSUNHaarExponentialDensity_of_chart {N : ℕ} (hN : 1 ≤ N)
    {r₀ c C : ℝ} (hr₀ : 0 < r₀) (hc : 0 < c) (hC : 0 < C)
    {V : Set (SUN N)} (hV : IsOpen V)
    {Φ : SUN N → (Fin (N ^ 2 - 1) → ℝ)} (hΦ : Continuous Φ)
    {j : (Fin (N ^ 2 - 1) → ℝ) → ℝ}
    (hB : ∀ x : Fin (N ^ 2 - 1) → ℝ, (∑ i, (x i) ^ 2) < r₀ ^ 2 →
      sunExpCoord hN x ∈ V ∧ Φ (sunExpCoord hN x) = x)
    (hInv : ∀ U ∈ V,
      (∑ i, (Φ U i) ^ 2) < r₀ ^ 2 ∧ sunExpCoord hN (Φ U) = U)
    (hj : ∀ x : Fin (N ^ 2 - 1) → ℝ, (∑ i, (x i) ^ 2) < r₀ ^ 2 →
      |j x - 1| ≤ C * (∑ i, (x i) ^ 2))
    (hHaar : ∀ {F : SUN N → ℝ≥0∞}, Measurable F →
      (∫⁻ U in V, F U ∂(sunHaar N)) = ENNReal.ofReal c *
        ∫⁻ x in {x : Fin (N ^ 2 - 1) → ℝ | (∑ i, (x i) ^ 2) < r₀ ^ 2},
          ENNReal.ofReal (j x) * F (sunExpCoord hN x) ∂volume) :
    IsSUNHaarExponentialDensity hN c := by
  classical
  intro ε hε
  let r₁ := min r₀ (min 1 (min (1 / (2 * C)) (ε / (c * C))))
  have hr₁ : 0 < r₁ := by dsimp only [r₁]; positivity
  refine ⟨r₁, hr₁, fun r hr hrlt => ?_⟩
  let E := Fin (N ^ 2 - 1) → ℝ
  let B : Set E := {x | (∑ i, (x i) ^ 2) < r ^ 2}
  let B₀ : Set E := {x | (∑ i, (x i) ^ 2) < r₀ ^ 2}
  let W := sunExpCoord hN '' B
  let q := C * r ^ 2
  have hrr₀ := hrlt.trans_le (min_le_left r₀ _)
  have hrle1 := hrlt.le.trans ((min_le_right r₀ _).trans (min_le_left 1 _))
  have hqhalf : q < 1 / 2 := by
    have hh := hrlt.trans_le ((min_le_right r₀ _).trans
      ((min_le_right 1 _).trans (min_le_left (1 / (2 * C)) _)))
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * C)).mp hh
    have hrr : r ^ 2 ≤ r := by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hrle1)]
    dsimp only [q]
    linarith only [mul_le_mul_of_nonneg_left hrr hC.le, h]
  have hqε : c * q < ε := by
    have hh := hrlt.trans_le ((min_le_right r₀ _).trans
      ((min_le_right 1 _).trans (min_le_right (1 / (2 * C)) _)))
    have h := (lt_div_iff₀ (mul_pos hc hC)).mp hh
    have hrr : r ^ 2 ≤ r := by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hrle1)]
    dsimp only [q]
    nlinarith only [mul_le_mul_of_nonneg_left hrr (mul_pos hc hC).le, h]
  have hBo : IsOpen B := isOpen_lt (by fun_prop) continuous_const
  have hB₀o : IsOpen B₀ := isOpen_lt (by fun_prop) continuous_const
  have hSq : r ^ 2 < r₀ ^ 2 := pow_lt_pow_left₀ hrr₀ hr.le (by norm_num)
  have hsub : B ⊆ B₀ := fun x hx => hx.trans hSq
  have hW : W = V ∩ Φ ⁻¹' B := by
    ext U
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(hB x (hsub hx)).1, ?_⟩
      change Φ (sunExpCoord hN x) ∈ B
      rwa [(hB x (hsub hx)).2]
    · rintro ⟨hU, hΦU⟩
      exact ⟨Φ U, hΦU, (hInv U hU).2⟩
  have hWm : MeasurableSet W := by
    rw [hW]
    exact hV.measurableSet.inter (hBo.measurableSet.preimage hΦ.measurable)
  have hWV : W ⊆ V := by
    rw [hW]
    exact Set.inter_subset_left
  have hChart (x : E) (hx : x ∈ B₀) : sunExpCoord hN x ∈ W ↔ x ∈ B := by
    rw [hW]
    simp only [Set.mem_inter_iff, Set.mem_preimage, (hB x hx).1, (hB x hx).2, true_and]
  let F : SUN N → ℝ≥0∞ := W.indicator 1
  have hM := hHaar (show Measurable F from measurable_const.indicator hWm)
  have hML : (∫⁻ U in V, F U ∂(sunHaar N)) = sunHaar N W := by
    dsimp only [F]
    rw [lintegral_indicator hWm, Measure.restrict_restrict_of_subset hWV]
    change (∫⁻ _U : SUN N in W, (1 : ℝ≥0∞) ∂(sunHaar N)) = _
    rw [setLIntegral_const, one_mul]
  have hMR : (∫⁻ x in B₀, ENNReal.ofReal (j x) * F (sunExpCoord hN x) ∂volume) =
      ∫⁻ x in B, ENNReal.ofReal (j x) ∂volume := by
    calc
      _ = ∫⁻ x in B₀, B.indicator (fun y => ENNReal.ofReal (j y)) x ∂volume := by
        apply setLIntegral_congr_fun hB₀o.measurableSet
        intro x hx
        by_cases h : x ∈ B
        · have h' := (hChart x hx).mpr h
          simp [F, Set.indicator_of_mem h, Set.indicator_of_mem h']
        · have h' := mt (hChart x hx).mp h
          simp [F, Set.indicator_of_notMem h, Set.indicator_of_notMem h']
      _ = _ := by
        rw [lintegral_indicator hBo.measurableSet, Measure.restrict_restrict_of_subset hsub]
  rw [hML, hMR] at hM
  have hz : (0 : E) ∈ B := by
    change (∑ _i : Fin (N ^ 2 - 1), (0 : ℝ) ^ 2) < r ^ 2
    simpa using pow_pos hr 2
  have hBp : 0 < (volume : Measure E) B :=
    hBo.measure_pos (μ := volume) ⟨0, hz⟩
  have hBf : (volume : Measure E) B < ⊤ := by
    have hBox : B ⊆ Set.Icc (fun _ => -r) (fun _ => r) := by
      intro x hx
      have h₁ (i : Fin (N ^ 2 - 1)) : (x i) ^ 2 < r ^ 2 := by
        exact (Finset.single_le_sum (f := fun a => (x a) ^ 2)
          (fun _ _ => by positivity) (Finset.mem_univ i)).trans_lt hx
      have h₂ (i : Fin (N ^ 2 - 1)) : |x i| ≤ r := by
        by_contra! hn
        have h := pow_le_pow_left₀ hr.le hn.le 2
        rw [sq_abs] at h
        exact (not_le_of_gt (h₁ i)) h
      exact ⟨fun i => (abs_le.mp (h₂ i)).1, fun i => (abs_le.mp (h₂ i)).2⟩
    exact (measure_mono hBox).trans_lt isCompact_Icc.measure_lt_top
  have hv : 0 < (volume : Measure E).real B := ENNReal.toReal_pos hBp.ne' hBf.ne
  have hbounds (x : E) (hx : x ∈ B) : 1 - q ≤ j x ∧ j x ≤ 1 + q := by
    have hh := (hj x (hsub hx)).trans (mul_le_mul_of_nonneg_left hx.le hC.le)
    exact ⟨by linarith only [(abs_le.mp hh).1], by linarith only [(abs_le.mp hh).2]⟩
  have hμ₁ : ENNReal.ofReal (c * (1 - q)) * (volume : Measure E) B ≤ sunHaar N W := by
    rw [hM, ENNReal.ofReal_mul hc.le, mul_assoc, ← setLIntegral_const]
    exact mul_le_mul_of_nonneg_left (setLIntegral_mono' hBo.measurableSet
      (fun x hx => ENNReal.ofReal_le_ofReal (hbounds x hx).1)) zero_le
  have hμ₂ : sunHaar N W ≤ ENNReal.ofReal (c * (1 + q)) * (volume : Measure E) B := by
    rw [hM, ENNReal.ofReal_mul hc.le, mul_assoc, ← setLIntegral_const]
    exact mul_le_mul_of_nonneg_left (setLIntegral_mono' hBo.measurableSet
      (fun x hx => ENNReal.ofReal_le_ofReal (hbounds x hx).2)) zero_le
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have h0 : 0 ≤ c * (1 - q) := mul_nonneg hc.le (by linarith only [hqhalf])
  have h1 : 0 ≤ c * (1 + q) := mul_nonneg hc.le (by linarith only [hq])
  have hL := ENNReal.toReal_mono (measure_ne_top (sunHaar N) W) hμ₁
  have hU := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBf.ne) hμ₂
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h0] at hL
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1] at hU
  have hLo : c * (1 - q) ≤ (sunHaar N).real W / (volume : Measure E).real B :=
    (le_div_iff₀ hv).mpr hL
  have hHi : (sunHaar N).real W / (volume : Measure E).real B ≤ c * (1 + q) :=
    (div_le_iff₀ hv).mpr hU
  change |(sunHaar N).real W / (volume : Measure E).real B - c| < ε
  exact abs_lt.mpr ⟨by nlinarith only [hLo, hqε], by nlinarith only [hHi, hqε]⟩

end TruthMines.YangMills4DPlaquetteCorrelationLength
