module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Duality in weighted `L²`

A function `r ∈ L²(X)` whose pairing with Schwartz functions `φ` is bounded by `H ‖w φ‖`, for a bounded
weight `w` with `w(ξ)² ≤ K |ξ|^{-α}`, satisfies `∫ |ξ|^α |r|² ≤ H² K`
(`lintegral_rpow_mul_le_of_dual`). In the averaging lemma `r` is the Fourier transform of a velocity
average, and the weight comes from the resolvent of the transport operator.

The preliminaries are forms of the Cauchy–Schwarz inequality for `eLpNorm` and `lintegral` used in the
other modules.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Set Filter Topology
open scoped RealInnerProductSpace SchwartzMap ENNReal NNReal

namespace TruthMines.Core.Analysis.FluidKinetic

section Preliminaries

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

lemma eLpNorm_two_sq {F : Type*} [NormedAddCommGroup F] {f : S → F}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ s, ‖f s‖ₑ ^ 2 ∂μ := by
  have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := μ) (f := f) two_ne_zero hf
  simpa using this

lemma eq_rpow_half_of_sq_eq {x y : ℝ≥0∞} (h : x ^ 2 = y) : x = y ^ (1 / 2 : ℝ) := by
  rw [← h, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

lemma eLpNorm_two_eq {F : Type*} [NormedAddCommGroup F] {f : S → F}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ = (∫⁻ s, ‖f s‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) :=
  eq_rpow_half_of_sq_eq (eLpNorm_two_sq hf)

lemma lintegral_mul_le_sqrt {f g : S → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) :
    ∫⁻ s, f s * g s ∂μ ≤ (∫⁻ s, f s ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ s, g s ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simpa using this

/-- Cauchy–Schwarz for the bilinear pairing `∫ f g`. -/
lemma enorm_integral_mul_le {f g : S → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    ‖∫ s, f s * g s ∂μ‖ₑ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  have hm : AEStronglyMeasurable (fun s => f s * g s) μ := hf.mul hg
  calc ‖∫ s, f s * g s ∂μ‖ₑ ≤ ∫⁻ s, ‖f s * g s‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ = eLpNorm (fun s => f s * g s) 1 μ := (eLpNorm_one_eq_lintegral_enorm hm).symm
    _ ≤ _ := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hf hg

end Preliminaries

section Duality

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- An estimate against Schwartz functions with a bounded weight extends to square integrable
functions. -/
lemma enorm_integral_le_of_schwartz {r : X → ℂ} (hr : MemLp r 2) {w : X → ℝ}
    (hwm : AEStronglyMeasurable w volume) (hw0 : ∀ ξ, 0 ≤ w ξ) {w₀ : ℝ} (hw : ∀ ξ, w ξ ≤ w₀)
    {H : ℝ≥0∞} (hH : H ≠ ⊤)
    (h : ∀ φ : 𝓢(X, ℂ), ‖∫ ξ, r ξ * φ ξ‖ₑ ≤ H * eLpNorm (fun ξ => w ξ • φ ξ) 2 volume)
    {q : X → ℂ} (hq : MemLp q 2) :
    ‖∫ ξ, r ξ * q ξ‖ₑ ≤ H * eLpNorm (fun ξ => w ξ • q ξ) 2 volume := by
  obtain ⟨x, hx, hxlim⟩ := mem_closure_iff_seq_limit.mp
    ((SchwartzMap.denseRange_toLpCLM (E := X) (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top) (hq.toLp q))
  choose φ hφ using hx
  have he : Tendsto (fun n => eLpNorm (fun ξ => φ n ξ - q ξ) 2 volume) atTop (𝓝 0) := by
    have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' x (hq.toLp q)).mp hxlim
    refine h1.congr fun n => eLpNorm_congr_ae ?_
    have h2 := (φ n).coeFn_toLp 2 volume
    rw [← hφ n]
    filter_upwards [h2, hq.coeFn_toLp] with ξ h3 h4
    simp only [Pi.sub_apply, SchwartzMap.toLpCLM_apply, h3, h4]
  have hb : ∀ n, ‖∫ ξ, r ξ * q ξ‖ₑ ≤ H * eLpNorm (fun ξ => w ξ • q ξ) 2 volume +
      (eLpNorm r 2 volume + H * ENNReal.ofReal w₀) *
        eLpNorm (fun ξ => φ n ξ - q ξ) 2 volume := by
    intro n
    have hφn : MemLp (φ n) 2 volume := (φ n).memLp 2 volume
    have hdn : MemLp (fun ξ => φ n ξ - q ξ) 2 volume := hφn.sub hq
    have e1 : ∫ ξ, r ξ * q ξ = (∫ ξ, r ξ * φ n ξ) - ∫ ξ, r ξ * (φ n ξ - q ξ) := by
      have i1 : Integrable fun ξ => r ξ * φ n ξ := hr.integrable_mul hφn
      have i2 : Integrable fun ξ => r ξ * (φ n ξ - q ξ) := hr.integrable_mul hdn
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (.of_forall fun ξ => by ring)
    have e2 : ‖∫ ξ, r ξ * (φ n ξ - q ξ)‖ₑ ≤
        eLpNorm r 2 volume * eLpNorm (fun ξ => φ n ξ - q ξ) 2 volume :=
      enorm_integral_mul_le hr.aestronglyMeasurable hdn.aestronglyMeasurable
    have hwd : AEStronglyMeasurable (fun ξ => w ξ • (φ n ξ - q ξ)) volume :=
      hwm.smul hdn.aestronglyMeasurable
    have e3 : eLpNorm (fun ξ => w ξ • φ n ξ) 2 volume ≤ eLpNorm (fun ξ => w ξ • q ξ) 2 volume +
        ENNReal.ofReal w₀ * eLpNorm (fun ξ => φ n ξ - q ξ) 2 volume := by
      have e4 : eLpNorm (fun ξ => w ξ • (φ n ξ - q ξ)) 2 volume ≤
          ENNReal.ofReal w₀ * eLpNorm (fun ξ => φ n ξ - q ξ) 2 volume := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hwd (.of_forall fun ξ => ?_) 2
        rw [norm_smul, Real.norm_of_nonneg (hw0 ξ)]
        exact mul_le_mul_of_nonneg_right (hw ξ) (norm_nonneg _)
      have e5 : (fun ξ => w ξ • φ n ξ) =
          (fun ξ => w ξ • q ξ) + fun ξ => w ξ • (φ n ξ - q ξ) := by
        funext ξ
        simp [smul_sub]
      rw [e5]
      exact (eLpNorm_add_le one_le_two).trans (add_le_add_right e4 _)
    calc ‖∫ ξ, r ξ * q ξ‖ₑ
        ≤ ‖∫ ξ, r ξ * φ n ξ‖ₑ + ‖∫ ξ, r ξ * (φ n ξ - q ξ)‖ₑ := by rw [e1]; exact enorm_sub_le
      _ ≤ H * (eLpNorm (fun ξ => w ξ • q ξ) 2 volume +
            ENNReal.ofReal w₀ * eLpNorm (fun ξ => φ n ξ - q ξ) 2 volume) +
          eLpNorm r 2 volume * eLpNorm (fun ξ => φ n ξ - q ξ) 2 volume :=
          add_le_add ((h (φ n)).trans (mul_le_mul_right e3 _)) e2
      _ = _ := by ring
  have hlim : Tendsto (fun n => H * eLpNorm (fun ξ => w ξ • q ξ) 2 volume +
      (eLpNorm r 2 volume + H * ENNReal.ofReal w₀) *
        eLpNorm (fun ξ => φ n ξ - q ξ) 2 volume) atTop
      (𝓝 (H * eLpNorm (fun ξ => w ξ • q ξ) 2 volume)) := by
    have hc : eLpNorm r 2 volume + H * ENNReal.ofReal w₀ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hr.ne, ENNReal.mul_ne_top hH ENNReal.ofReal_ne_top⟩
    simpa using tendsto_const_nhds.add (ENNReal.Tendsto.const_mul he (Or.inr hc))
  exact ge_of_tendsto' hlim hb

/-- If `r` is bounded in the dual of a weighted space with weight `w² ≤ K |ξ|^{-α}`, then
`∫ |ξ|^α |r|²` is finite. -/
lemma lintegral_rpow_mul_le_of_dual {r : X → ℂ} (hr : MemLp r 2) {w : X → ℝ}
    (hwm : AEStronglyMeasurable w volume) (hw0 : ∀ ξ, 0 ≤ w ξ) {w₀ : ℝ} (hw : ∀ ξ, w ξ ≤ w₀)
    {H : ℝ≥0∞} (hH : H ≠ ⊤)
    {α K : ℝ} (hα : 0 < α) (hK0 : 0 ≤ K) (hK : ∀ ξ, ξ ≠ 0 → ‖ξ‖ ^ α * w ξ ^ 2 ≤ K)
    (h : ∀ φ : 𝓢(X, ℂ), ‖∫ ξ, r ξ * φ ξ‖ₑ ≤ H * eLpNorm (fun ξ => w ξ • φ ξ) 2 volume) :
    ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ α) * ‖r ξ‖ₑ ^ 2 ≤ H ^ 2 * ENNReal.ofReal K := by
  let m : X → ℝ := fun ξ => ‖ξ‖ ^ α
  have hm0 : ∀ ξ, 0 ≤ m ξ := fun ξ => by positivity
  have hmc : Continuous m := continuous_norm.rpow_const fun _ => Or.inr hα.le
  have hball : ∀ N : ℕ, ∫⁻ ξ in closedBall (0 : X) N, ENNReal.ofReal (m ξ) * ‖r ξ‖ₑ ^ 2 ≤
      H ^ 2 * ENNReal.ofReal K := by
    intro N
    set B := closedBall (0 : X) N
    have hB : MeasurableSet B := isClosed_closedBall.measurableSet
    set J := ∫⁻ ξ in B, ENNReal.ofReal (m ξ) * ‖r ξ‖ₑ ^ 2 with hJ
    have hmB : ∀ ξ ∈ B, m ξ ≤ (N : ℝ) ^ α := fun ξ hξ =>
      Real.rpow_le_rpow (norm_nonneg _) (by simpa [B] using hξ) hα.le
    have hJtop : J ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal ((N : ℝ) ^ α) * ∫⁻ ξ, ‖r ξ‖ₑ ^ 2) ?_ ?_
      · rw [← eLpNorm_two_sq hr.aestronglyMeasurable]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hr.ne)
      · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (setLIntegral_mono_ae' hB (.of_forall fun ξ hξ => ?_)).trans
          (setLIntegral_le_lintegral B _)
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hmB ξ hξ)) _
    let q : X → ℂ := B.indicator fun ξ => m ξ • (starRingEnd ℂ) (r ξ)
    have hqm : AEStronglyMeasurable q volume :=
      (hmc.aestronglyMeasurable.smul
        (Complex.continuous_conj.comp_aestronglyMeasurable hr.aestronglyMeasurable)).indicator hB
    have hq : MemLp q 2 := by
      refine hr.of_le_mul (c := (N : ℝ) ^ α) hqm (.of_forall fun ξ => ?_)
      by_cases hξ : ξ ∈ B
      · simp only [q, indicator_of_mem hξ, norm_smul, Real.norm_of_nonneg (hm0 ξ), RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_right (hmB ξ hξ) (norm_nonneg _)
      · simp only [q, indicator_of_notMem hξ, norm_zero]
        positivity
    have h1 := enorm_integral_le_of_schwartz hr hwm hw0 hw hH h hq
    have h2 : ‖∫ ξ, r ξ * q ξ‖ₑ = J := by
      have e1 : ∀ ξ, r ξ * q ξ = ((B.indicator (fun ξ => m ξ * ‖r ξ‖ ^ 2) ξ : ℝ) : ℂ) := by
        intro ξ
        by_cases hξ : ξ ∈ B
        · simp only [q, indicator_of_mem hξ, Complex.real_smul]
          rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast
          ring
        · simp [q, indicator_of_notMem hξ]
      have e2 : ∀ ξ, 0 ≤ B.indicator (fun ξ => m ξ * ‖r ξ‖ ^ 2) ξ := fun ξ =>
        indicator_nonneg (fun ξ _ => mul_nonneg (hm0 ξ) (sq_nonneg _)) ξ
      have e3 : AEStronglyMeasurable (B.indicator (fun ξ => m ξ * ‖r ξ‖ ^ 2)) volume :=
        (hmc.aestronglyMeasurable.mul (hr.aestronglyMeasurable.norm.pow 2)).indicator hB
      simp only [e1]
      rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg e2),
        integral_eq_lintegral_of_nonneg_ae (.of_forall e2) e3, ENNReal.ofReal_toReal]
      · rw [hJ, ← lintegral_indicator hB]
        refine lintegral_congr fun ξ => ?_
        by_cases hξ : ξ ∈ B
        · simp only [indicator_of_mem hξ]
          rw [ENNReal.ofReal_mul (hm0 ξ), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        · simp [indicator_of_notMem hξ]
      · refine ne_of_eq_of_ne ?_ hJtop
        rw [hJ, ← lintegral_indicator hB]
        refine lintegral_congr fun ξ => ?_
        by_cases hξ : ξ ∈ B
        · simp only [indicator_of_mem hξ]
          rw [ENNReal.ofReal_mul (hm0 ξ), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        · simp [indicator_of_notMem hξ]
    have h3 : eLpNorm (fun ξ => w ξ • q ξ) 2 volume ^ 2 ≤ ENNReal.ofReal K * J := by
      have hwq : AEStronglyMeasurable (fun ξ => w ξ • q ξ) volume :=
        hwm.smul hqm
      rw [eLpNorm_two_sq hwq, hJ, ← lintegral_indicator hB,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ξ => ?_
      by_cases hξ : ξ ∈ B
      · simp only [q, indicator_of_mem hξ]
        rw [enorm_smul, enorm_smul, RCLike.enorm_conj, mul_pow, mul_pow, ← mul_assoc, ← mul_assoc,
          Real.enorm_of_nonneg (hw0 ξ), Real.enorm_of_nonneg (hm0 ξ),
          ← ENNReal.ofReal_pow (hw0 ξ), ← ENNReal.ofReal_pow (hm0 ξ),
          ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hK0]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        rcases eq_or_ne ξ 0 with rfl | h0
        · simp [m, Real.zero_rpow hα.ne']
        · have := mul_le_mul_of_nonneg_right (hK ξ h0) (hm0 ξ)
          calc w ξ ^ 2 * m ξ ^ 2 = ‖ξ‖ ^ α * w ξ ^ 2 * m ξ := by simp only [m]; ring
            _ ≤ _ := this
      · simp [q, indicator_of_notMem hξ]
    rcases eq_or_ne J 0 with h0 | h0
    · rw [h0]; exact zero_le
    · have h4 : J * J ≤ H ^ 2 * ENNReal.ofReal K * J := by
        calc J * J = J ^ 2 := (sq J).symm
          _ ≤ (H * eLpNorm (fun ξ => w ξ • q ξ) 2 volume) ^ 2 := by
              rw [← h2]; exact pow_le_pow_left' h1 2
          _ = H ^ 2 * eLpNorm (fun ξ => w ξ • q ξ) 2 volume ^ 2 := mul_pow _ _ _
          _ ≤ H ^ 2 * (ENNReal.ofReal K * J) := mul_le_mul_right h3 _
          _ = _ := by ring
      exact (ENNReal.mul_le_mul_iff_left h0 hJtop).mp h4
  have hcov : AECover (volume : Measure X) atTop fun N : ℕ => closedBall (0 : X) N :=
    aecover_closedBall tendsto_natCast_atTop_atTop
  have hmeas : AEMeasurable (fun ξ => ENNReal.ofReal (m ξ) * ‖r ξ‖ₑ ^ 2) volume :=
    (hmc.measurable.ennreal_ofReal.aemeasurable).mul (hr.aestronglyMeasurable.enorm.pow_const 2)
  exact le_of_tendsto' (hcov.lintegral_tendsto_of_nat hmeas) hball

end Duality

end TruthMines.Core.Analysis.FluidKinetic
