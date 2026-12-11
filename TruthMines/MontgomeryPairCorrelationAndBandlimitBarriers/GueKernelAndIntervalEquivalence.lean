import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic

/-!
# Dyson–Montgomery GUE Kernel, Fejér Tent Fourier Duality, Critical-Line Zero Finiteness, and the Three-Regime General-Interval Equivalence

This module develops the pure-kernel complex-analytic and Fourier-analytic foundation for
Hugh L. Montgomery's 1973 pair correlation conjecture for the critical-line zeros
`1 / 2 + i γ` of `riemannZeta` (`MontgomeryPairCorrelationConjecture`):

1. **Pure-Kernel Critical-Line Zero Multiplicity & Local Finiteness**
   (`zetaCriticalZeroMultiplicity`, `zetaCriticalZeroMultiplicity_pos_iff`,
    `zetaCriticalOrdinates_finite_Icc`, `zetaCriticalOrdinates_finite_Ioc`):
   using the connected open union `Ω = {s : ℂ | s.re < 1 ∨ 0 < s.im}` avoiding the simple pole at
   `s = 1` and containing `2 + I` (`riemannZeta (2 + I) ≠ 0`), proves that `riemannZeta` has finite
   complex Taylor order `analyticOrderAt riemannZeta (1 / 2 + I * γ) ≠ ⊤` at every ordinate
   `γ ∈ ℝ`, and by isolated-zero compactness that `{γ ∈ (0, T] | ζ(1 / 2 + i γ) = 0}` is finite for
   every `T ∈ ℝ`.
2. **Dyson–Montgomery GUE Kernel & Exact Fejér Tent Fourier Transform**
   (`guePairKernel`, `fejerTent_fourier_cosine_eq_sinc_sq`,
    `guePairKernel_eq_one_sub_fejerTent_fourier`, `guePairKernel_pos_on_Ioo`,
    `guePairKernel_integral_pos`):
   proves for **every** `u ∈ ℝ` that the Fejér tent `1 - |α|` on `[-1, 1]` has exact Fourier cosine
   transform `∫ α in (-1 : ℝ)..1, (1 - |α|) * Real.cos (2 * Real.pi * α * u) = Real.sinc (Real.pi * u) ^ 2`,
   identifies `guePairKernel u = 1 - Real.sinc (Real.pi * u) ^ 2` with the complementary spectral
   deficit, proves strict positivity on `(0, 1)`, and deduces that
   `MontgomeryPositiveIntervalConjecture` alone forces infinitely many distinct critical-line zero
   pairs within `< ε` of the mean spacing (`μ⁻ = 0`).
3. **Non-Weakening Three-Regime Equivalence & Separation Barriers Between Positive-Interval and
   General-Interval Pair Correlation**
   (`general_interval_pair_correlation_iff_three_regimes`,
    `essential_simplicity_implies_asymptotic_simple_zeros`,
    `uniform_double_multiplicity_separates_general_from_positive`,
    `microscopic_doublet_separates_general_from_positive_and_simple`):
   proves that the general-interval pair-correlation limit across **all** `α ≤ β` (with target
   `∫_α^β K(u) du + 1_{0 ∈ [α, β]}`) is logically equivalent (`↔`) to the conjunction of
   (i) positive-interval pair correlation (`0 < α < β`),
   (ii) diagonal essential simplicity (`α = β = 0`, `P(T; 0, 0) / W(T) → 1`), and
   (iii) vanishing microscopic off-diagonal pair density in `(0, δ]`; and constructs explicit
   multiplicity-weighted pair-count models demonstrating that neither (ii) nor (iii) follows from
   the remaining two conditions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.MontgomeryPairCorrelationAndBandlimitBarriers

open Filter MeasureTheory Set
open scoped Topology BigOperators

noncomputable section

private lemma ite_true {α : Type*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs
  rfl

private lemma ite_false {α : Type*} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs
  rfl

section CriticalLineZeroMultiplicity

/-- Critical-line embedding `γ ↦ 1 / 2 + I * γ` from real ordinates into `ℂ`. -/
def criticalLinePoint (γ : ℝ) : ℂ :=
  (1 / 2 : ℂ) + Complex.I * (γ : ℂ)

@[simp]
lemma criticalLinePoint_re (γ : ℝ) : (criticalLinePoint γ).re = 1 / 2 := by
  simp [criticalLinePoint]

@[simp]
lemma criticalLinePoint_im (γ : ℝ) : (criticalLinePoint γ).im = γ := by
  simp [criticalLinePoint]

lemma criticalLinePoint_ne_one (γ : ℝ) : criticalLinePoint γ ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  norm_num [criticalLinePoint] at hre

lemma continuous_criticalLinePoint : Continuous criticalLinePoint := by
  unfold criticalLinePoint
  continuity

/-- Connected open domain `{s : ℂ | s.re < 1} ∪ {s : ℂ | 0 < s.im}` avoiding the pole `s = 1` of
`riemannZeta`, containing the entire critical line `Re(s) = 1 / 2` and the non-vanishing point
`2 + I` in the Euler-product half-plane. -/
def zetaAnalyticDomain : Set ℂ :=
  {s : ℂ | s.re < 1} ∪ {s : ℂ | 0 < s.im}

lemma isOpen_zetaAnalyticDomain : IsOpen zetaAnalyticDomain :=
  (isOpen_lt Complex.continuous_re continuous_const).union
    (isOpen_lt continuous_const Complex.continuous_im)

lemma isPreconnected_zetaAnalyticDomain : IsPreconnected zetaAnalyticDomain := by
  have hleft : IsPreconnected {s : ℂ | s.re < 1} :=
    (convex_halfSpace_lt (Complex.reLm.isLinear) 1).isPreconnected
  have hupper : IsPreconnected {s : ℂ | 0 < s.im} :=
    (convex_halfSpace_gt (Complex.imLm.isLinear) 0).isPreconnected
  have hmem : (Complex.I : ℂ) ∈ {s : ℂ | s.re < 1} ∩ {s : ℂ | 0 < s.im} := by
    simp
  exact hleft.union' ⟨Complex.I, hmem⟩ hupper

lemma one_not_mem_zetaAnalyticDomain : (1 : ℂ) ∉ zetaAnalyticDomain := by
  simp [zetaAnalyticDomain]

lemma criticalLinePoint_mem_zetaAnalyticDomain (γ : ℝ) :
    criticalLinePoint γ ∈ zetaAnalyticDomain := by
  left
  simp [criticalLinePoint]
  norm_num

lemma analyticOnNhd_riemannZeta_domain :
    AnalyticOnNhd ℂ riemannZeta zetaAnalyticDomain := by
  rw [Complex.analyticOnNhd_iff_differentiableOn isOpen_zetaAnalyticDomain]
  intro s hs
  have hs_ne : s ≠ 1 := by
    intro h
    rw [h] at hs
    exact one_not_mem_zetaAnalyticDomain hs
  exact (differentiableAt_riemannZeta hs_ne).differentiableWithinAt

/-- At every critical-line ordinate `γ : ℝ`, `riemannZeta` is analytic at `1 / 2 + I * γ` and has
finite complex Taylor vanishing order (`analyticOrderAt ≠ ⊤`). -/
theorem riemannZeta_criticalLine_analyticOrderAt_ne_top (γ : ℝ) :
    AnalyticAt ℂ riemannZeta (criticalLinePoint γ) ∧
      analyticOrderAt riemannZeta (criticalLinePoint γ) ≠ ⊤ := by
  have hmem := criticalLinePoint_mem_zetaAnalyticDomain γ
  have han : AnalyticAt ℂ riemannZeta (criticalLinePoint γ) :=
    analyticOnNhd_riemannZeta_domain (criticalLinePoint γ) hmem
  refine ⟨han, ?_⟩
  intro htop
  rw [analyticOrderAt_eq_top] at htop
  let w : ℂ := (2 : ℂ) + Complex.I
  have hw_mem : w ∈ zetaAnalyticDomain := by
    right
    simp [w]
  have heq : EqOn riemannZeta 0 zetaAnalyticDomain :=
    analyticOnNhd_riemannZeta_domain.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_zetaAnalyticDomain hmem htop
  have hw_zero : riemannZeta w = 0 := heq hw_mem
  have hw_ne : riemannZeta w ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_le_re
    simp [w]
  exact hw_ne hw_zero

/-- Pure-kernel multiplicity `m(γ) ∈ ℕ` of `1 / 2 + I * γ` as a zero of `riemannZeta` (`0` when
`riemannZeta (1 / 2 + I * γ) ≠ 0`, and the exact Taylor order `≥ 1` at zeros). -/
def zetaCriticalZeroMultiplicity (γ : ℝ) : ℕ :=
  analyticOrderNatAt riemannZeta (criticalLinePoint γ)

/-- `zetaCriticalZeroMultiplicity γ = 0` if and only if `riemannZeta (1 / 2 + I * γ) ≠ 0`. -/
theorem zetaCriticalZeroMultiplicity_eq_zero_iff (γ : ℝ) :
    zetaCriticalZeroMultiplicity γ = 0 ↔ riemannZeta (criticalLinePoint γ) ≠ 0 := by
  obtain ⟨han, htop⟩ := riemannZeta_criticalLine_analyticOrderAt_ne_top γ
  unfold zetaCriticalZeroMultiplicity analyticOrderNatAt
  constructor
  · intro hnat
    have hord : analyticOrderAt riemannZeta (criticalLinePoint γ) = 0 := by
      cases h : analyticOrderAt riemannZeta (criticalLinePoint γ) with
      | top => exact absurd h htop
      | coe n =>
        simp [h] at hnat
        simp [hnat]
    rcases analyticOrderAt_eq_zero.mp hord with hnotan | hne
    · exact absurd han hnotan
    · exact hne
  · intro hne
    have hord : analyticOrderAt riemannZeta (criticalLinePoint γ) = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr hne)
    simp [hord]

/-- `0 < zetaCriticalZeroMultiplicity γ` if and only if `riemannZeta (1 / 2 + I * γ) = 0`. -/
theorem zetaCriticalZeroMultiplicity_pos_iff (γ : ℝ) :
    0 < zetaCriticalZeroMultiplicity γ ↔ riemannZeta (criticalLinePoint γ) = 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, zetaCriticalZeroMultiplicity_eq_zero_iff, not_not]

/-- **Compactness & Isolated-Zeros Finiteness on the Critical Line**:
for any closed interval `[a, b] ⊆ ℝ`, `riemannZeta` vanishes at only finitely many ordinates
`γ ∈ [a, b]` on the critical line `Re(s) = 1 / 2`. -/
theorem zetaCriticalOrdinates_finite_Icc (a b : ℝ) :
    {γ : ℝ | γ ∈ Set.Icc a b ∧ riemannZeta (criticalLinePoint γ) = 0}.Finite := by
  have hinj : Function.Injective criticalLinePoint := by
    intro x y hxy
    have him := congrArg Complex.im hxy
    simpa [criticalLinePoint] using him
  have hiso : ∀ γ₀ : ℝ, ∃ U : Set ℝ, IsOpen U ∧ γ₀ ∈ U ∧
      ∀ γ ∈ U, γ ≠ γ₀ → riemannZeta (criticalLinePoint γ) ≠ 0 := by
    intro γ₀
    obtain ⟨han, htop⟩ := riemannZeta_criticalLine_analyticOrderAt_ne_top γ₀
    have hev_ne : ∀ᶠ z in 𝓝[≠] (criticalLinePoint γ₀), riemannZeta z ≠ 0 := by
      rcases han.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
      · exact absurd (analyticOrderAt_eq_top.mpr hzero) htop
      · exact hne
    rw [eventually_nhdsWithin_iff] at hev_ne
    have hev_γ : ∀ᶠ γ in 𝓝 γ₀,
        criticalLinePoint γ ≠ criticalLinePoint γ₀ → riemannZeta (criticalLinePoint γ) ≠ 0 :=
      continuous_criticalLinePoint.continuousAt.eventually hev_ne
    rcases mem_nhds_iff.mp hev_γ with ⟨U, hU_sub, hU_open, hγ₀_U⟩
    refine ⟨U, hU_open, hγ₀_U, fun γ hγ hne => hU_sub hγ (fun h => hne (hinj h))⟩
  choose U hU_open hU_mem hU_ne using hiso
  obtain ⟨t, ht_cover⟩ := isCompact_Icc.elim_finite_subcover U hU_open
    (fun γ _ => Set.mem_iUnion.mpr ⟨γ, hU_mem γ⟩)
  refine t.finite_toSet.subset fun γ hγ => ?_
  rcases Set.mem_iUnion₂.mp (ht_cover hγ.1) with ⟨γ₀, hγ₀_t, hγ_U⟩
  by_cases heq : γ = γ₀
  · subst heq; exact hγ₀_t
  · exact absurd hγ.2 (hU_ne γ₀ γ hγ_U heq)

/-- Finiteness of positive critical-line zero ordinates in `(0, T]` with non-zero multiplicity. -/
theorem zetaCriticalOrdinates_finite_Ioc (T : ℝ) :
    {γ : ℝ | γ ∈ Set.Ioc 0 T ∧ zetaCriticalZeroMultiplicity γ ≠ 0}.Finite := by
  refine (zetaCriticalOrdinates_finite_Icc 0 T).subset fun γ hγ => ?_
  refine ⟨⟨le_of_lt hγ.1.1, hγ.1.2⟩, ?_⟩
  exact (zetaCriticalZeroMultiplicity_pos_iff γ).mp (Nat.pos_of_ne_zero hγ.2)

/-- Multiplicity-weighted count `N⁺(T)` of critical-line zeros `1 / 2 + i γ` (`0 < γ ≤ T`). -/
def zetaCriticalZeroCount (T : ℝ) : ℕ :=
  ∑ᶠ γ ∈ Set.Ioc 0 T, zetaCriticalZeroMultiplicity γ

/-- Count `N_simple⁺(T)` of **simple** critical-line zeros `1 / 2 + i γ` (`0 < γ ≤ T`,
`m(γ) = 1`). -/
def zetaSimpleCriticalZeroCount (T : ℝ) : ℕ :=
  ∑ᶠ γ ∈ Set.Ioc 0 T, if zetaCriticalZeroMultiplicity γ = 1 then 1 else 0

/-- Multiplicity-weighted count of ordered critical-line zero pairs `(γ₁, γ₂) ∈ (0, T]²` whose
normalized spacing lies in `[α, β]`, i.e.,
`2 * π * α / log T ≤ γ₁ - γ₂ ≤ 2 * π * β / log T`. -/
def zetaPairCorrelationCount (T α β : ℝ) : ℕ :=
  ∑ᶠ p ∈ {q : ℝ × ℝ | q.1 ∈ Set.Ioc 0 T ∧ q.2 ∈ Set.Ioc 0 T ∧
      2 * Real.pi * α / Real.log T ≤ q.1 - q.2 ∧
      q.1 - q.2 ≤ 2 * Real.pi * β / Real.log T},
    zetaCriticalZeroMultiplicity p.1 * zetaCriticalZeroMultiplicity p.2

/-- Riemann–von Mangoldt pair-correlation normalization factor `(T / (2 π)) * log T`. -/
def riemannVonMangoldtScale (T : ℝ) : ℝ :=
  (T / (2 * Real.pi)) * Real.log T

theorem zetaPairCorrelationCount_eq_zero_of_nonpos {T α β : ℝ} (hT : T ≤ 0) :
    zetaPairCorrelationCount T α β = 0 := by
  unfold zetaPairCorrelationCount
  have hemp :
      {q : ℝ × ℝ | q.1 ∈ Set.Ioc 0 T ∧ q.2 ∈ Set.Ioc 0 T ∧
        2 * Real.pi * α / Real.log T ≤ q.1 - q.2 ∧
        q.1 - q.2 ≤ 2 * Real.pi * β / Real.log T} = ∅ := by
    ext q
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hq
    linarith [hq.1.1, hq.1.2]
  rw [hemp, finsum_mem_empty]

end CriticalLineZeroMultiplicity

section GueKernelAndFejerFourierDuality

/-- Dyson–Montgomery GUE pair-correlation kernel `K(u) = 1 - sinc(π u)²`. -/
def guePairKernel (u : ℝ) : ℝ :=
  1 - Real.sinc (Real.pi * u) ^ 2

/-- Fejér tent form-factor deficit `Λ(α) = max (1 - |α|) 0` supported on `[-1, 1]`. -/
def fejerTent (α : ℝ) : ℝ :=
  max (1 - |α|) 0

/-- Montgomery GUE form factor `F_GUE(α) = min |α| 1 = 1 - fejerTent α`. -/
def gueFormFactor (α : ℝ) : ℝ :=
  min |α| 1

@[simp]
theorem guePairKernel_zero : guePairKernel 0 = 0 := by
  simp [guePairKernel]

@[simp]
theorem guePairKernel_one : guePairKernel 1 = 1 := by
  simp [guePairKernel, Real.sinc_of_ne_zero Real.pi_ne_zero]

theorem guePairKernel_even (u : ℝ) : guePairKernel (-u) = guePairKernel u := by
  unfold guePairKernel
  by_cases hu : u = 0
  · simp [hu]
  · have hneg : Real.pi * -u ≠ 0 := mul_ne_zero Real.pi_ne_zero (neg_ne_zero.mpr hu)
    have hpos : Real.pi * u ≠ 0 := mul_ne_zero Real.pi_ne_zero hu
    rw [Real.sinc_of_ne_zero hneg, Real.sinc_of_ne_zero hpos, mul_neg, Real.sin_neg, neg_div_neg_eq]

theorem guePairKernel_mem_Icc (u : ℝ) :
    0 ≤ guePairKernel u ∧ guePairKernel u ≤ 1 := by
  refine ⟨?_, ?_⟩
  · unfold guePairKernel
    obtain ⟨hlo, hhi⟩ := abs_le.mp (Real.abs_sinc_le_one (Real.pi * u))
    nlinarith
  · unfold guePairKernel
    linarith [sq_nonneg (Real.sinc (Real.pi * u))]

theorem continuous_guePairKernel : Continuous guePairKernel := by
  unfold guePairKernel
  exact continuous_const.sub ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2)

/-- Strict positivity `0 < guePairKernel u` on `(0, 1)`: for `0 < x = π u < π`, `0 < sin x < x`,
so `0 < sinc(π u) < 1` and `0 < 1 - sinc(π u)²`. -/
theorem guePairKernel_pos_on_Ioo {u : ℝ} (hu_pos : 0 < u) (hu_lt : u < 1) :
    0 < guePairKernel u := by
  unfold guePairKernel
  have hx_pos : 0 < Real.pi * u := mul_pos Real.pi_pos hu_pos
  have hx_ne : Real.pi * u ≠ 0 := ne_of_gt hx_pos
  rw [Real.sinc_of_ne_zero hx_ne]
  have hsin_lt : Real.sin (Real.pi * u) < Real.pi * u := Real.sin_lt hx_pos
  have hsin_pos : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi hx_pos (by nlinarith [Real.pi_pos])
  have hdiv_pos : 0 < Real.sin (Real.pi * u) / (Real.pi * u) := div_pos hsin_pos hx_pos
  have hdiv_lt : Real.sin (Real.pi * u) / (Real.pi * u) < 1 := (div_lt_one hx_pos).mpr hsin_lt
  nlinarith

/-- For every non-degenerate interval `0 ≤ α < β`, the GUE integral `∫ u in α..β, guePairKernel u`
is strictly positive. -/
theorem guePairKernel_integral_pos {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) :
    0 < ∫ u in α..β, guePairKernel u := by
  let m : ℝ := if α < 1 then (α + min β 1) / 2 else α + (β - α) / 2
  have hm_in : m ∈ Set.Icc α β ∧ guePairKernel m ≠ 0 := by
    by_cases hlt_one : α < 1
    · have hm_def : m = (α + min β 1) / 2 := by simp [m, hlt_one]
      have hmin_gt : α < min β 1 := lt_min hαβ hlt_one
      have hm_pos : 0 < m := by rw [hm_def]; linarith
      have hm_lt : m < 1 := by
        rw [hm_def]
        have : min β 1 ≤ 1 := min_le_right β 1
        linarith
      have hm_mem : m ∈ Set.Icc α β := by
        rw [hm_def]
        refine ⟨by linarith, ?_⟩
        have : min β 1 ≤ β := min_le_left β 1
        linarith
      exact ⟨hm_mem, ne_of_gt (guePairKernel_pos_on_Ioo hm_pos hm_lt)⟩
    · have hm_def : m = α + (β - α) / 2 := by simp [m, hlt_one]
      have hm_gt_one : 1 < m := by rw [hm_def]; linarith
      have hm_mem : m ∈ Set.Icc α β := by
        rw [hm_def]; constructor <;> linarith
      refine ⟨hm_mem, ?_⟩
      unfold guePairKernel
      have hπm : 1 < Real.pi * m := by
        have hπ_three : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
        nlinarith
      have hπm_pos : 0 < Real.pi * m := by linarith
      have hπm_ne : Real.pi * m ≠ 0 := ne_of_gt hπm_pos
      rw [Real.sinc_of_ne_zero hπm_ne]
      have habs_sin : |Real.sin (Real.pi * m)| ≤ 1 := Real.abs_sin_le_one _
      have hdiv_lt : |Real.sin (Real.pi * m) / (Real.pi * m)| < 1 := by
        rw [abs_div, abs_of_pos hπm_pos]
        exact (div_lt_one hπm_pos).mpr (lt_of_le_of_lt habs_sin hπm)
      have hsq_lt : (Real.sin (Real.pi * m) / (Real.pi * m)) ^ 2 < 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (Real.sin (Real.pi * m) / (Real.pi * m))]
      linarith
  exact intervalIntegral.integral_pos hαβ continuous_guePairKernel.continuousOn
    (fun u _ => (guePairKernel_mem_Icc u).1)
    ⟨m, hm_in.1, lt_of_le_of_ne (guePairKernel_mem_Icc m).1 hm_in.2.symm⟩

/-- **Exact Fejér Tent Fourier Cosine Transform**:
for every `u : ℝ`,
`∫ α in (-1 : ℝ)..1, (1 - |α|) * cos (2 * π * α * u) = sinc (π * u) ^ 2`. -/
theorem fejerTent_fourier_cosine_eq_sinc_sq (u : ℝ) :
    (∫ α in (-1 : ℝ)..1, (1 - |α|) * Real.cos (2 * Real.pi * α * u)) =
      Real.sinc (Real.pi * u) ^ 2 := by
  have hcont : Continuous (fun α : ℝ => (1 - |α|) * Real.cos (2 * Real.pi * α * u)) := by
    continuity
  have hsplit :
      (∫ α in (-1 : ℝ)..1, (1 - |α|) * Real.cos (2 * Real.pi * α * u)) =
        (∫ α in (-1 : ℝ)..0, (1 - |α|) * Real.cos (2 * Real.pi * α * u)) +
        (∫ α in (0 : ℝ)..1, (1 - |α|) * Real.cos (2 * Real.pi * α * u)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)).symm
  have hleft_eq_right :
      (∫ α in (-1 : ℝ)..0, (1 - |α|) * Real.cos (2 * Real.pi * α * u)) =
        ∫ α in (0 : ℝ)..1, (1 - |α|) * Real.cos (2 * Real.pi * α * u) := by
    have hcomp :=
      intervalIntegral.integral_comp_neg (fun α : ℝ => (1 - |α|) * Real.cos (2 * Real.pi * α * u))
        (a := (0 : ℝ)) (b := (1 : ℝ))
    simp only [neg_zero, abs_neg] at hcomp
    have hcos_even : ∀ x : ℝ,
        (1 - |x|) * Real.cos (2 * Real.pi * -x * u) =
          (1 - |x|) * Real.cos (2 * Real.pi * x * u) := by
      intro x
      have : 2 * Real.pi * -x * u = -(2 * Real.pi * x * u) := by ring
      rw [this, Real.cos_neg]
    simpa [hcos_even] using hcomp.symm
  have hpos_strip :
      (∫ α in (0 : ℝ)..1, (1 - |α|) * Real.cos (2 * Real.pi * α * u)) =
        ∫ α in (0 : ℝ)..1, (1 - α) * Real.cos (2 * Real.pi * u * α) := by
    refine intervalIntegral.integral_congr fun α hα => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hα
    rw [abs_of_nonneg hα.1]
    ring_nf
  rw [hsplit, hleft_eq_right, hpos_strip, ← two_mul]
  by_cases hu : u = 0
  · subst hu
    have hzero_int :
        (∫ α in (0 : ℝ)..1, (1 - α) * Real.cos (2 * Real.pi * 0 * α)) =
          ∫ α in (0 : ℝ)..1, (1 - α) := by
      simp
    rw [hzero_int, mul_zero, Real.sinc_zero, one_pow]
    let F_zero : ℝ → ℝ := fun α => α - α ^ 2 / 2
    have hderiv_zero : ∀ α ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F_zero (1 - α) α := by
      intro α _
      have h_id : HasDerivAt (fun x : ℝ => x) 1 α := hasDerivAt_id' α
      have h_sq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (2 * α ^ (2 - 1) / 2) α :=
        (hasDerivAt_pow 2 α).div_const 2
      convert h_id.sub h_sq using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_zero
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
    norm_num [F_zero]
  · let ω : ℝ := 2 * Real.pi * u
    have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu
    let F_osc : ℝ → ℝ := fun α => (1 - α) * Real.sin (ω * α) / ω - Real.cos (ω * α) / (ω ^ 2)
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F_osc ((1 - α) * Real.cos (ω * α)) α := by
      intro α _
      have hlin : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) α :=
        (hasDerivAt_const α (1 : ℝ)).sub (hasDerivAt_id' α)
      have hωx : HasDerivAt (fun x : ℝ => ω * x) (ω * 1) α :=
        (hasDerivAt_id' α).const_mul ω
      have hsin : HasDerivAt (fun x : ℝ => Real.sin (ω * x)) (Real.cos (ω * α) * (ω * 1)) α :=
        (Real.hasDerivAt_sin (ω * α)).comp α hωx
      have hcos : HasDerivAt (fun x : ℝ => Real.cos (ω * x)) (-Real.sin (ω * α) * (ω * 1)) α :=
        (Real.hasDerivAt_cos (ω * α)).comp α hωx
      have hfirst : HasDerivAt (fun x : ℝ => (1 - x) * Real.sin (ω * x) / ω)
          (((0 - 1) * Real.sin (ω * α) + (1 - α) * (Real.cos (ω * α) * (ω * 1))) / ω) α :=
        (hlin.mul hsin).div_const ω
      have hsecond : HasDerivAt (fun x : ℝ => Real.cos (ω * x) / (ω ^ 2))
          ((-Real.sin (ω * α) * (ω * 1)) / (ω ^ 2)) α :=
        hcos.div_const (ω ^ 2)
      convert hfirst.sub hsecond using 1
      field_simp [hω]
      ring
    have hint : IntervalIntegrable (fun α : ℝ => (1 - α) * Real.cos (ω * α)) volume 0 1 :=
      ((continuous_const.sub continuous_id).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    change 2 * (∫ α in (0 : ℝ)..1, (1 - α) * Real.cos (ω * α)) = Real.sinc (Real.pi * u) ^ 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hπu : Real.pi * u ≠ 0 := mul_ne_zero Real.pi_ne_zero hu
    rw [Real.sinc_of_ne_zero hπu]
    dsimp [F_osc, ω]
    have hcos_double : Real.cos (2 * Real.pi * u * 1) = 1 - 2 * Real.sin (Real.pi * u) ^ 2 := by
      have harg : 2 * Real.pi * u * 1 = 2 * (Real.pi * u) := by ring
      rw [harg, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi * u)]
    rw [hcos_double]
    simp only [sub_self, zero_mul, zero_div, mul_zero, Real.cos_zero, Real.sin_zero]
    field_simp [hπu]
    ring

/-- **Dyson–Montgomery Spectral Deficit Identity**:
`guePairKernel u = 1 - ∫_{-1}^1 (1 - |α|) cos(2 π α u) dα` for every `u ∈ ℝ`. -/
theorem guePairKernel_eq_one_sub_fejerTent_fourier (u : ℝ) :
    guePairKernel u =
      1 - ∫ α in (-1 : ℝ)..1, (1 - |α|) * Real.cos (2 * Real.pi * α * u) := by
  rw [fejerTent_fourier_cosine_eq_sinc_sq]
  rfl

end GueKernelAndFejerFourierDuality

section ThreeRegimeGeneralIntervalEquivalence

/-- Abstract axiomatization of a normalized pair-correlation functional `R T α β : ℝ` (such as
`(zetaPairCorrelationCount T α β : ℝ) / riemannVonMangoldtScale T` for `T > 1`) capturing the
four structural properties of normalized difference counts `(γ₁ - γ₂) / (2π / log T) ∈ [α, β]`:
non-negativity, interval monotonicity, reflection symmetry `[α, β] ↔ [-β, -α]`, and inclusion-
exclusion splitting `R(α, β) + R(β, γ) = R(α, γ) + R(β, β)` for `α ≤ β ≤ γ`. -/
structure IsNormalizedPairCountFamily (R : ℝ → ℝ → ℝ → ℝ) : Prop where
  eventually_nonneg :
    ∀ α β : ℝ, α ≤ β → ∀ᶠ T : ℝ in atTop, 0 ≤ R T α β
  eventually_mono :
    ∀ α₁ β₁ α₂ β₂ : ℝ, α₂ ≤ α₁ → β₁ ≤ β₂ → α₁ ≤ β₁ →
      ∀ᶠ T : ℝ in atTop, R T α₁ β₁ ≤ R T α₂ β₂
  eventually_symm :
    ∀ α β : ℝ, α ≤ β → ∀ᶠ T : ℝ in atTop, R T (-β) (-α) = R T α β
  eventually_split :
    ∀ α β γ : ℝ, α ≤ β → β ≤ γ →
      ∀ᶠ T : ℝ in atTop, R T α β + R T β γ = R T α γ + R T β β

/-- GUE general-interval target `∫_α^β K(u) du + 1_{0 ∈ [α, β]}`. -/
def gueGeneralIntervalTarget (α β : ℝ) : ℝ :=
  (∫ u in α..β, guePairKernel u) + if (0 : ℝ) ∈ Set.Icc α β then 1 else 0

/-- **Non-Weakening Three-Regime Equivalence for General-Interval Pair Correlation**:
for any normalized pair-count family `R` (`IsNormalizedPairCountFamily R`), convergence
`R T α β → ∫_α^β K(u) du + 1_{0 ∈ [α, β]}` across **all** `α ≤ β` holds **if and only if**:
1. **Positive-interval pair correlation**: `R T α β → ∫_α^β K(u) du` for all `0 < α < β`,
2. **Diagonal essential simplicity**: `R T 0 0 → 1`, and
3. **Vanishing microscopic off-diagonal mass**: for every `η > 0`, there exists `δ > 0` such that
   eventually `R T 0 δ - R T 0 0 < η`. -/
theorem general_interval_pair_correlation_iff_three_regimes
    {R : ℝ → ℝ → ℝ → ℝ} (hR : IsNormalizedPairCountFamily R) :
    (∀ α β : ℝ, α ≤ β → Tendsto (fun T => R T α β) atTop (nhds (gueGeneralIntervalTarget α β))) ↔
    ((∀ α β : ℝ, 0 < α → α < β →
        Tendsto (fun T => R T α β) atTop (nhds (∫ u in α..β, guePairKernel u))) ∧
      Tendsto (fun T => R T 0 0) atTop (nhds 1) ∧
      (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ T : ℝ in atTop, R T 0 δ - R T 0 0 < η)) := by
  constructor
  · intro hgen
    refine ⟨?_, ?_, ?_⟩
    · intro α β hα hαβ
      have h := hgen α β (le_of_lt hαβ)
      have hnot : (0 : ℝ) ∉ Set.Icc α β := fun hm => by linarith [hm.1]
      simpa [gueGeneralIntervalTarget, hnot] using h
    · have h := hgen 0 0 (le_refl 0)
      simpa [gueGeneralIntervalTarget] using h
    · intro η hη
      let δ : ℝ := min (η / 2) 1
      have hδ : 0 < δ := lt_min (half_pos hη) zero_lt_one
      refine ⟨δ, hδ, ?_⟩
      have h_right := hgen 0 δ (le_of_lt hδ)
      have h_orig := hgen 0 0 (le_refl 0)
      have hdiff := h_right.sub h_orig
      have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) δ := ⟨le_refl 0, le_of_lt hδ⟩
      have htarg :
          gueGeneralIntervalTarget 0 δ - gueGeneralIntervalTarget 0 0 =
            ∫ u in (0 : ℝ)..δ, guePairKernel u := by
        simp [gueGeneralIntervalTarget, hmem]
      rw [htarg] at hdiff
      have hint_le : (∫ u in (0 : ℝ)..δ, guePairKernel u) ≤ δ := by
        calc (∫ u in (0 : ℝ)..δ, guePairKernel u)
            ≤ ∫ _u in (0 : ℝ)..δ, (1 : ℝ) :=
              intervalIntegral.integral_mono_on (le_of_lt hδ)
                (continuous_guePairKernel.intervalIntegrable 0 δ)
                (continuous_const.intervalIntegrable 0 δ)
                (fun u _ => (guePairKernel_mem_Icc u).2)
          _ = δ := by simp
      have hlt_η : (∫ u in (0 : ℝ)..δ, guePairKernel u) < η := by
        have hδ_le : δ ≤ η / 2 := min_le_left _ _
        linarith
      exact (tendsto_order.mp hdiff).2 η hlt_η
  · rintro ⟨hpos, hdiag, hmicro⟩
    have hsing_pos : ∀ c : ℝ, 0 < c → Tendsto (fun T => R T c c) atTop (nhds 0) := by
      intro c hc
      rw [Metric.tendsto_nhds]
      intro ε hε
      let r : ℝ := min (c / 2) (ε / 4)
      have hr : 0 < r := lt_min (half_pos hc) (by linarith)
      have hlo : 0 < c - r := by
        have : r ≤ c / 2 := min_le_left _ _
        linarith
      have hlt_int : c - r < c + r := by linarith
      have hconv := hpos (c - r) (c + r) hlo hlt_int
      have hint_bound : (∫ u in (c - r)..(c + r), guePairKernel u) ≤ 2 * r := by
        calc (∫ u in (c - r)..(c + r), guePairKernel u)
            ≤ ∫ _u in (c - r)..(c + r), (1 : ℝ) :=
              intervalIntegral.integral_mono_on (le_of_lt hlt_int)
                (continuous_guePairKernel.intervalIntegrable _ _)
                (continuous_const.intervalIntegrable _ _)
                (fun u _ => (guePairKernel_mem_Icc u).2)
          _ = 2 * r := by simp; ring
      have hlt_ε : (∫ u in (c - r)..(c + r), guePairKernel u) < ε := by
        have : r ≤ ε / 4 := min_le_right _ _
        linarith
      have hev_up := (tendsto_order.mp hconv).2 ε hlt_ε
      have hev_mono := hR.eventually_mono c c (c - r) (c + r) (by linarith) (by linarith) (le_refl c)
      have hev_nn := hR.eventually_nonneg c c (le_refl c)
      filter_upwards [hev_up, hev_mono, hev_nn] with T h_up h_mo h_nn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h_nn]
      linarith
    have hzero_right : ∀ β : ℝ, 0 < β →
        Tendsto (fun T => R T 0 β) atTop (nhds ((∫ u in (0 : ℝ)..β, guePairKernel u) + 1)) := by
      intro β hβ
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ₀, hδ₀, hev_micro⟩ := hmicro (ε / 4) (by linarith)
      let δ : ℝ := min δ₀ (min (β / 2) (ε / 4))
      have hδ_pos : 0 < δ := lt_min hδ₀ (lt_min (half_pos hβ) (by linarith))
      have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
      have hδ_lt_β : δ < β := by
        have : δ ≤ β / 2 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      have hδ_le_ε : δ ≤ ε / 4 := (min_le_right _ _).trans (min_le_right _ _)
      have hsplit_T := hR.eventually_split 0 δ β (le_of_lt hδ_pos) (le_of_lt hδ_lt_β)
      have hmono_δ := hR.eventually_mono 0 δ 0 δ₀ (le_refl 0) hδ_le_δ₀ (le_of_lt hδ_pos)
      have hmono_orig := hR.eventually_mono 0 0 0 δ (le_refl 0) (le_of_lt hδ_pos) (le_refl 0)
      have hconv_tail := hpos δ β hδ_pos hδ_lt_β
      have hconv_dd := hsing_pos δ hδ_pos
      have hev_orig := Metric.tendsto_nhds.mp hdiag (ε / 4) (by linarith)
      have hev_tail := Metric.tendsto_nhds.mp hconv_tail (ε / 4) (by linarith)
      have hev_dd := Metric.tendsto_nhds.mp hconv_dd (ε / 4) (by linarith)
      have hint_split :
          (∫ u in (0 : ℝ)..β, guePairKernel u) =
            (∫ u in (0 : ℝ)..δ, guePairKernel u) + (∫ u in δ..β, guePairKernel u) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (continuous_guePairKernel.intervalIntegrable 0 δ)
          (continuous_guePairKernel.intervalIntegrable δ β)).symm
      have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..δ, guePairKernel u :=
        intervalIntegral.integral_nonneg (le_of_lt hδ_pos) (fun u _ => (guePairKernel_mem_Icc u).1)
      have hint_le : (∫ u in (0 : ℝ)..δ, guePairKernel u) ≤ δ := by
        calc (∫ u in (0 : ℝ)..δ, guePairKernel u)
            ≤ ∫ _u in (0 : ℝ)..δ, (1 : ℝ) :=
              intervalIntegral.integral_mono_on (le_of_lt hδ_pos)
                (continuous_guePairKernel.intervalIntegrable 0 δ)
                (continuous_const.intervalIntegrable 0 δ)
                (fun u _ => (guePairKernel_mem_Icc u).2)
          _ = δ := by simp
      filter_upwards [hsplit_T, hmono_δ, hmono_orig, hev_micro, hev_orig, hev_tail, hev_dd] with
        T hsp hm_hi hm_lo hmic horig htl hdd
      rw [Real.dist_eq] at horig htl hdd ⊢
      rw [sub_zero] at hdd
      have hident :
          R T 0 β - ((∫ u in (0 : ℝ)..β, guePairKernel u) + 1) =
            (R T 0 δ - R T 0 0) + (R T 0 0 - 1) +
            (R T δ β - ∫ u in δ..β, guePairKernel u) - R T δ δ -
            (∫ u in (0 : ℝ)..δ, guePairKernel u) := by
        rw [hint_split]
        linarith
      rw [hident]
      obtain ⟨horig_l, horig_u⟩ := abs_lt.mp horig
      obtain ⟨htl_l, htl_u⟩ := abs_lt.mp htl
      obtain ⟨hdd_l, hdd_u⟩ := abs_lt.mp hdd
      rw [abs_lt]
      constructor <;> linarith
    have hzero_left : ∀ α : ℝ, α < 0 →
        Tendsto (fun T => R T α 0) atTop (nhds ((∫ u in α..(0 : ℝ), guePairKernel u) + 1)) := by
      intro α hα
      have hsym := hR.eventually_symm α 0 (le_of_lt hα)
      have hr := hzero_right (-α) (by linarith)
      have hint_sym :
          (∫ u in (0 : ℝ)..(-α), guePairKernel u) = ∫ u in α..(0 : ℝ), guePairKernel u := by
        have hcomp := intervalIntegral.integral_comp_neg guePairKernel (a := α) (b := (0 : ℝ))
        simp only [neg_zero, guePairKernel_even] at hcomp
        exact hcomp.symm
      rw [hint_sym] at hr
      refine hr.congr' ?_
      filter_upwards [hsym] with T hT
      simpa using hT
    intro α β hαβ
    rcases lt_trichotomy 0 α with hα_pos | rfl | hα_neg
    · have hnot : (0 : ℝ) ∉ Set.Icc α β := fun hm => by linarith [hm.1]
      rcases lt_or_eq_of_le hαβ with hlt | rfl
      · unfold gueGeneralIntervalTarget
        rw [ite_false hnot, add_zero]
        exact hpos α β hα_pos hlt
      · unfold gueGeneralIntervalTarget
        rw [ite_false hnot, intervalIntegral.integral_same, add_zero]
        exact hsing_pos α hα_pos
    · have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) β := ⟨le_refl 0, hαβ⟩
      rcases lt_or_eq_of_le hαβ with hβ_pos | rfl
      · unfold gueGeneralIntervalTarget
        rw [ite_true hmem]
        exact hzero_right β hβ_pos
      · unfold gueGeneralIntervalTarget
        rw [ite_true hmem, intervalIntegral.integral_same, zero_add]
        exact hdiag
    · rcases lt_trichotomy β 0 with hβ_neg | rfl | hβ_pos
      · have hnot : (0 : ℝ) ∉ Set.Icc α β := fun hm => by linarith [hm.2]
        have hsym := hR.eventually_symm α β hαβ
        have hint_sym :
            (∫ u in (-β)..(-α), guePairKernel u) = ∫ u in α..β, guePairKernel u := by
          have hcomp := intervalIntegral.integral_comp_neg guePairKernel (a := α) (b := β)
          simp only [guePairKernel_even] at hcomp
          exact hcomp.symm
        rcases lt_or_eq_of_le hαβ with hlt | rfl
        · have hr := hpos (-β) (-α) (by linarith) (by linarith)
          rw [hint_sym] at hr
          unfold gueGeneralIntervalTarget
          rw [ite_false hnot, add_zero]
          exact hr.congr' hsym
        · have hr := hsing_pos (-α) (by linarith)
          unfold gueGeneralIntervalTarget
          rw [ite_false hnot, intervalIntegral.integral_same, add_zero]
          exact hr.congr' hsym
      · have hmem : (0 : ℝ) ∈ Set.Icc α (0 : ℝ) := ⟨le_of_lt hα_neg, le_refl 0⟩
        unfold gueGeneralIntervalTarget
        rw [ite_true hmem]
        exact hzero_left α hα_neg
      · have hmem : (0 : ℝ) ∈ Set.Icc α β := ⟨le_of_lt hα_neg, le_of_lt hβ_pos⟩
        have hsp := hR.eventually_split α 0 β (le_of_lt hα_neg) (le_of_lt hβ_pos)
        have hl := hzero_left α hα_neg
        have hr := hzero_right β hβ_pos
        have hcomb := (hl.add hr).sub hdiag
        have htarg :
            ((∫ u in α..(0 : ℝ), guePairKernel u) + 1) +
              ((∫ u in (0 : ℝ)..β, guePairKernel u) + 1) - 1 =
            gueGeneralIntervalTarget α β := by
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (continuous_guePairKernel.intervalIntegrable (μ := volume) α 0)
            (continuous_guePairKernel.intervalIntegrable (μ := volume) 0 β)
          simp only [gueGeneralIntervalTarget, hmem, ↓reduceIte]
          linarith
        rw [htarg] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [hsp] with T hT
        linarith

/-- **Multiplicity-to-Simplicity Combinatorial Inequality**:
for every finite index set `S` and multiplicity weight `m : ι → ℕ`, whenever
`(∑ m_i) / W → 1` and `(∑ m_i²) / W → 1`, the simple-zero proportion `(∑_{m_i = 1} 1) / W`
converges to `1` (`100%` simple zeros). -/
theorem essential_simplicity_implies_asymptotic_simple_zeros
    {ι : Type*} (S : ℕ → Finset ι) (m : ℕ → ι → ℕ) (W : ℕ → ℝ)
    (hW_pos : ∀ᶠ k in atTop, 0 < W k)
    (hN_lim : Tendsto (fun k => (∑ i ∈ S k, (m k i : ℝ)) / W k) atTop (nhds 1))
    (hM_lim : Tendsto (fun k => (∑ i ∈ S k, ((m k i : ℝ) ^ 2)) / W k) atTop (nhds 1)) :
    Tendsto (fun k => (∑ i ∈ S k, if m k i = 1 then (1 : ℝ) else 0) / W k) atTop (nhds 1) := by
  have hpt_lo : ∀ n : ℕ, 2 * (n : ℝ) - (n : ℝ) ^ 2 ≤ (if n = 1 then (1 : ℝ) else 0) := by
    intro n
    rcases n with _ | _ | n'
    · norm_num
    · norm_num
    · have hne : n' + 1 + 1 ≠ 1 := by omega
      rw [ite_false hne]
      push_cast
      nlinarith
  have hpt_hi : ∀ n : ℕ, (if n = 1 then (1 : ℝ) else 0) ≤ (n : ℝ) := by
    intro n
    split_ifs with h
    · subst h; norm_num
    · positivity
  have hlo_lim :
      Tendsto (fun k => 2 * ((∑ i ∈ S k, (m k i : ℝ)) / W k) -
        ((∑ i ∈ S k, ((m k i : ℝ) ^ 2)) / W k)) atTop (nhds 1) := by
    have h := (hN_lim.const_mul 2).sub hM_lim
    have hval : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    rwa [hval] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hN_lim ?_ ?_
  · filter_upwards [hW_pos] with k hk
    have hsum := Finset.sum_le_sum (s := S k) (fun i _ => hpt_lo (m k i))
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hk)
    calc 2 * ((∑ i ∈ S k, (m k i : ℝ)) / W k) - ((∑ i ∈ S k, (m k i : ℝ) ^ 2) / W k)
        = (2 * ∑ i ∈ S k, (m k i : ℝ) - ∑ i ∈ S k, (m k i : ℝ) ^ 2) / W k := by ring
      _ ≤ (∑ i ∈ S k, if m k i = 1 then (1 : ℝ) else 0) / W k := hdiv
  · filter_upwards [hW_pos] with k hk
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum (s := S k) (fun i _ => hpt_hi (m k i))) (le_of_lt hk)

/-- **Separation Barrier I — Uniform Double-Multiplicity Model**:
there exists a normalized pair-count family `R` (`IsNormalizedPairCountFamily R`) satisfying both
positive-interval GUE convergence (`0 < α < β`) and vanishing microscopic off-diagonal mass, yet
violating general-interval GUE convergence at `0 ∈ [α, β]` because `R T 0 0 = 2 ≠ 1`. -/
theorem uniform_double_multiplicity_separates_general_from_positive :
    ∃ R : ℝ → ℝ → ℝ → ℝ,
      IsNormalizedPairCountFamily R ∧
      (∀ α β : ℝ, 0 < α → α < β →
        Tendsto (fun T => R T α β) atTop (nhds (∫ u in α..β, guePairKernel u))) ∧
      (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in atTop, R T 0 δ - R T 0 0 < η) ∧
      ¬ Tendsto (fun T => R T 0 0) atTop (nhds (gueGeneralIntervalTarget 0 0)) := by
  let R : ℝ → ℝ → ℝ → ℝ := fun _T α β =>
    (∫ u in α..β, guePairKernel u) + if (0 : ℝ) ∈ Set.Icc α β then 2 else 0
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro α β hαβ
      refine Filter.Eventually.of_forall fun _ => ?_
      dsimp [R]
      have h_nn : 0 ≤ ∫ u in α..β, guePairKernel u :=
        intervalIntegral.integral_nonneg hαβ (fun u _ => (guePairKernel_mem_Icc u).1)
      split_ifs <;> linarith
    · intro α₁ β₁ α₂ β₂ hα hβ _
      refine Filter.Eventually.of_forall fun _ => ?_
      dsimp [R]
      have hint_decomp : (∫ u in α₂..β₂, guePairKernel u) =
          (∫ u in α₂..α₁, guePairKernel u) + (∫ u in α₁..β₁, guePairKernel u) +
          (∫ u in β₁..β₂, guePairKernel u) := by
        have ha := (intervalIntegral.integral_add_adjacent_intervals
          (continuous_guePairKernel.intervalIntegrable (μ := volume) α₂ α₁)
          (continuous_guePairKernel.intervalIntegrable (μ := volume) α₁ β₁)).symm
        have hb := (intervalIntegral.integral_add_adjacent_intervals
          (continuous_guePairKernel.intervalIntegrable (μ := volume) α₂ β₁)
          (continuous_guePairKernel.intervalIntegrable (μ := volume) β₁ β₂)).symm
        linarith
      have h_l : 0 ≤ ∫ u in α₂..α₁, guePairKernel u :=
        intervalIntegral.integral_nonneg hα (fun u _ => (guePairKernel_mem_Icc u).1)
      have h_r : 0 ≤ ∫ u in β₁..β₂, guePairKernel u :=
        intervalIntegral.integral_nonneg hβ (fun u _ => (guePairKernel_mem_Icc u).1)
      have hsub_ind :
          (if (0 : ℝ) ∈ Set.Icc α₁ β₁ then (2 : ℝ) else 0) ≤
            (if (0 : ℝ) ∈ Set.Icc α₂ β₂ then (2 : ℝ) else 0) := by
        split_ifs with hm1 hm2
        · norm_num
        · exfalso; exact hm2 ⟨hα.trans hm1.1, hm1.2.trans hβ⟩
        · norm_num
        · norm_num
      linarith
    · intro α β _
      refine Filter.Eventually.of_forall fun _ => ?_
      dsimp [R]
      have hcomp := intervalIntegral.integral_comp_neg guePairKernel (a := α) (b := β)
      simp only [guePairKernel_even] at hcomp
      have hind : ((0 : ℝ) ∈ Set.Icc (-β) (-α)) ↔ ((0 : ℝ) ∈ Set.Icc α β) := by
        simp only [mem_Icc]
        constructor <;> intro h <;> constructor <;> linarith
      rw [hcomp, if_congr hind rfl rfl]
    · intro α β γ hαβ hβγ
      refine Filter.Eventually.of_forall fun _ => ?_
      dsimp [R]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (continuous_guePairKernel.intervalIntegrable (μ := volume) α β)
        (continuous_guePairKernel.intervalIntegrable (μ := volume) β γ)
      simp only [intervalIntegral.integral_same]
      by_cases h1 : (0 : ℝ) ∈ Set.Icc α β <;>
      by_cases h2 : (0 : ℝ) ∈ Set.Icc β γ
      · have h3 : (0 : ℝ) ∈ Set.Icc α γ := ⟨h1.1, h2.2⟩
        have h4 : (0 : ℝ) ∈ Set.Icc β β := ⟨h2.1, h1.2⟩
        rw [ite_true h1, ite_true h2, ite_true h3, ite_true h4]
        linarith
      · have h3 : (0 : ℝ) ∈ Set.Icc α γ := ⟨h1.1, h1.2.trans hβγ⟩
        have h4 : (0 : ℝ) ∉ Set.Icc β β := fun hm => h2 ⟨hm.1, hm.2.trans hβγ⟩
        rw [ite_true h1, ite_false h2, ite_true h3, ite_false h4]
        linarith
      · have h3 : (0 : ℝ) ∈ Set.Icc α γ := ⟨hαβ.trans h2.1, h2.2⟩
        have h4 : (0 : ℝ) ∉ Set.Icc β β := fun hm => h1 ⟨hαβ.trans hm.1, hm.2⟩
        rw [ite_false h1, ite_true h2, ite_true h3, ite_false h4]
        linarith
      · have h3 : (0 : ℝ) ∉ Set.Icc α γ := by
          intro hm
          rcases le_total 0 β with hle | hge
          · exact h1 ⟨hm.1, hle⟩
          · exact h2 ⟨hge, hm.2⟩
        have h4 : (0 : ℝ) ∉ Set.Icc β β := fun hm => h1 ⟨hαβ.trans hm.1, hm.2⟩
        rw [ite_false h1, ite_false h2, ite_false h3, ite_false h4]
        linarith
  · intro α β hα _
    have hnot : (0 : ℝ) ∉ Set.Icc α β := fun hm => by linarith [hm.1]
    dsimp [R]
    simp only [ite_false hnot, add_zero]
    exact tendsto_const_nhds
  · intro η hη
    let δ : ℝ := min (η / 2) 1
    have hδ : 0 < δ := lt_min (half_pos hη) zero_lt_one
    refine ⟨δ, hδ, Filter.Eventually.of_forall fun _ => ?_⟩
    have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) δ := ⟨le_refl 0, le_of_lt hδ⟩
    have hmem_zero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 0 := ⟨le_refl 0, le_refl 0⟩
    dsimp [R]
    rw [ite_true hmem, ite_true hmem_zero, intervalIntegral.integral_same]
    have hint_le : (∫ u in (0 : ℝ)..δ, guePairKernel u) ≤ δ := by
      calc (∫ u in (0 : ℝ)..δ, guePairKernel u)
          ≤ ∫ _u in (0 : ℝ)..δ, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (le_of_lt hδ)
              (continuous_guePairKernel.intervalIntegrable 0 δ)
              (continuous_const.intervalIntegrable 0 δ)
              (fun u _ => (guePairKernel_mem_Icc u).2)
        _ = δ := by simp
    have : δ ≤ η / 2 := min_le_left _ _
    linarith
  · intro hbad
    have hmem_zero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 0 := ⟨le_refl 0, le_refl 0⟩
    have hconst : Tendsto (fun _ : ℝ => (2 : ℝ)) atTop (nhds 1) := by
      unfold gueGeneralIntervalTarget at hbad
      dsimp [R] at hbad
      rwa [ite_true hmem_zero, ite_true hmem_zero, intervalIntegral.integral_same, zero_add,
        zero_add] at hbad
    have heq : (2 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hconst
    norm_num at heq

/-- **Separation Barrier II — Microscopic Simple-Zero Doublet Leakage**:
there exists a normalized pair-count family `R` (`IsNormalizedPairCountFamily R`) satisfying
**both** positive-interval GUE convergence (`0 < α < β`) **and** strict diagonal simplicity
(`R T 0 0 = 1`, `100%` simple zeros), yet failing general-interval GUE convergence on `[0, β]`
(`0 < β`) because distinct simple-zero pairs at sub-logarithmic spacing `± 1 / T` (`T ≥ 2`) escape
every fixed positive interval `[α, β]` while injecting mass `+1 / 2` into `(0, β]`. -/
theorem microscopic_doublet_separates_general_from_positive_and_simple :
    ∃ R : ℝ → ℝ → ℝ → ℝ,
      IsNormalizedPairCountFamily R ∧
      (∀ α β : ℝ, 0 < α → α < β →
        Tendsto (fun T => R T α β) atTop (nhds (∫ u in α..β, guePairKernel u))) ∧
      Tendsto (fun T => R T 0 0) atTop (nhds 1) ∧
      (∀ β : ℝ, 0 < β →
        ¬ Tendsto (fun T => R T 0 β) atTop (nhds (gueGeneralIntervalTarget 0 β))) := by
  let atom : ℝ → ℝ → ℝ → ℝ := fun T α β =>
    (if (0 : ℝ) ∈ Set.Icc α β then (1 : ℝ) else 0) +
    (if (1 / max T 2 : ℝ) ∈ Set.Icc α β then (1 / 2 : ℝ) else 0) +
    (if (-1 / max T 2 : ℝ) ∈ Set.Icc α β then (1 / 2 : ℝ) else 0)
  let R : ℝ → ℝ → ℝ → ℝ := fun T α β =>
    (∫ u in α..β, guePairKernel u) + atom T α β
  have hpoint_split : ∀ (x α β γ : ℝ), α ≤ β → β ≤ γ →
      (if x ∈ Set.Icc α β then (1 : ℝ) else 0) + (if x ∈ Set.Icc β γ then 1 else 0) =
        (if x ∈ Set.Icc α γ then 1 else 0) + (if x ∈ Set.Icc β β then 1 else 0) := by
    intro x α β γ hαβ hβγ
    by_cases h1 : x ∈ Set.Icc α β <;> by_cases h2 : x ∈ Set.Icc β γ
    · have h3 : x ∈ Set.Icc α γ := ⟨h1.1, h2.2⟩
      have h4 : x ∈ Set.Icc β β := ⟨h2.1, h1.2⟩
      rw [ite_true h1, ite_true h2, ite_true h3, ite_true h4]
    · have h3 : x ∈ Set.Icc α γ := ⟨h1.1, h1.2.trans hβγ⟩
      have h4 : x ∉ Set.Icc β β := fun hm => h2 ⟨hm.1, hm.2.trans hβγ⟩
      rw [ite_true h1, ite_false h2, ite_true h3, ite_false h4]
    · have h3 : x ∈ Set.Icc α γ := ⟨hαβ.trans h2.1, h2.2⟩
      have h4 : x ∉ Set.Icc β β := fun hm => h1 ⟨hαβ.trans hm.1, hm.2⟩
      rw [ite_false h1, ite_true h2, ite_true h3, ite_false h4]
      ring
    · have h3 : x ∉ Set.Icc α γ := by
        intro hm
        rcases le_total x β with hle | hge
        · exact h1 ⟨hm.1, hle⟩
        · exact h2 ⟨hge, hm.2⟩
      have h4 : x ∉ Set.Icc β β := fun hm => h1 ⟨hαβ.trans hm.1, hm.2⟩
      rw [ite_false h1, ite_false h2, ite_false h3, ite_false h4]
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro α β hαβ
      refine Filter.Eventually.of_forall fun T => ?_
      have h_int : 0 ≤ ∫ u in α..β, guePairKernel u :=
        intervalIntegral.integral_nonneg hαβ (fun u _ => (guePairKernel_mem_Icc u).1)
      have ha_zero : 0 ≤ (if (0 : ℝ) ∈ Set.Icc α β then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have ha_pos : 0 ≤ (if (1 / max T 2 : ℝ) ∈ Set.Icc α β then (1 / 2 : ℝ) else 0) := by
        split_ifs <;> norm_num
      have ha_neg : 0 ≤ (if (-1 / max T 2 : ℝ) ∈ Set.Icc α β then (1 / 2 : ℝ) else 0) := by
        split_ifs <;> norm_num
      dsimp [R, atom]
      linarith
    · intro α₁ β₁ α₂ β₂ hα hβ _
      refine Filter.Eventually.of_forall fun T => ?_
      dsimp [R, atom]
      have hint_decomp : (∫ u in α₂..β₂, guePairKernel u) =
          (∫ u in α₂..α₁, guePairKernel u) + (∫ u in α₁..β₁, guePairKernel u) +
          (∫ u in β₁..β₂, guePairKernel u) := by
        have ha := (intervalIntegral.integral_add_adjacent_intervals
          (continuous_guePairKernel.intervalIntegrable (μ := volume) α₂ α₁)
          (continuous_guePairKernel.intervalIntegrable (μ := volume) α₁ β₁)).symm
        have hb := (intervalIntegral.integral_add_adjacent_intervals
          (continuous_guePairKernel.intervalIntegrable (μ := volume) α₂ β₁)
          (continuous_guePairKernel.intervalIntegrable (μ := volume) β₁ β₂)).symm
        linarith
      have h_l : 0 ≤ ∫ u in α₂..α₁, guePairKernel u :=
        intervalIntegral.integral_nonneg hα (fun u _ => (guePairKernel_mem_Icc u).1)
      have h_r : 0 ≤ ∫ u in β₁..β₂, guePairKernel u :=
        intervalIntegral.integral_nonneg hβ (fun u _ => (guePairKernel_mem_Icc u).1)
      have hmon : ∀ (x c : ℝ), 0 ≤ c →
          (if x ∈ Set.Icc α₁ β₁ then c else 0) ≤ (if x ∈ Set.Icc α₂ β₂ then c else 0) := by
        intro x c hc
        split_ifs with hm1 hm2
        · exact le_refl c
        · exfalso; exact hm2 ⟨hα.trans hm1.1, hm1.2.trans hβ⟩
        · exact hc
        · exact le_refl 0
      have hm_zero := hmon 0 1 (by norm_num)
      have hm_pos := hmon (1 / max T 2) (1 / 2) (by norm_num)
      have hm_neg := hmon (-1 / max T 2) (1 / 2) (by norm_num)
      linarith
    · intro α β _
      refine Filter.Eventually.of_forall fun T => ?_
      dsimp [R, atom]
      have hcomp := intervalIntegral.integral_comp_neg guePairKernel (a := α) (b := β)
      simp only [guePairKernel_even] at hcomp
      have hrefl : ∀ x : ℝ, (x ∈ Set.Icc (-β) (-α)) ↔ (-x ∈ Set.Icc α β) := by
        intro x
        simp only [mem_Icc]
        constructor <;> intro h <;> constructor <;> linarith
      have h_orig : ((0 : ℝ) ∈ Set.Icc (-β) (-α)) ↔ ((0 : ℝ) ∈ Set.Icc α β) := by
        simpa using hrefl 0
      have h_pos : ((1 / max T 2 : ℝ) ∈ Set.Icc (-β) (-α)) ↔
          ((-1 / max T 2 : ℝ) ∈ Set.Icc α β) := by
        have := hrefl (1 / max T 2)
        simpa [neg_div] using this
      have h_neg : ((-1 / max T 2 : ℝ) ∈ Set.Icc (-β) (-α)) ↔
          ((1 / max T 2 : ℝ) ∈ Set.Icc α β) := by
        have := hrefl (-1 / max T 2)
        have hneg : -(-1 / max T 2) = 1 / max T 2 := by ring
        simpa [hneg] using this
      rw [hcomp, if_congr h_orig rfl rfl, if_congr h_pos rfl rfl, if_congr h_neg rfl rfl]
      ring
    · intro α β γ hαβ hβγ
      refine Filter.Eventually.of_forall fun T => ?_
      dsimp [R, atom]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (continuous_guePairKernel.intervalIntegrable (μ := volume) α β)
        (continuous_guePairKernel.intervalIntegrable (μ := volume) β γ)
      simp only [intervalIntegral.integral_same]
      have hs_orig := hpoint_split 0 α β γ hαβ hβγ
      have hs_pos := hpoint_split (1 / max T 2) α β γ hαβ hβγ
      have hs_neg := hpoint_split (-1 / max T 2) α β γ hαβ hβγ
      have half_rewrite : ∀ p : Prop, [Decidable p] →
          (if p then (1 / 2 : ℝ) else 0) = (1 / 2 : ℝ) * (if p then 1 else 0) := by
        intro p _; split_ifs <;> ring
      simp only [half_rewrite]
      linarith
  · intro α β hα _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (max (2 : ℝ) (1 / α))] with T hT
    have hT_two : (2 : ℝ) < T := lt_of_le_of_lt (le_max_left _ _) hT
    have hT_inv : 1 / α < T := lt_of_le_of_lt (le_max_right _ _) hT
    have hmax : max T 2 = T := max_eq_left (le_of_lt hT_two)
    have hlt_a : 1 / T < α := by
      rw [div_lt_iff₀ (by linarith)]
      have hmul : (1 / α) * α < T * α := mul_lt_mul_of_pos_right hT_inv hα
      rw [one_div_mul_cancel (ne_of_gt hα)] at hmul
      linarith
    have h_orig : (0 : ℝ) ∉ Set.Icc α β := fun hm => by linarith [hm.1]
    have h_pos : (1 / max T 2 : ℝ) ∉ Set.Icc α β := by
      rw [hmax]; exact fun hm => by linarith [hm.1]
    have h_neg : (-1 / max T 2 : ℝ) ∉ Set.Icc α β := by
      rw [hmax]
      have : -1 / T < 0 := by
        rw [neg_div]
        exact neg_neg_of_pos (div_pos zero_lt_one (by linarith))
      exact fun hm => by linarith [hm.1]
    dsimp [R, atom]
    rw [ite_false h_orig, ite_false h_pos, ite_false h_neg]
    ring
  · refine tendsto_const_nhds.congr' ?_
    refine Filter.Eventually.of_forall fun T => ?_
    have hmax_pos : 0 < max T 2 := lt_of_lt_of_le (by norm_num) (le_max_right T 2)
    have hmem_zero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 0 := ⟨le_refl 0, le_refl 0⟩
    have hp_not : (1 / max T 2 : ℝ) ∉ Set.Icc (0 : ℝ) 0 := by
      have : 0 < (1 / max T 2 : ℝ) := div_pos zero_lt_one hmax_pos
      exact fun hm => by linarith [hm.2]
    have hn_not : (-1 / max T 2 : ℝ) ∉ Set.Icc (0 : ℝ) 0 := by
      have : (-1 / max T 2 : ℝ) < 0 := by
        rw [neg_div]; exact neg_neg_of_pos (div_pos zero_lt_one hmax_pos)
      exact fun hm => by linarith [hm.1]
    dsimp [R, atom]
    rw [intervalIntegral.integral_same, ite_true hmem_zero, ite_false hp_not, ite_false hn_not]
    ring
  · intro β hβ hbad
    have hlim_actual :
        Tendsto (fun T => R T 0 β) atTop
          (nhds ((∫ u in (0 : ℝ)..β, guePairKernel u) + 3 / 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (max (2 : ℝ) (1 / β))] with T hT
      have hT_two : (2 : ℝ) < T := lt_of_le_of_lt (le_max_left _ _) hT
      have hT_inv : 1 / β < T := lt_of_le_of_lt (le_max_right _ _) hT
      have hmax : max T 2 = T := max_eq_left (le_of_lt hT_two)
      have hle_b : 1 / T ≤ β := by
        apply le_of_lt
        rw [div_lt_iff₀ (by linarith)]
        have hmul : (1 / β) * β < T * β := mul_lt_mul_of_pos_right hT_inv hβ
        rw [one_div_mul_cancel (ne_of_gt hβ)] at hmul
        linarith
      have h_orig : (0 : ℝ) ∈ Set.Icc (0 : ℝ) β := ⟨le_refl 0, le_of_lt hβ⟩
      have h_pos : (1 / max T 2 : ℝ) ∈ Set.Icc (0 : ℝ) β := by
        rw [hmax]
        exact ⟨le_of_lt (div_pos zero_lt_one (by linarith)), hle_b⟩
      have h_neg : (-1 / max T 2 : ℝ) ∉ Set.Icc (0 : ℝ) β := by
        rw [hmax]
        have : -1 / T < 0 := by
          rw [neg_div]; exact neg_neg_of_pos (div_pos zero_lt_one (by linarith))
        exact fun hm => by linarith [hm.1]
      dsimp [R, atom]
      rw [ite_true h_orig, ite_true h_pos, ite_false h_neg]
      ring
    have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) β := ⟨le_refl 0, le_of_lt hβ⟩
    have heq := tendsto_nhds_unique hlim_actual hbad
    unfold gueGeneralIntervalTarget at heq
    rw [ite_true hmem] at heq
    linarith

/-- **Unconditional Deduction of Arbitrarily Small Normalized Zero Spacings (`μ⁻ = 0`)**:
if `zetaPairCorrelationCount T α β / riemannVonMangoldtScale T → ∫_α^β guePairKernel u du` holds
for all `0 < α < β`, then for **every** `ε > 0` and every pair threshold `M : ℕ`, eventually for
all sufficiently large `T`, there exist at least `M` multiplicity-weighted ordered pairs of
**distinct** critical-line zeros `(γ₁, γ₂) ∈ (0, T]²` with
`0 < γ₁ - γ₂ ≤ 2 * π * ε / log T`. -/
theorem montgomery_positive_interval_implies_arbitrarily_small_gaps
    (hMPC : ∀ α β : ℝ, 0 < α → α < β →
      Tendsto (fun T : ℝ => (zetaPairCorrelationCount T α β : ℝ) / riemannVonMangoldtScale T)
        atTop (nhds (∫ u in α..β, guePairKernel u)))
    (ε : ℝ) (hε : 0 < ε) (M : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      M ≤ ∑ᶠ p ∈ {q : ℝ × ℝ | q.1 ∈ Set.Ioc 0 T ∧ q.2 ∈ Set.Ioc 0 T ∧
          0 < q.1 - q.2 ∧ q.1 - q.2 ≤ 2 * Real.pi * ε / Real.log T},
        zetaCriticalZeroMultiplicity p.1 * zetaCriticalZeroMultiplicity p.2 := by
  have hpos_int : 0 < ∫ u in (ε / 2)..ε, guePairKernel u :=
    guePairKernel_integral_pos (le_of_lt (half_pos hε)) (half_lt_self hε)
  let c : ℝ := (∫ u in (ε / 2)..ε, guePairKernel u) / 2
  have hc_pos : 0 < c := half_pos hpos_int
  have hconv := hMPC (ε / 2) ε (half_pos hε) (half_lt_self hε)
  have hev_ratio : ∀ᶠ T : ℝ in atTop,
      c < (zetaPairCorrelationCount T (ε / 2) ε : ℝ) / riemannVonMangoldtScale T :=
    (tendsto_order.mp hconv).1 c (half_lt_self hpos_int)
  let thresholdT : ℝ := max (Real.exp 1) (2 * Real.pi * (M : ℝ) / c + 1)
  filter_upwards [hev_ratio, eventually_ge_atTop thresholdT] with T hrat hT
  have hTe : Real.exp 1 ≤ T := le_trans (le_max_left _ _) hT
  have hTm : 2 * Real.pi * (M : ℝ) / c + 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hTe
  have hlog_ge : 1 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 1) hTe
    rwa [Real.log_exp] at this
  have hscale_ge : T / (2 * Real.pi) ≤ riemannVonMangoldtScale T := by
    unfold riemannVonMangoldtScale
    have hdiv_nn : 0 ≤ T / (2 * Real.pi) := div_nonneg (le_of_lt hT_pos) (by positivity)
    nlinarith
  have hscale_pos : 0 < riemannVonMangoldtScale T := by
    have : 0 < T / (2 * Real.pi) := div_pos hT_pos (by positivity)
    linarith
  have hcount_gt : (M : ℝ) ≤ (zetaPairCorrelationCount T (ε / 2) ε : ℝ) := by
    have h_one : c * riemannVonMangoldtScale T < (zetaPairCorrelationCount T (ε / 2) ε : ℝ) :=
      (lt_div_iff₀ hscale_pos).mp hrat
    have h_two : (M : ℝ) < c * (T / (2 * Real.pi)) := by
      have hπ : 0 < 2 * Real.pi := by positivity
      have hMc : 2 * Real.pi * (M : ℝ) / c < T := by linarith
      have hMc_mul : 2 * Real.pi * (M : ℝ) < c * T := by
        have := (div_lt_iff₀ hc_pos).mp hMc
        linarith
      have hrew : c * (T / (2 * Real.pi)) = (c * T) / (2 * Real.pi) := by ring
      rw [hrew, lt_div_iff₀ hπ]
      linarith
    nlinarith
  have hM_nat : M ≤ zetaPairCorrelationCount T (ε / 2) ε := by exact_mod_cast hcount_gt
  refine le_trans hM_nat ?_
  let supp : Set (ℝ × ℝ) :=
    {x | x ∈ Set.Ioc 0 T ∧ zetaCriticalZeroMultiplicity x ≠ 0} ×ˢ
    {x | x ∈ Set.Ioc 0 T ∧ zetaCriticalZeroMultiplicity x ≠ 0}
  have hsupp_fin : supp.Finite :=
    (zetaCriticalOrdinates_finite_Ioc T).prod (zetaCriticalOrdinates_finite_Ioc T)
  let narrowSet : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | q.1 ∈ Set.Ioc 0 T ∧ q.2 ∈ Set.Ioc 0 T ∧
      2 * Real.pi * (ε / 2) / Real.log T ≤ q.1 - q.2 ∧
      q.1 - q.2 ≤ 2 * Real.pi * ε / Real.log T}
  let wideSet : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | q.1 ∈ Set.Ioc 0 T ∧ q.2 ∈ Set.Ioc 0 T ∧
      0 < q.1 - q.2 ∧ q.1 - q.2 ≤ 2 * Real.pi * ε / Real.log T}
  have hfin_narrow : (narrowSet ∩ Function.support (fun p : ℝ × ℝ =>
      zetaCriticalZeroMultiplicity p.1 * zetaCriticalZeroMultiplicity p.2)).Finite := by
    refine hsupp_fin.subset fun p hp => ?_
    rcases hp with ⟨hp_in, hmul⟩
    exact ⟨⟨hp_in.1, left_ne_zero_of_mul hmul⟩, ⟨hp_in.2.1, right_ne_zero_of_mul hmul⟩⟩
  have hfin_wide : (wideSet ∩ Function.support (fun p : ℝ × ℝ =>
      zetaCriticalZeroMultiplicity p.1 * zetaCriticalZeroMultiplicity p.2)).Finite := by
    refine hsupp_fin.subset fun p hp => ?_
    rcases hp with ⟨hp_in, hmul⟩
    exact ⟨⟨hp_in.1, left_ne_zero_of_mul hmul⟩, ⟨hp_in.2.1, right_ne_zero_of_mul hmul⟩⟩
  have hsub_sets : narrowSet ⊆ wideSet := by
    intro q hq
    refine ⟨hq.1, hq.2.1, ?_, hq.2.2.2⟩
    have hpos_lo : 0 < 2 * Real.pi * (ε / 2) / Real.log T :=
      div_pos (by positivity) (by linarith)
    linarith [hq.2.2.1]
  change (∑ᶠ p ∈ narrowSet,
      zetaCriticalZeroMultiplicity p.1 * zetaCriticalZeroMultiplicity p.2) ≤
    ∑ᶠ p ∈ wideSet,
      zetaCriticalZeroMultiplicity p.1 * zetaCriticalZeroMultiplicity p.2
  rw [← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum _ hfin_narrow,
      ← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum _ hfin_wide]
  refine Finset.sum_le_sum_of_subset ?_
  intro p hp
  rw [Set.Finite.mem_toFinset] at hp ⊢
  exact ⟨hsub_sets hp.1, hp.2⟩

end ThreeRegimeGeneralIntervalEquivalence

end

end TruthMines.MontgomeryPairCorrelationAndBandlimitBarriers
