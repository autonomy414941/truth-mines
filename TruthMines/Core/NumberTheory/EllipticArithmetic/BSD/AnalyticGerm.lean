module
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Meromorphic.NormalForm
public import TruthMines.Core.NumberTheory.Arith.Thesis.Mero
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.HasseWeilLSeries
public import TruthMines.Core.NumberTheory.EllipticArithmetic.BSD.ModelInvariance

/-! # Uniqueness and finite order of the actual Hasse–Weil continuation. -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.BSD

open Filter Set Topology Module WeierstrassCurve
open TruthMines.Core.NumberTheory.Arith.Thesis
open TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
open scoped Classical

/-- Every meromorphic continuation `L` of `W.LSeries` satisfies `L 2 ≠ 0`. -/
theorem continuation_eval_two_ne_zero {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} {L : ℂ → ℂ} (hL : HasMeromorphicHasseWeilL W L) :
    L 2 ≠ 0 := by
  have h2 : (3 : ℝ) / 2 < (2 : ℂ).re := by norm_num
  rw [hL.2.2 2 h2]
  exact weierstrassLSeries_ne_zero W h2

/-- Every meromorphic continuation `L` of `W.LSeries` is analytic on `{s : ℂ | 3 / 2 < s.re}`. -/
theorem continuation_analyticAt_of_re_gt {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} {L : ℂ → ℂ} (hL : HasMeromorphicHasseWeilL W L)
    {s : ℂ} (hs : (3 : ℝ) / 2 < s.re) :
    AnalyticAt ℂ L s := by
  have hopen : IsOpen {z : ℂ | (3 : ℝ) / 2 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have heq : L =ᶠ[𝓝 s] W.LSeries := by
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact hL.2.2 z hz
  exact (analyticOnNhd_numberField_LSeries W s hs).congr heq.symm

/-- No meromorphic continuation `L` of `W.LSeries` vanishes identically around any point `s : ℂ`:
`meromorphicOrderAt L s ≠ ⊤` for all `s : ℂ`. -/
theorem continuation_meromorphicOrderAt_ne_top {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} {L : ℂ → ℂ} (hL : HasMeromorphicHasseWeilL W L) (s : ℂ) :
    meromorphicOrderAt L s ≠ ⊤ := by
  have han2 : AnalyticAt ℂ L 2 := continuation_analyticAt_of_re_gt hL (by norm_num)
  have hord2 : meromorphicOrderAt L 2 = ((0 : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff han2.meromorphicAt]
    exact ⟨L, han2, continuation_eval_two_ne_zero hL, by filter_upwards with z; simp⟩
  exact hL.1.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ 2) (mem_univ s) (by simp [hord2])

/-- Any two meromorphic continuations `L₁, L₂` of `W.LSeries` agree on `𝓝[≠] s` for every `s : ℂ`. -/
theorem continuation_eventuallyEq_nhdsNE
    {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} {L₁ L₂ : ℂ → ℂ}
    (hL₁ : HasMeromorphicHasseWeilL W L₁) (hL₂ : HasMeromorphicHasseWeilL W L₂) (s : ℂ) :
    L₁ =ᶠ[𝓝[≠] s] L₂ := by
  have hopen : IsOpen {z : ℂ | (3 : ℝ) / 2 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : L₁ =ᶠ[𝓝[≠] (2 : ℂ)] L₂ := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [hopen.mem_nhds (show (3 : ℝ) / 2 < (2 : ℂ).re by norm_num)] with z hz
    rw [hL₁.2.2 z hz, hL₂.2.2 z hz]
  exact mero_eq hL₁.1.meromorphicOn hL₂.1.meromorphicOn h2 s

theorem continuation_meromorphicOrderAt_one_eq
    {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} {L₁ L₂ : ℂ → ℂ}
    (hL₁ : HasMeromorphicHasseWeilL W L₁) (hL₂ : HasMeromorphicHasseWeilL W L₂) :
    meromorphicOrderAt L₁ 1 = meromorphicOrderAt L₂ 1 :=
  meromorphicOrderAt_congr (continuation_eventuallyEq_nhdsNE hL₁ hL₂ 1)



end TruthMines.Core.NumberTheory.EllipticArithmetic.BSD
