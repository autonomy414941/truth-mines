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

/-- A meromorphic continuation of the actual Hasse–Weil L-series,
before central holomorphy is imposed. -/
def HasMeromorphicHasseWeilContinuation {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ z : ℂ, (3:ℝ)/2 < z.re → L z = W.LSeries z

theorem hasMeromorphicHasseWeilL_iff_continuation {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (L : ℂ → ℂ) :
    HasMeromorphicHasseWeilL W L ↔ HasMeromorphicHasseWeilContinuation W L ∧
      AnalyticAt ℂ L 1 := by
  unfold HasMeromorphicHasseWeilL HasMeromorphicHasseWeilContinuation
  tauto

/-- Agreement with the Hasse–Weil series on its convergence half-plane
implies analyticity there, even if the continuation has a pole at one. -/
theorem analyticAt_of_hasseWeil_agreement
    {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, (3:ℝ)/2 < z.re → f z = W.LSeries z)
    {z : ℂ} (hz : (3:ℝ)/2 < z.re) : AnalyticAt ℂ f z := by
  have hopen : IsOpen {w : ℂ | (3:ℝ)/2 < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have he : f =ᶠ[𝓝 z] W.LSeries := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact hf w hw
  exact (analyticOnNhd_numberField_LSeries W z hz).congr he.symm

/-- A meromorphic continuation of the Hasse–Weil series has finite
order everywhere, before central holomorphy is known. -/
theorem meromorphicOrderAt_ne_top_of_hasseWeil_agreement
    {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} {f : ℂ → ℂ}
    (hmer : Meromorphic f)
    (hf : ∀ z : ℂ, (3:ℝ)/2 < z.re → f z = W.LSeries z)
    (z : ℂ) : meromorphicOrderAt f z ≠ ⊤ := by
  have han : AnalyticAt ℂ f 2 := analyticAt_of_hasseWeil_agreement hf (by norm_num)
  have hne : f 2 ≠ 0 := by
    rw [hf 2 (by norm_num)]
    exact weierstrassLSeries_ne_zero W (by norm_num)
  have hord : meromorphicOrderAt f 2 = ((0:ℤ):WithTop ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff han.meromorphicAt]
    exact ⟨f,han,hne,by filter_upwards with w; simp⟩
  exact hmer.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ 2) (mem_univ z) (by simp [hord])

/-- If the meromorphic central order is nonnegative, normalizing the continuation at
removable singularities then gives the usual BSD continuation. -/
theorem normalizeHasseWeilContinuation
    {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} {f : ℂ → ℂ}
    (hmer : Meromorphic f)
    (hf : ∀ z : ℂ, (3:ℝ)/2 < z.re → f z = W.LSeries z)
    (hord : 0 ≤ meromorphicOrderAt f 1) :
    ∃ g, HasMeromorphicHasseWeilL W g ∧ meromorphicOrderAt g 1 = meromorphicOrderAt f 1 := by
  let g := toMeromorphicNFOn f Set.univ
  have hnf (z : ℂ) : MeromorphicNFAt g z :=
    meromorphicNFOn_toMeromorphicNFOn f _ (Set.mem_univ z)
  have ho : meromorphicOrderAt g 1 = meromorphicOrderAt f 1 :=
    meromorphicOrderAt_toMeromorphicNFOn hmer.meromorphicOn (Set.mem_univ 1)
  refine ⟨g,⟨fun z => (hnf z).meromorphicAt,
    (hnf 1).meromorphicOrderAt_nonneg_iff_analyticAt.mp (ho.symm ▸ hord),?_⟩,ho⟩
  intro z hz
  have hfa := analyticAt_of_hasseWeil_agreement hf hz
  change toMeromorphicNFOn f Set.univ z = W.LSeries z
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hmer.meromorphicOn (Set.mem_univ z),
    toMeromorphicNFAt_eq_self.mpr hfa.meromorphicNFAt]
  exact hf z hz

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
  exact analyticAt_of_hasseWeil_agreement hL.2.2 hs

/-- No meromorphic continuation `L` of `W.LSeries` vanishes identically around any point `s : ℂ`:
`meromorphicOrderAt L s ≠ ⊤` for all `s : ℂ`. -/
theorem continuation_meromorphicOrderAt_ne_top {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} {L : ℂ → ℂ} (hL : HasMeromorphicHasseWeilL W L) (s : ℂ) :
    meromorphicOrderAt L s ≠ ⊤ := by
  exact meromorphicOrderAt_ne_top_of_hasseWeil_agreement hL.1 hL.2.2 s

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
