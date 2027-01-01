/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.MandatoryCoverPolynomial
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Uniform and L1 convergence with a fixed mandatory-cover indicator

The gas can change sign. The indicator is retained literally, with no
continuity assumption on it; only the finite functions that it multiplies
vary. The measure is a finite probability measure.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.YangMills4DMassGap.TerminalPrecompactness

open Filter Set Finset MeasureTheory BoundedContinuousFunction
open scoped Topology BoundedContinuousFunction
open TruthMines.Results.YangMills4DMassGap.MandatoryCover
open TruthMines.Core.Probability.StatMech

variable {Ω X P : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [DecidableEq X]

/-- The original signed finite gas times the positive action factor. -/
def terminalDensity (polymers : Finset P) (support : P → Finset X)
    (bad : Ω → Finset X) (A : Ω →ᵇ ℝ) (K : P → Ω →ᵇ ℝ) (x : Ω) : ℝ :=
  Real.exp (-A x) * mandatoryGas polymers support (bad x) (fun p => K p x)

/-- The bounded continuous exponential factor on the actual compact domain. -/
def actionExp (A : Ω →ᵇ ℝ) : Ω →ᵇ ℝ :=
  ofCompactSupport (fun x => Real.exp (-A x))
    (Real.continuous_exp.comp A.continuous.neg) (HasCompactSupport.of_compactSpace _)

@[simp] theorem actionExp_apply (A : Ω →ᵇ ℝ) (x : Ω) :
    actionExp A x = Real.exp (-A x) := rfl

theorem actionExp_tendsto {A : ℕ → Ω →ᵇ ℝ} {Alim : Ω →ᵇ ℝ}
    (hA : Tendsto A atTop (𝓝 Alim)) :
    Tendsto (fun n => actionExp (A n)) atTop (𝓝 (actionExp Alim)) := by
  rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly] at hA ⊢
  let B := ‖Alim‖ + 1
  let S := Metric.closedBall (0 : ℝ) B
  have hf : ∀ x, Alim x ∈ S := by
    intro x
    simp only [S, Metric.mem_closedBall, dist_zero_right]
    exact (norm_coe_le_norm _ _).trans (by dsimp [B]; linarith)
  have hF : ∀ᶠ n in atTop, ∀ x, A n x ∈ S := by
    have h1 := Metric.tendstoUniformly_iff.mp hA 1 one_pos
    filter_upwards [h1] with n hn x
    simp only [S, Metric.mem_closedBall, dist_zero_right]
    have hx := hn x
    rw [dist_eq_norm, norm_sub_rev] at hx
    have hnorm := norm_add_le (A n x - Alim x) (Alim x)
    rw [sub_add_cancel] at hnorm
    exact hnorm.trans (by
      dsimp [B]
      calc _ ≤ 1 + ‖Alim‖ := add_le_add hx.le (norm_coe_le_norm Alim x)
           _ = _ := add_comm _ _)
  have hc : UniformContinuousOn (fun r : ℝ => Real.exp (-r)) S :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
      (Real.continuous_exp.comp continuous_neg).continuousOn
  exact hc.comp_tendstoUniformly_eventually hF hf hA

/-- A fixed independent family gives a continuous bounded product. -/
def weightedFamily (A : Ω →ᵇ ℝ) (K : P → Ω →ᵇ ℝ) (Γ : Finset P) : Ω →ᵇ ℝ :=
  actionExp A * ∏ p ∈ Γ, K p

@[simp] theorem weightedFamily_apply (A : Ω →ᵇ ℝ) (K : P → Ω →ᵇ ℝ)
    (Γ : Finset P) (x : Ω) :
    weightedFamily A K Γ x = Real.exp (-A x) * ∏ p ∈ Γ, K p x := by
  simp [weightedFamily, BoundedContinuousFunction.coe_prod]

open Classical in
/-- Rewrite the actual covered gas as a finite sum of fixed indicators
multiplying continuous bounded factors. -/
theorem terminalDensity_eq_indicator_sum (polymers : Finset P) (support : P → Finset X)
    (bad : Ω → Finset X) (A : Ω →ᵇ ℝ) (K : P → Ω →ᵇ ℝ) (x : Ω) :
    terminalDensity polymers support bad A K x =
      ∑ Γ ∈ polymers.powerset with (supportGraph support).IsIndepSet ((Γ : Finset P) : Set P),
        ({y | bad y ⊆ covered support Γ} : Set Ω).indicator (weightedFamily A K Γ) x := by
  classical
  unfold terminalDensity mandatoryGas
  rw [mul_sum]
  simp only [sum_filter, Set.indicator_apply, Set.mem_ofPred_eq, weightedFamily_apply]
  refine sum_congr rfl fun Γ _ => ?_
  by_cases hI : (supportGraph support).IsIndepSet (Γ : Set P) <;>
    by_cases hB : bad x ⊆ covered support Γ <;> simp [hI,hB]

open Classical in
theorem terminalDensity_eq_indicator_fun (polymers : Finset P) (support : P → Finset X)
    (bad : Ω → Finset X) (A : Ω →ᵇ ℝ) (K : P → Ω →ᵇ ℝ) :
    terminalDensity polymers support bad A K =
      fun x => ∑ Γ ∈ polymers.powerset with
        (supportGraph support).IsIndepSet ((Γ : Finset P) : Set P),
        ({y | bad y ⊆ covered support Γ} : Set Ω).indicator (weightedFamily A K Γ) x :=
  funext (terminalDensity_eq_indicator_sum polymers support bad A K)

omit [TopologicalSpace Ω] [CompactSpace Ω] in
private theorem indicator_uniform {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (S : Set Ω) (h : TendstoUniformly f g atTop) :
    TendstoUniformly (fun n => S.indicator (f n)) (S.indicator g) atTop := by
  classical
  rw [Metric.tendstoUniformly_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn x
  by_cases hx : x ∈ S
  · simpa [Set.indicator_of_mem hx] using hn x
  · simpa [Set.indicator_of_notMem hx] using hε

omit [TopologicalSpace Ω] [CompactSpace Ω] in
private theorem sum_uniform {J : Type*} (s : Finset J)
    {f : J → ℕ → Ω → ℝ} {g : J → Ω → ℝ}
    (h : ∀ j ∈ s, TendstoUniformly (f j) (g j) atTop) :
    TendstoUniformly (fun n x => ∑ j ∈ s, f j n x)
      (fun x => ∑ j ∈ s, g j x) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)).tendstoUniformly_const
  | insert j s hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add
      (ih fun j' hj' => h j' (mem_insert_of_mem hj'))

/-- Uniform convergence without continuity of the bad-region indicator. -/
theorem terminalDensity_uniform (polymers : Finset P) (support : P → Finset X)
    (bad : Ω → Finset X) {A : ℕ → Ω →ᵇ ℝ} {Alim : Ω →ᵇ ℝ}
    {K : ℕ → P → Ω →ᵇ ℝ} {Klim : P → Ω →ᵇ ℝ}
    (hA : Tendsto A atTop (𝓝 Alim)) (hK : ∀ p, Tendsto (fun n => K n p) atTop (𝓝 (Klim p))) :
    TendstoUniformly (fun n => terminalDensity polymers support bad (A n) (K n))
      (terminalDensity polymers support bad Alim Klim) atTop := by
  classical
  simp_rw [terminalDensity_eq_indicator_fun]
  apply sum_uniform
  intro Γ _
  apply indicator_uniform
  rw [← BoundedContinuousFunction.tendsto_iff_tendstoUniformly]
  exact (actionExp_tendsto hA).mul (tendsto_finsetProd Γ fun p _ => hK p)

variable [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Measurability of the fixed covering predicates suffices for
integrability, even for signed activities. -/
theorem terminalDensity_integrable (polymers : Finset P) (support : P → Finset X)
    (bad : Ω → Finset X) (hb : ∀ Γ, MeasurableSet {x | bad x ⊆ covered support Γ})
    (A : Ω →ᵇ ℝ) (K : P → Ω →ᵇ ℝ) :
    Integrable (terminalDensity polymers support bad A K) μ := by
  classical
  simp_rw [terminalDensity_eq_indicator_fun]
  apply integrable_finsetSum
  intro Γ _
  exact ((weightedFamily A K Γ).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).indicator (hb Γ)

omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] in
/-- Uniform convergence of integrable densities on the probability space
is convergence in L1, expressed by the integral of the absolute difference. -/
theorem uniform_integral_abs_tendsto {Q : ℕ → Ω → ℝ} {Qlim : Ω → ℝ}
    (hQ : ∀ n, Integrable (Q n) μ) (hlim0 : Integrable Qlim μ)
    (hu : TendstoUniformly Q Qlim atTop) :
    Tendsto (fun n => ∫ x, |Q n x - Qlim x| ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hu (ε/2) (half_pos hε)] with n hn
  have hi : Integrable (fun x => |Q n x - Qlim x|) μ := ((hQ n).sub hlim0).abs
  have hnon : 0 ≤ ∫ x, |Q n x - Qlim x| ∂μ := integral_nonneg fun _ => abs_nonneg _
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnon]
  have hle : ∫ x, |Q n x - Qlim x| ∂μ ≤ ∫ _ : Ω, ε/2 ∂μ :=
    integral_mono hi (integrable_const _) fun x => by
      exact le_of_lt (by simpa [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using hn x)
  simpa using hle.trans_lt (by simpa using half_lt_self hε)

omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] in
theorem uniform_integral_tendsto {Q : ℕ → Ω → ℝ} {Qlim : Ω → ℝ}
    (hQ : ∀ n, Integrable (Q n) μ) (hlim0 : Integrable Qlim μ)
    (hu : TendstoUniformly Q Qlim atTop) :
    Tendsto (fun n => ∫ x, Q n x ∂μ) atTop (𝓝 (∫ x, Qlim x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hl := uniform_integral_abs_tendsto μ hQ hlim0 hu
  filter_upwards [Metric.tendsto_nhds.mp hl ε hε] with n hn
  rw [dist_eq_norm, ← integral_sub (hQ n) hlim0, Real.norm_eq_abs]
  apply lt_of_le_of_lt (abs_integral_le_integral_abs)
  simpa [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg
      (integral_nonneg (fun x => abs_nonneg (Q n x-Qlim x)))] using hn

omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ] in
/-- The a.e. nonnegativity of the actual positive pushforward is
preserved by uniform convergence. It is not inferred from the activity
bounds. -/
theorem uniform_nonneg_ae {Q : ℕ → Ω → ℝ} {Qlim : Ω → ℝ}
    (hQ : ∀ n, ∀ᵐ x ∂μ, 0 ≤ Q n x)
    (hu : TendstoUniformly Q Qlim atTop) :
    ∀ᵐ x ∂μ, 0 ≤ Qlim x := by
  filter_upwards [ae_all_iff.2 hQ] with x hx
  exact ge_of_tendsto' (hu.tendsto_at x) hx

end TruthMines.Results.YangMills4DMassGap.TerminalPrecompactness
