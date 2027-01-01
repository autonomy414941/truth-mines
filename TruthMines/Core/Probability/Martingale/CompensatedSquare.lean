module

public import TruthMines.Core.Probability.Martingale.PartitionLimit
import all TruthMines.Core.Probability.Martingale.Increments
import all TruthMines.Core.Probability.Martingale.PartitionLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Order.Lattice

/-!
# The compensated-square martingale condition

Derive conditional second moments from the native compensating
martingale and control maximal grid increments on continuous paths.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

namespace TruthMines.Core.Probability.Martingale

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Filtration ℝ mΩ} {M : ℝ → Ω → ℝ} {v : ℝ → ℝ}

/-- The textbook compensated-square martingale hypothesis gives the
conditional increment variance directly, without partition convergence. -/
theorem increment_sq_condExp_of_compensated (hM : Martingale M F μ)
    (h2 : ∀ t, MemLp (M t) 2 μ)
    (hComp : Martingale (fun t ω ↦ (M t ω)^2-v t) F μ)
    {s t : ℝ} (hst : s ≤ t) :
    μ[(fun ω ↦ (increment M s t ω)^2) | F s] =ᵐ[μ] (fun _ ↦ v t-v s) := by
  symm
  have hD2 := increment_memLp h2 s t
  have hsi := real_sq_integrable (h2 s)
  have hti := real_sq_integrable (h2 t)
  have hDi := real_sq_integrable hD2
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) hDi
  · intro A _ _
    exact (integrable_const _).integrableOn
  · intro A hA _
    have hp := (h2 s).integrable_mul hD2
    have hcross := setIntegral_mul_increment_zero hM hst (hM.stronglyMeasurable s) hp hA
    have he (ω : Ω) : M t ω^2 =
        (M s ω^2 + (increment M s t ω)^2)+2*(M s ω*increment M s t ω) := by
      unfold increment; ring
    have hsum : Integrable (fun ω ↦ M s ω^2 + (increment M s t ω)^2) μ := hsi.add hDi
    have hcrossI : Integrable (fun ω ↦ 2*(M s ω*increment M s t ω)) μ := hp.const_mul _
    have heq : ∫ ω in A, M t ω^2 ∂μ =
        (∫ ω in A, M s ω^2 ∂μ) + ∫ ω in A, (increment M s t ω)^2 ∂μ := by
      simp_rw [he]
      rw [integral_add hsum.integrableOn hcrossI.integrableOn, integral_add hsi.integrableOn hDi.integrableOn,
        integral_const_mul, hcross, mul_zero, add_zero]
    have hc := hComp.setIntegral_eq hst hA
    change (∫ ω in A, M s ω^2-v s ∂μ) = ∫ ω in A, M t ω^2-v t ∂μ at hc
    rw [integral_sub hsi.integrableOn (integrable_const _).integrableOn,
      integral_sub hti.integrableOn (integrable_const _).integrableOn, heq] at hc
    simp only [integral_const, smul_eq_mul] at hc ⊢
    linarith only [hc, show μ.real A*(v t-v s) = μ.real A*v t-μ.real A*v s by ring]
  · exact stronglyMeasurable_const.aestronglyMeasurable

private def maxGridIncrement (M : ℝ → Ω → ℝ) (s t : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (n+1)).sup' Finset.nonempty_range_add_one fun i ↦
    |increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω|

omit mΩ in
private theorem maxGridIncrement_nonneg (M : ℝ → Ω → ℝ) (s t : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ maxGridIncrement M s t n ω := by
  refine (abs_nonneg (increment M (uniformGrid s t n 0) (uniformGrid s t n 1) ω)).trans ?_
  unfold maxGridIncrement
  exact Finset.le_sup' (fun i : ℕ ↦ |increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω|)
    (show 0 ∈ Finset.range (n+1) by simp)

omit mΩ in
private theorem maxGridIncrement_le (M : ℝ → Ω → ℝ) (s t : ℝ) (n : ℕ) (ω : Ω)
    (k : ℝ) (h : ∀ i < n+1, |increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω| ≤ k) :
    maxGridIncrement M s t n ω ≤ k := by
  unfold maxGridIncrement
  apply Finset.sup'_le
  intro i hi
  exact h i (Finset.mem_range.mp hi)

omit mΩ in
private theorem le_maxGridIncrement (M : ℝ → Ω → ℝ) (s t : ℝ) (n i : ℕ) (ω : Ω)
    (hi : i < n+1) :
    |increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω| ≤ maxGridIncrement M s t n ω := by
  unfold maxGridIncrement
  exact Finset.le_sup' (fun k : ℕ ↦ |increment M (uniformGrid s t n k) (uniformGrid s t n (k+1)) ω|) (Finset.mem_range.mpr hi)

omit mΩ in
private theorem maxGridIncrement_tendsto_zero {a b s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) {ω : Ω}
    (hcont : ContinuousOn (fun r ↦ M r ω) (Icc a b)) :
    Tendsto (fun n ↦ maxGridIncrement M s t n ω) atTop (𝓝 0) := by
  have hUC := isCompact_Icc.uniformContinuousOn_of_continuous hcont
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hδprop⟩ := Metric.uniformContinuousOn_iff.mp hUC (ε/2) (by positivity)
  have hi : Tendsto (fun n : ℕ ↦ 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hmesh : Tendsto (fun n : ℕ ↦ (t-s)/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using hi.const_mul (t-s)
  filter_upwards [hmesh.eventually (eventually_lt_nhds hδ)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (maxGridIncrement_nonneg M s t n ω)]
  refine (maxGridIncrement_le M s t n ω (ε/2) ?_).trans_lt (by linarith)
  intro i hi
  let g := uniformGrid s t n
  have hgi := uniformGrid_mem_Icc hs ht hst hi.le
  have hgj := uniformGrid_mem_Icc hs ht hst (show i+1 ≤ n+1 by omega)
  have hgd : dist (g (i+1)) (g i) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (uniformGrid_monotone hst n (Nat.le_succ i))), uniformGrid_step]
    exact hn
  have h := hδprop (g (i+1)) hgj (g i) hgi hgd
  exact (show |increment M (g i) (g (i+1)) ω| < ε/2 from h).le

end TruthMines.Core.Probability.Martingale
