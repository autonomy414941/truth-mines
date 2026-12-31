module

public import TruthMines.Core.Probability.Martingale.MeanSquare
import all TruthMines.Core.Probability.Martingale.QuadraticVariation
import all TruthMines.Core.Probability.Martingale.PartitionLimit
import all TruthMines.Core.Probability.Martingale.MeanSquare
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Order.Lattice

/-!
# The compensated-square martingale condition

Derive the conditional second moments directly from the standard
compensated-square martingale hypothesis. For continuous paths with a
fourth-integrable path envelope, the maximal increments converge to
zero in fourth moment by dominated convergence.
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

omit [IsProbabilityMeasure μ] in
private theorem maxGridIncrement_measurable (hM : Martingale M F μ) (s t : ℝ) (n : ℕ) :
    Measurable (maxGridIncrement M s t n) := by
  have h (i : ℕ) : Measurable (fun ω ↦
      |increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω|) := by
    apply continuous_abs.measurable.comp
    exact ((hM.stronglyMeasurable _).mono (F.le _)).measurable.sub
      ((hM.stronglyMeasurable _).mono (F.le _)).measurable
  have hh := Finset.measurable_sup' Finset.nonempty_range_add_one
    (fun i _ ↦ h i : ∀ i ∈ Finset.range (n+1), _)
  convert hh using 1
  funext ω
  simp only [maxGridIncrement, Finset.sup'_apply]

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

omit [IsProbabilityMeasure μ] in
private theorem maxGridIncrement_bound_four {a b s t : ℝ} {G : Ω → ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hG : ∀ᵐ ω ∂μ, ∀ r ∈ Icc a b, |M r ω| ≤ |G ω|) (n : ℕ) :
    ∀ᵐ ω ∂μ, (maxGridIncrement M s t n ω)^4 ≤ 16*|G ω|^4 := by
  filter_upwards [hG] with ω hω
  have hb : maxGridIncrement M s t n ω ≤ 2*|G ω| := by
    apply maxGridIncrement_le
    intro i hi
    let g := uniformGrid s t n
    have hgi := uniformGrid_mem_Icc hs ht hst hi.le
    have hgj := uniformGrid_mem_Icc hs ht hst (show i+1 ≤ n+1 by omega)
    change |M (g (i+1)) ω - M (g i) ω| ≤ _
    exact (abs_sub _ _).trans (by linarith [hω (g i) hgi,hω (g (i+1)) hgj])
  calc
    _ ≤ (2*|G ω|)^4 := pow_le_pow_left₀ (maxGridIncrement_nonneg M s t n ω) hb _
    _ = _ := by ring

omit [IsProbabilityMeasure μ] in
private theorem maxGridIncrement_four_integrable (hM : Martingale M F μ)
    {G : Ω → ℝ} (hG4 : MemLp G 4 μ) {a b s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hG : ∀ᵐ ω ∂μ, ∀ r ∈ Icc a b, |M r ω| ≤ |G ω|) (n : ℕ) :
    Integrable (fun ω ↦ (maxGridIncrement M s t n ω)^4) μ := by
  have hi : Integrable (fun ω ↦ |G ω|^4) μ := by
    simpa only [Real.norm_eq_abs] using hG4.integrable_norm_pow (by norm_num : (4:ℕ) ≠ 0)
  refine (hi.const_mul 16).mono' ((maxGridIncrement_measurable hM s t n).pow_const 4).aestronglyMeasurable ?_
  filter_upwards [maxGridIncrement_bound_four hs ht hst hG n] with ω hh
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (maxGridIncrement_nonneg M s t n ω) 4)] using hh

omit [IsProbabilityMeasure μ] in
private theorem maxGridIncrement_four_tendsto_zero (hM : Martingale M F μ)
    {G : Ω → ℝ} (hG4 : MemLp G 4 μ) {a b s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun r ↦ M r ω) (Icc a b))
    (hG : ∀ᵐ ω ∂μ, ∀ r ∈ Icc a b, |M r ω| ≤ |G ω|) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (maxGridIncrement M s t n ω)^4 ∂μ) atTop (𝓝 0) := by
  have hi : Integrable (fun ω ↦ |G ω|^4) μ := by
    simpa only [Real.norm_eq_abs] using hG4.integrable_norm_pow (by norm_num : (4:ℕ) ≠ 0)
  have hh := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ ↦ (0 : ℝ))
    (fun ω ↦ 16*|G ω|^4)
    (fun n ↦ (maxGridIncrement_four_integrable hM hG4 hs ht hst hG n).aestronglyMeasurable)
    (hi.const_mul 16) (fun n ↦ ?_) ?_
  · simpa only [integral_zero] using hh
  · filter_upwards [maxGridIncrement_bound_four hs ht hst hG n] with ω hω
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (maxGridIncrement_nonneg M s t n ω) 4)] using hω
  · filter_upwards [hcont] with ω hc
    simpa only [zero_pow (by norm_num : (4:ℕ) ≠ 0)] using
      (maxGridIncrement_tendsto_zero hs ht hst hc).pow 4

private theorem quadraticVariation_mean (hM : Martingale M F μ)
    (h2 : ∀ t, MemLp (M t) 2 μ)
    (hComp : Martingale (fun t ω ↦ (M t ω)^2-v t) F μ)
    {s t : ℝ} (hst : s ≤ t) (n : ℕ) :
    (∫ ω, uniformQuadraticVariation M s t n ω ∂μ) = v t-v s := by
  have h := setIntegral_uniformQuadraticVariation (A := Set.univ) hM h2 hst MeasurableSet.univ n
  simp only [Measure.restrict_univ] at h
  rw [h, ← integral_condExp (F.le s), integral_congr_ae (increment_sq_condExp_of_compensated hM h2 hComp hst)]
  simp

private theorem square_error_integrable_of_L4 (h4 : ∀ r, MemLp (M r) 4 μ) (s t d : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ (uniformQuadraticVariation M s t n ω - d)^2) μ := by
  have hh : MemLp (fun ω ↦ uniformQuadraticVariation M s t n ω-d) 2 μ :=
    (uniformQuadraticVariation_memLp h4 s t n).sub (memLp_const _)
  exact real_sq_integrable hh

private theorem quadraticVariation_square_mean (hM : Martingale M F μ)
    (h4 : ∀ r, MemLp (M r) 4 μ) (hComp : Martingale (fun t ω ↦ (M t ω)^2-v t) F μ)
    {s t : ℝ} (hst : s ≤ t) (n : ℕ) :
    (∫ ω, (uniformQuadraticVariation M s t n ω)^2 ∂μ) =
      (∫ ω, (uniformQuadraticVariation M s t n ω - (v t-v s))^2 ∂μ) + (v t-v s)^2 := by
  let Q := uniformQuadraticVariation M s t n
  let d := v t-v s
  have h2 (r : ℝ) := (h4 r).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4)
  have hQ := uniformQuadraticVariation_memLp h4 s t n
  have hQi := hQ.integrable (by norm_num)
  have hQ2 := real_sq_integrable hQ
  have hmean := quadraticVariation_mean hM h2 hComp hst n
  have he (ω : Ω) : (Q ω-d)^2 = Q ω^2-2*d*Q ω+d^2 := by ring
  change (∫ ω, Q ω^2 ∂μ) = (∫ ω, (Q ω-d)^2 ∂μ)+d^2
  simp_rw [he]
  have hi : Integrable (fun ω ↦ Q ω^2-2*d*Q ω) μ := hQ2.sub (hQi.const_mul _)
  rw [integral_add hi (integrable_const _), integral_sub hQ2 (hQi.const_mul _), integral_const_mul,
    hmean, integral_const]
  simp [d]
  ring

omit [IsProbabilityMeasure μ] in
private theorem fourth_sum_le_max_error (hM : Martingale M F μ)
    (h4 : ∀ t, MemLp (M t) 4 μ) {a b s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    {G : Ω → ℝ} (hG4 : MemLp G 4 μ)
    (hG : ∀ᵐ ω ∂μ, ∀ r ∈ Icc a b, |M r ω| ≤ |G ω|)
    (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∑ i ∈ Finset.range (n+1), ∫ ω,
        (increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω)^4 ∂μ) ≤
      (∫ ω, (maxGridIncrement M s t n ω)^4 ∂μ)/(2*r) +
        r/2*(∫ ω, (uniformQuadraticVariation M s t n ω)^2 ∂μ) := by
  let K := maxGridIncrement M s t n
  let Q := uniformQuadraticVariation M s t n
  let D (i : ℕ) := increment M (uniformGrid s t n i) (uniformGrid s t n (i+1))
  have hiK := maxGridIncrement_four_integrable hM hG4 hs ht hst hG n
  have hiQ := real_sq_integrable (uniformQuadraticVariation_memLp h4 s t n)
  have hpt (ω : Ω) :
      (∑ i ∈ Finset.range (n+1), (D i ω)^4) ≤ (K ω)^4/(2*r) + r/2*(Q ω)^2 := by
    have hsum : (∑ i ∈ Finset.range (n+1), (D i ω)^4) ≤ K ω^2*Q ω := by
      change _ ≤ K ω^2 * ∑ i ∈ Finset.range (n+1), (D i ω)^2
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have h := le_maxGridIncrement M s t n i ω (Finset.mem_range.mp hi)
      have hsq : (D i ω)^2 ≤ (K ω)^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h _
      nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg (D i ω))]
    refine hsum.trans ?_
    have hh : (K ω)^2*Q ω ≤ ((K ω)^4 + r^2*(Q ω)^2)/(2*r) := by
      apply (le_div_iff₀ (by positivity : 0 < 2*r)).mpr
      nlinarith [sq_nonneg (K ω^2-r*Q ω)]
    convert hh using 1
    field_simp [hr.ne']
  have hiD (i : ℕ) : Integrable (fun ω ↦ (D i ω)^4) μ := increment_fourth_integrable h4 _ _
  have h := integral_mono (integrable_finsetSum _ fun i _ ↦ hiD i)
    ((hiK.div_const _).add (hiQ.const_mul (r/2))) hpt
  simp only [Pi.add_apply] at h
  rw [integral_finsetSum _ (fun i _ ↦ hiD i),
    integral_add (hiK.div_const _) (hiQ.const_mul _), integral_const_mul] at h
  simpa only [integral_div] using h

/-- Standard compensated-square martingale condition plus continuous
paths and a fourth-integrable path envelope imply actual mean-square
deterministic quadratic variation on every subinterval. The proof
controls maximal increments by dominated convergence and uses the
centered-square identity; no stochastic integral is assumed. -/
theorem meanSquareQV_of_compensated (hM : Martingale M F μ)
    (h4 : ∀ t, MemLp (M t) 4 μ)
    (hComp : Martingale (fun t ω ↦ (M t ω)^2-v t) F μ)
    {a b : ℝ} (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun r ↦ M r ω) (Icc a b))
    {G : Ω → ℝ} (hG4 : MemLp G 4 μ)
    (hG : ∀ᵐ ω ∂μ, ∀ r ∈ Icc a b, |M r ω| ≤ |G ω|) :
    HasMeanSquareDeterministicQV M μ v a b := by
  intro s t hs ht hst
  refine ⟨fun n ↦ square_error_integrable_of_L4 h4 s t (v t-v s) n, ?_⟩
  let d := v t-v s
  let Q (n : ℕ) := uniformQuadraticVariation M s t n
  let V (n : ℕ) := ∫ ω, (Q n ω-d)^2 ∂μ
  let A4 (n : ℕ) := ∫ ω, (maxGridIncrement M s t n ω)^4 ∂μ
  let F4 (n : ℕ) := ∑ i ∈ Finset.range (n+1), ∫ ω,
    (increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω)^4 ∂μ
  have h2 (r : ℝ) := (h4 r).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4)
  have hA4 : Tendsto A4 atTop (𝓝 0) := maxGridIncrement_four_tendsto_zero hM hG4 hs ht hst hcont hG
  have hV (n : ℕ) : V n ≤ F4 n := by
    have h := fourth_sum_eq_variation_error_add_clock_of_condExp hM h4
      (a := a) (b := b) (fun x y _ _ hxy ↦ increment_sq_condExp_of_compensated hM h2 hComp hxy)
      hs ht hst n
    change F4 n = V n + _ at h
    linarith only [h, Finset.sum_nonneg (fun i (_ : i ∈ Finset.range (n+1)) ↦
      sq_nonneg (v (uniformGrid s t n (i+1))-v (uniformGrid s t n i)))]
  have hFnonneg (n : ℕ) : 0 ≤ F4 n :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity
  have hFbound (n : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
      F4 n ≤ A4 n/r + r*d^2 := by
    have h := fourth_sum_le_max_error hM h4 hs ht hst hG4 hG n hr
    rw [quadraticVariation_square_mean hM h4 hComp hst n] at h
    change F4 n ≤ A4 n/(2*r) + r/2*(V n+d^2) at h
    have h' := h.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (add_le_add (hV n) (le_refl _)) (by positivity)))
    rw [show A4 n/(2*r) = (A4 n/r)/2 by ring] at h'
    have hprod := mul_le_mul_of_nonneg_right hr1 (hFnonneg n)
    nlinarith
  have hFlim : Tendsto F4 atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let r := min 1 (ε/(2*(d^2+1)))
    have hr : 0 < r := lt_min (by norm_num) (by positivity)
    have hr1 : r ≤ 1 := min_le_left _ _
    have hrsmall : r*d^2 < ε/2 := by
      have he := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (ε/(2*(d^2+1)))) (sq_nonneg d)
      refine he.trans_lt ?_
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity : 0 < 2*(d^2+1))).mpr
      nlinarith
    filter_upwards [hA4.eventually (eventually_lt_nhds (show 0 < r*ε/2 by positivity))] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hFnonneg n)]
    have hAn : A4 n/r < ε/2 := (div_lt_iff₀ hr).mpr (by linarith only [hn, show ε/2*r=r*ε/2 by ring])
    linarith only [hFbound n hr hr1, hrsmall, hAn]
  change Tendsto V atTop (𝓝 0)
  exact squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) hV hFlim

/-- Lévy's deterministic-clock conclusion under the standard
compensated-square martingale condition, in the continuous regular
class with a fourth-integrable path envelope. The partition convergence
is a proved consequence, not a hypothesis of this theorem. -/
theorem levy_of_compensated_square (hM : Martingale M F μ)
    (h4 : ∀ t, MemLp (M t) 4 μ)
    (hComp : Martingale (fun t ω ↦ (M t ω)^2-v t) F μ)
    {a b : ℝ} (hclock : ContinuousOn v (Icc a b))
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun r ↦ M r ω) (Icc a b))
    {G : Ω → ℝ} (hG4 : MemLp G 4 μ)
    (hG : ∀ᵐ ω ∂μ, ∀ r ∈ Icc a b, |M r ω| ≤ |G ω|)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    (∀ A, MeasurableSet[F s] A →
      Measure.map (increment M s t) (μ.restrict A) =
        μ A • gaussianReal 0 ((v t-v s).toNNReal)) ∧
    Indep (F s) (MeasurableSpace.comap (increment M s t) (borel ℝ)) μ :=
  levy_deterministic_clock hM h4 hclock (meanSquareQV_of_compensated hM h4 hComp hcont hG4 hG) hs ht hst

end TruthMines.Core.Probability.Martingale
