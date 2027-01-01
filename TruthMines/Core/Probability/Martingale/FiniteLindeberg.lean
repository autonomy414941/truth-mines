module

public import TruthMines.Core.Probability.Martingale.CompensatedSquare
import all TruthMines.Core.Probability.Martingale.CompensatedSquare
import all TruthMines.Core.Probability.Martingale.Increments
import all TruthMines.Core.Probability.Martingale.PartitionLimit
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Lindeberg's condition for continuous compensated-square martingales

The proof uses only finite-grid first hits, deterministic conditional
increment variances, and integrability of the terminal square. No
strong maximal inequality, stopping-time calculus, or fourth moment
is assumed.
-/

@[expose] public section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology
noncomputable section

namespace TruthMines.Core.Probability.Martingale

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Filtration ℝ mΩ} {M : ℝ → Ω → ℝ} {v : ℝ → ℝ}

/-- Square integrability follows from the actual compensated martingale. -/
theorem memLp_two_of_compensated (hM : Martingale M F μ)
    (hComp : Martingale (fun t ω ↦ (M t ω)^2-v t) F μ) (t : ℝ) :
    MemLp (M t) 2 μ := by
  apply (memLp_two_iff_integrable_sq (((hM.stronglyMeasurable t).mono (F.le t)).aestronglyMeasurable)).mpr
  convert (hComp.integrable t).add (integrable_const (v t)) using 1
  ext ω
  simp

private def prefixHits (A : ℕ → Set Ω) : ℕ → Set Ω
  | 0 => ∅
  | n+1 => prefixHits A n ∪ A n

omit mΩ in
private theorem prefixHits_mono (A : ℕ → Set Ω) : Monotone (prefixHits A) := by
  apply monotone_nat_of_le_succ
  intro n
  exact subset_union_left

omit mΩ in
private theorem mem_prefixHits {A : ℕ → Set Ω} {n : ℕ} {ω : Ω} :
    ω ∈ prefixHits A n ↔ ∃ i < n, ω ∈ A i := by
  induction n with
  | zero => simp [prefixHits]
  | succ n ih =>
    rw [prefixHits, mem_union, ih]
    constructor
    · rintro (⟨i,hi,hw⟩ | hw)
      · exact ⟨i,by omega,hw⟩
      · exact ⟨n,by omega,hw⟩
    · rintro ⟨i,hi,hw⟩
      by_cases h : i < n
      · exact Or.inl ⟨i,h,hw⟩
      · have : i=n := by omega
        exact Or.inr (this ▸ hw)

omit mΩ in
private theorem firstHit_subset (A : ℕ → Set Ω) (n : ℕ) :
    prefixHits A (n+1) \ prefixHits A n ⊆ A n := by
  intro ω h
  exact h.1.resolve_left h.2

omit mΩ in
private theorem prevHit_absent {A : ℕ → Set Ω} {i j : ℕ} {ω : Ω}
    (h : ω ∉ prefixHits A i) (hj : j < i) : ω ∉ A j :=
  fun hA ↦ h (mem_prefixHits.mpr ⟨j,hj,hA⟩)

omit mΩ in
private theorem measurableSet_prefixHits {m : MeasurableSpace Ω} {A : ℕ → Set Ω}
    {n : ℕ} (h : ∀ j < n, MeasurableSet[m] (A j)) : MeasurableSet[m] (prefixHits A n) := by
  induction n with
  | zero => exact MeasurableSet.empty
  | succ n ih =>
    exact (ih (fun j hj ↦ h j (by omega))).union (h n (by omega))

omit [IsProbabilityMeasure μ] in
private theorem sum_firstHit_integrals {A : ℕ → Set Ω} {f : Ω → ℝ}
    (hf : Integrable f μ) (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∫ ω in prefixHits A (i+1) \ prefixHits A i, f ω ∂μ) =
      ∫ ω in prefixHits A n, f ω ∂μ := by
  induction n with
  | zero => simp [prefixHits]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,
      setIntegral_sdiff (measurableSet_prefixHits (fun j _ ↦ hA j))
        hf.integrableOn (prefixHits_mono A (Nat.le_succ n))]
    ring

private theorem setIntegral_increment_sq (hM : Martingale M F μ)
    (h2 : ∀ t, MemLp (M t) 2 μ)
    (hComp : Martingale (fun t ω ↦ (M t ω)^2-v t) F μ)
    {s t : ℝ} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[F s] A) :
    (∫ ω in A, (increment M s t ω)^2 ∂μ) = (v t-v s)*μ.real A := by
  have h := increment_sq_condExp_of_compensated hM h2 hComp hst
  have hI : Integrable (fun ω ↦ (increment M s t ω)^2) μ := real_sq_integrable (increment_memLp h2 s t)
  rw [← setIntegral_condExp (F.le s) hI hA]
  rw [setIntegral_congr_ae (F.le s A hA) (h.mono fun _ he _ ↦ he)]
  simp [mul_comm]

/-- A native compensated-square martingale has a nondecreasing
deterministic clock, hence nonnegative increment variance. -/
theorem increment_clock_nonneg (hM : Martingale M F μ)
    (hComp : Martingale (fun t ω ↦ (M t ω)^2-v t) F μ)
    {s t : ℝ} (hst : s ≤ t) : 0 ≤ v t-v s := by
  have h := setIntegral_increment_sq hM (memLp_two_of_compensated hM hComp) hComp hst (A := univ) MeasurableSet.univ
  simpa using (integral_nonneg (μ := μ.restrict univ) (fun ω ↦ sq_nonneg (increment M s t ω))).trans_eq h

private theorem square_setIntegral_mono (hM : Martingale M F μ)
    (h2 : ∀ t, MemLp (M t) 2 μ)
    (hComp : Martingale (fun t ω ↦ (M t ω)^2-v t) F μ)
    {s t : ℝ} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[F s] A) :
    (∫ ω in A, (M s ω)^2 ∂μ) ≤ ∫ ω in A, (M t ω)^2 ∂μ := by
  have hc := hComp.setIntegral_eq hst hA
  change (∫ ω in A, M s ω^2-v s ∂μ) = ∫ ω in A, M t ω^2-v t ∂μ at hc
  rw [integral_sub (real_sq_integrable (h2 s)).integrableOn (integrable_const _).integrableOn,
    integral_sub (real_sq_integrable (h2 t)).integrableOn (integrable_const _).integrableOn] at hc
  simp only [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ] at hc
  have h := mul_nonneg (increment_clock_nonneg hM hComp hst) (show 0 ≤ μ.real A from ENNReal.toReal_nonneg)
  simp only [measureReal_def] at h
  linarith only [hc,h,show (v t-v s)*(μ A).toReal=(μ A).toReal*v t-(μ A).toReal*v s by ring]

/-- Actual large-increment second moments on a uniform mesh. -/
def gridLindeberg (M : ℝ → Ω → ℝ) (μ : Measure Ω) (s t δ : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n+1),
    ∫ ω in {ω | δ < |increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω|},
      (increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω)^2 ∂μ

private theorem gridLargeEvent_tendsto_zero (hM : Martingale M F μ)
    {a b s t δ : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (hδ : 0 < δ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun r ↦ M r ω) (Icc a b)) :
    Tendsto (fun n : ℕ ↦ μ.real (prefixHits (fun i ↦
      {ω | δ < |increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω|}) (n+1))) atTop (𝓝 0) := by
  let C (n : ℕ) := prefixHits (fun i ↦
      {ω | δ < |increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω|}) (n+1)
  have hC (n : ℕ) : MeasurableSet (C n) := by
    apply measurableSet_prefixHits
    intro i _
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (((hM.stronglyMeasurable _).mono (F.le _)).measurable.sub
        ((hM.stronglyMeasurable _).mono (F.le _)).measurable))
  let f (n : ℕ) : Ω → ℝ := (C n).indicator (fun _ ↦ 1)
  have hm (n : ℕ) : Measurable (f n) := measurable_const.indicator (hC n)
  have hh := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ ↦ (0:ℝ))
    (fun _ ↦ (1:ℝ)) (fun n ↦ (hm n).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · simpa only [f, C, integral_indicator (hC _), integral_const, smul_eq_mul, mul_one, integral_zero, mul_zero, measureReal_def, Measure.restrict_apply_univ] using hh
  · intro n
    exact Eventually.of_forall fun ω ↦ by by_cases h : ω ∈ C n <;> simp [f,h]
  · filter_upwards [hcont] with ω hc
    have hev := (maxGridIncrement_tendsto_zero hs ht hst hc).eventually (eventually_lt_nhds hδ)
    apply tendsto_const_nhds.congr'
    filter_upwards [hev] with n hn
    have hnC : ω ∉ C n := by
      intro h
      obtain ⟨i,hi,hω⟩ := mem_prefixHits.mp h
      exact (not_lt_of_ge (le_maxGridIncrement M s t n i ω hi |>.trans hn.le)) hω
    simp [f,hnC]


private theorem gridLindeberg_bound (hM : Martingale M F μ)
    (h2 : ∀ t, MemLp (M t) 2 μ)
    (hComp : Martingale (fun t ω ↦ (M t ω)^2-v t) F μ)
    {s t δ K : ℝ} (hst : s ≤ t) (hK : 0 < K) (n : ℕ) :
    gridLindeberg M μ s t δ n ≤
      (v t-v s+4*K^2)*μ.real (prefixHits (fun i ↦
        {ω | δ < |increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω|}) (n+1)) +
      (v t-v s+4*K)*(∫ ω, (M t ω)^2 ∂μ)/K^2 +
      4*(∫ ω in {ω | K < (M t ω)^2}, (M t ω)^2 ∂μ) := by
  classical
  let N := n+1
  let g := uniformGrid s t n
  let D (i : ℕ) := increment M (g i) (g (i+1))
  let A (i : ℕ) := {ω | δ < |D i ω|}
  let J (i : ℕ) := {ω | K < |M (g i) ω|}
  let C := prefixHits A
  let B := prefixHits J
  let d (i : ℕ) := v (g (i+1))-v (g i)
  let T := {ω | K < (M t ω)^2}
  let E := ∫ ω, (M t ω)^2 ∂μ
  have hg : Monotone g := fun _ _ hi ↦ uniformGrid_monotone hst n hi
  have hgN : g N = t := uniformGrid_end s t n
  have hD (i : ℕ) : Integrable (fun ω ↦ (D i ω)^2) μ := real_sq_integrable (increment_memLp h2 _ _)
  have hT : MeasurableSet T := measurableSet_lt measurable_const
    (((hM.stronglyMeasurable t).mono (F.le t)).measurable.pow_const 2)
  have hJ (i : ℕ) : MeasurableSet[F (g i)] (J i) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hM.stronglyMeasurable (g i)).measurable)
  have hA (i : ℕ) : MeasurableSet[F (g (i+1))] (A i) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((hM.stronglyMeasurable (g (i+1))).measurable.sub
        ((hM.stronglyMeasurable (g i)).mono (F.mono (hg (Nat.le_succ i)))).measurable))
  have hBg (i : ℕ) : MeasurableSet[F (g i)] (B (i+1)) := by
    apply measurableSet_prefixHits
    intro j hj
    exact F.mono (hg (by omega : j ≤ i)) _ (hJ j)
  have hCg (i : ℕ) : MeasurableSet[F (g i)] (C i) := by
    apply measurableSet_prefixHits
    intro j hj
    exact F.mono (hg (by omega : j+1 ≤ i)) _ (hA j)
  have hBm (i : ℕ) : MeasurableSet (B i) :=
    measurableSet_prefixHits (fun j _ ↦ F.le (g j) _ (hJ j))
  have hCm (i : ℕ) : MeasurableSet (C i) := F.le (g i) _ (hCg i)
  have hAm (i : ℕ) : MeasurableSet (A i) := F.le (g (i+1)) _ (hA i)
  have hJm (i : ℕ) : MeasurableSet (J i) := F.le (g i) _ (hJ i)
  have hd (i : ℕ) : 0 ≤ d i := increment_clock_nonneg hM hComp (hg (Nat.le_succ i))
  have hdSum : (∑ i ∈ Finset.range N, d i) = v t-v s := by
    simp only [d, g, sum_clock_diff, N, uniformGrid_end]
  have hIt := real_sq_integrable (h2 t)
  have hEn : 0 ≤ E := integral_nonneg fun _ ↦ sq_nonneg _
  have hEevent (j : ℕ) (hj : j ≤ N) :
      (∫ ω in B (j+1) \ B j, (M (g j) ω)^2 ∂μ) ≤
        ∫ ω in B (j+1) \ B j, (M t ω)^2 ∂μ := by
    have hOld : MeasurableSet[F (g j)] (B j) := by
      apply measurableSet_prefixHits
      intro k hk
      exact F.mono (hg hk.le) _ (hJ k)
    exact square_setIntegral_mono hM h2 hComp ((hg hj).trans_eq hgN) ((hBg j).diff hOld)
  have hExit : K^2*μ.real (B (N+1)) ≤ ∫ ω in B (N+1), (M t ω)^2 ∂μ := by
    have hh (j : ℕ) (hj : j ∈ Finset.range (N+1)) :
        (∫ _ in B (j+1) \ B j, K^2 ∂μ) ≤
          ∫ ω in B (j+1) \ B j, (M t ω)^2 ∂μ := by
      refine (setIntegral_mono_on (integrable_const _).integrableOn
        (real_sq_integrable (h2 (g j))).integrableOn ((hBm _).diff (hBm _)) ?_).trans
        (hEevent j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      intro ω hω
      have hh : K < |M (g j) ω| := firstHit_subset J j hω
      rw [← sq_abs (M (g j) ω)]
      exact pow_le_pow_left₀ hK.le hh.le 2
    have hsums := Finset.sum_le_sum hh
    rw [sum_firstHit_integrals (integrable_const _) hJm,
      sum_firstHit_integrals hIt hJm] at hsums
    simpa [integral_const, measureReal_def, Measure.restrict_apply_univ, mul_comm] using hsums
  have hExitProb : μ.real (B (N+1)) ≤ E/K^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hK)).mpr
    rw [mul_comm]
    exact hExit.trans (setIntegral_le_integral hIt (Eventually.of_forall fun _ ↦ sq_nonneg _))
  have hExitSum :
      (∑ i ∈ Finset.range N, ∫ ω in B (i+2) \ B (i+1), (M (g (i+1)) ω)^2 ∂μ) ≤
        ∫ ω in B (N+1), (M t ω)^2 ∂μ := by
    refine (Finset.sum_le_sum fun i hi ↦ hEevent (i+1) (Finset.mem_range.mp hi)).trans ?_
    have h := sum_firstHit_integrals hIt hJm (N+1)
    rw [Finset.sum_range_succ'] at h
    have hn : 0 ≤ ∫ ω in B 1 \ B 0, (M t ω)^2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    linarith only [h,hn]
  have hterm :
      (∫ ω in B (N+1), (M t ω)^2 ∂μ) ≤
        (∫ ω in T, (M t ω)^2 ∂μ)+K*μ.real (B (N+1)) := by
    have h := integral_mono (hIt.indicator (hBm (N+1)))
      ((hIt.indicator hT).add ((integrable_const K).indicator (hBm (N+1)))) (fun ω ↦ ?_)
    · simp only [Pi.add_apply] at h
      rw [integral_indicator (hBm (N+1)), integral_add (hIt.indicator hT) ((integrable_const K).indicator (hBm (N+1))),
        integral_indicator hT, integral_indicator (hBm (N+1))] at h
      simpa [integral_const, measureReal_def, Measure.restrict_apply_univ, mul_comm] using h
    · change (B (N+1)).indicator (fun x ↦ (M t x)^2) ω ≤
        T.indicator (fun x ↦ (M t x)^2) ω + (B (N+1)).indicator (fun _ ↦ K) ω
      by_cases hB : ω ∈ B (N+1)
      · by_cases hT' : ω ∈ T
        · rw [indicator_of_mem hB, indicator_of_mem hT', indicator_of_mem hB]
          linarith
        · rw [indicator_of_mem hB, indicator_of_notMem hT', indicator_of_mem hB, zero_add]
          exact le_of_not_gt hT'
      · by_cases hT' : ω ∈ T
        · rw [indicator_of_notMem hB, indicator_of_mem hT', indicator_of_notMem hB, add_zero]
          positivity
        · rw [indicator_of_notMem hB, indicator_of_notMem hT', indicator_of_notMem hB, add_zero]
  have hper (i : ℕ) (hi : i ∈ Finset.range N) :
      (∫ ω in A i, (D i ω)^2 ∂μ) ≤
        d i*μ.real (C N)+d i*μ.real (B (N+1)) +
        4*(∫ ω in B (i+2) \ B (i+1), (M (g (i+1)) ω)^2 ∂μ) +
        (∫ _ in C (i+1) \ C i, 4*K^2 ∂μ) := by
    let f := fun ω ↦ (D i ω)^2
    let q := fun ω ↦ 4*(M (g (i+1)) ω)^2
    have hq : Integrable q μ := (real_sq_integrable (h2 (g (i+1)))).const_mul 4
    have h1 : Integrable ((C i).indicator f) μ := (hD i).indicator (hCm _)
    have h2' : Integrable ((B (i+1)).indicator f) μ := (hD i).indicator (hBm _)
    have h3 : Integrable ((B (i+2) \ B (i+1)).indicator q) μ := hq.indicator ((hBm _).diff (hBm _))
    have h4 : Integrable ((C (i+1) \ C i).indicator (fun _ ↦ 4*K^2)) μ :=
      (integrable_const _).indicator ((hCm _).diff (hCm _))
    have hn1 (ω : Ω) : 0 ≤ (C i).indicator f ω := by exact indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
    have hn2 (ω : Ω) : 0 ≤ (B (i+1)).indicator f ω := by exact indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
    have hn3 (ω : Ω) : 0 ≤ (B (i+2) \ B (i+1)).indicator q ω := by exact indicator_nonneg (fun _ _ ↦ by dsimp [q]; positivity) _
    have hn4 (ω : Ω) : 0 ≤ (C (i+1) \ C i).indicator (fun _ ↦ 4*K^2) ω := by exact indicator_nonneg (fun _ _ ↦ by positivity) _
    have hpoint (ω : Ω) : (A i).indicator f ω ≤
        (C i).indicator f ω + (B (i+1)).indicator f ω +
        (B (i+2) \ B (i+1)).indicator q ω +
        (C (i+1) \ C i).indicator (fun _ ↦ 4*K^2) ω := by
      by_cases ha : ω ∈ A i
      · rw [indicator_of_mem ha]
        by_cases hc : ω ∈ C i
        · have he : (C i).indicator f ω = f ω := indicator_of_mem hc _
          linarith [hn2 ω,hn3 ω,hn4 ω]
        · by_cases hb : ω ∈ B (i+1)
          · have he : (B (i+1)).indicator f ω = f ω := indicator_of_mem hb _
            linarith [hn1 ω,hn3 ω,hn4 ω]
          · have hp : |M (g i) ω| ≤ K := le_of_not_gt (prevHit_absent hb (by omega : i < i+1))
            by_cases hnext : ω ∈ B (i+2)
            · have he : (B (i+2) \ B (i+1)).indicator q ω = q ω := indicator_of_mem (show ω ∈ B (i+2) \ B (i+1) from ⟨hnext,hb⟩) _
              have hJnext : K < |M (g (i+1)) ω| := firstHit_subset J (i+1) (show ω ∈ B (i+2) \ B (i+1) from ⟨hnext,hb⟩)
              have hh : |D i ω| ≤ 2*|M (g (i+1)) ω| :=
                (abs_sub _ _).trans (by linarith)
              have hs := pow_le_pow_left₀ (abs_nonneg (D i ω)) hh 2
              rw [sq_abs] at hs
              dsimp [f,q] at *
              rw [mul_pow, sq_abs] at hs
              linarith [hn1 ω,hn2 ω,hn4 ω]
            · have hp' : |M (g (i+1)) ω| ≤ K :=
                le_of_not_gt (prevHit_absent hnext (by omega : i+1 < i+2))
              have he : (C (i+1) \ C i).indicator (fun _ ↦ 4*K^2) ω = 4*K^2 :=
                indicator_of_mem (show ω ∈ C (i+1) \ C i from ⟨Or.inr ha,hc⟩) _
              have hh : |D i ω| ≤ 2*K := (abs_sub _ _).trans (by linarith)
              have hs := pow_le_pow_left₀ (abs_nonneg (D i ω)) hh 2
              rw [sq_abs, mul_pow] at hs
              dsimp [f] at *
              linarith [hn1 ω,hn2 ω,hn3 ω]
      · rw [indicator_of_notMem ha]
        linarith [hn1 ω,hn2 ω,hn3 ω,hn4 ω]
    have h := integral_mono ((hD i).indicator (hAm i)) (((h1.add h2').add h3).add h4) hpoint
    have hsum1 := integral_add h1 h2'
    have hsum2 := integral_add (h1.add h2') h3
    have hsum3 := integral_add ((h1.add h2').add h3) h4
    simp only [Pi.add_apply] at hsum1 hsum2 hsum3 h
    rw [hsum3, hsum2, hsum1, integral_indicator (hAm i), integral_indicator (hCm _),
      integral_indicator (hBm _), integral_indicator ((hBm _).diff (hBm _)),
      integral_indicator ((hCm _).diff (hCm _))] at h
    dsimp only [f,q] at h
    rw [integral_const_mul] at h
    rw [setIntegral_increment_sq hM h2 hComp (hg (Nat.le_succ i)) (hCg i),
      setIntegral_increment_sq hM h2 hComp (hg (Nat.le_succ i)) (hBg i)] at h
    have hc' : μ.real (C i) ≤ μ.real (C N) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (prefixHits_mono A (Finset.mem_range.mp hi).le))
    have hb' : μ.real (B (i+1)) ≤ μ.real (B (N+1)) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (prefixHits_mono J (Nat.succ_le_succ (Finset.mem_range.mp hi).le)))
    exact h.trans (by dsimp only [d]; gcongr <;> exact hd i)
  have h := Finset.sum_le_sum hper
  change gridLindeberg M μ s t δ n ≤ _ at h
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, hdSum, ← Finset.mul_sum,
    sum_firstHit_integrals (integrable_const _) hAm] at h
  simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul] at h
  have hdV : 0 ≤ v t-v s := increment_clock_nonneg hM hComp hst
  have hfinal := mul_le_mul_of_nonneg_left hExitProb (show 0 ≤ v t-v s+4*K by positivity)
  change gridLindeberg M μ s t δ n ≤ _
  change _ ≤ (v t-v s+4*K^2)*μ.real (C N)+(v t-v s+4*K)*E/K^2+
      4*(∫ ω in T, (M t ω)^2 ∂μ)
  have heq : (v t-v s+4*K)*(E/K^2)=(v t-v s+4*K)*E/K^2 := by ring
  simp only [measureReal_def] at hterm hfinal ⊢
  change _ ≤ (v t-v s+4*K^2)*(μ (C N)).toReal+(v t-v s+4*K)*E/K^2+4*(∫ ω in T, (M t ω)^2 ∂μ)
  change _ ≤ (v t-v s)*(μ (C N)).toReal+(v t-v s)*(μ (B (N+1))).toReal+4*(∑ i ∈ Finset.range N, ∫ ω in B (i+2) \ B (i+1), (M (g (i+1)) ω)^2 ∂μ)+(μ (C N)).toReal*(4*K^2) at h
  nlinarith only [h, hExitSum, hterm, hfinal, heq]


omit [IsProbabilityMeasure μ] in
private theorem terminal_tail_tendsto_zero (hM : Martingale M F μ)
    (h2 : ∀ t, MemLp (M t) 2 μ) (t : ℝ) :
    Tendsto (fun k : ℕ ↦ ∫ ω in {ω | (k:ℝ)+1 < (M t ω)^2}, (M t ω)^2 ∂μ)
      atTop (𝓝 0) := by
  let f := fun ω ↦ (M t ω)^2
  let A (k : ℕ) := {ω | (k:ℝ)+1 < f ω}
  have hf := real_sq_integrable (h2 t)
  have hA (k : ℕ) : MeasurableSet (A k) :=
    measurableSet_lt measurable_const (((hM.stronglyMeasurable t).mono (F.le t)).measurable.pow_const 2)
  have hh := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ ↦ (0:ℝ)) f
    (fun k ↦ (hf.indicator (hA k)).aestronglyMeasurable) hf ?_ ?_
  · simpa only [integral_indicator (hA _), integral_zero, f, A] using hh
  · intro k
    exact Eventually.of_forall fun ω ↦ by
      by_cases ha : ω ∈ A k <;> simp [ha,f,sq_nonneg]
  · exact Eventually.of_forall fun ω ↦ by
      apply (tendsto_const_nhds (x := (0:ℝ))).congr'
      have h : ∀ᶠ k : ℕ in atTop, f ω ≤ (k:ℝ)+1 := by
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (f ω))] with k hk
        linarith
      filter_upwards [h] with k hk
      have hn : ω ∉ A k := fun hω ↦ (not_lt_of_ge hk) hω
      simp [hn]

/-- The genuine Lindeberg condition follows from continuous paths and
the standard compensated-square martingale hypothesis, without an
assumed higher moment, maximum-envelope estimate, or partition limit. -/
theorem gridLindeberg_tendsto_zero (hM : Martingale M F μ)
    (hComp : Martingale (fun t ω ↦ (M t ω)^2-v t) F μ)
    {a b s t δ : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (hδ : 0 < δ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun r ↦ M r ω) (Icc a b)) :
    Tendsto (gridLindeberg M μ s t δ) atTop (𝓝 0) := by
  let E := ∫ ω, (M t ω)^2 ∂μ
  let V := v t-v s
  have h2 := memLp_two_of_compensated hM hComp
  have hV : 0 ≤ V := increment_clock_nonneg hM hComp hst
  have hEn : 0 ≤ E := integral_nonneg fun _ ↦ sq_nonneg _
  let T (k : ℕ) := ∫ ω in {ω | (k:ℝ)+1 < (M t ω)^2}, (M t ω)^2 ∂μ
  have hT : Tendsto T atTop (𝓝 0) := terminal_tail_tendsto_zero hM h2 t
  let r (k : ℕ) := 1/((k:ℝ)+1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htail : Tendsto (fun k ↦ (V+4)*E*r k+4*T k) atTop (𝓝 0) := by
    simpa using (hr.const_mul ((V+4)*E)).add (hT.const_mul 4)
  have hC := gridLargeEvent_tendsto_zero hM hs ht hst hδ hcont
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk⟩ := (htail.eventually (eventually_lt_nhds (show 0<ε/2 by positivity))).exists
  let K := (k:ℝ)+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hK1 : 1 ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsmall : (V+4*K)*E/K^2+4*T k < ε/2 := by
    refine lt_of_le_of_lt (add_le_add ?_ (le_refl (4*T k))) hk
    change (V+4*K)*E/K^2 ≤ (V+4)*E*(1/K)
    apply (div_le_iff₀ (sq_pos_of_pos hK)).mpr
    have heq : (V+4)*E*(1/K)*K^2=(V+4)*E*K := by field_simp
    rw [heq]
    have hh := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hV hK1) hEn
    nlinarith
  have hcn := hC.const_mul (V+4*K^2)
  simp only [mul_zero] at hcn
  filter_upwards [hcn.eventually (eventually_lt_nhds (show 0<ε/2 by positivity))] with n hn
  have hnon : 0 ≤ gridLindeberg M μ s t δ n := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnon]
  have h := gridLindeberg_bound hM h2 hComp (δ := δ) hst hK n
  change gridLindeberg M μ s t δ n ≤ (V+4*K^2)*_+(V+4*K)*E/K^2+4*T k at h
  linarith only [h,hsmall,hn]

end TruthMines.Core.Probability.Martingale
