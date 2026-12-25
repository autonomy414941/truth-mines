module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Compactly supported approximation in Schwartz topology -/

@[expose] public section

set_option autoImplicit false


open Filter Set
open scoped SchwartzMap Topology ContDiff

noncomputable section

/- The Schwartz cutoff argument is retained from the project’s earlier reconstruction work. -/
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.CompactCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def dilationSchwartzCutoff (g : E → ℂ) (hg : HasCompactSupport g)
    (hCg : ContDiff ℝ ∞ g) (f : 𝓢(E, ℂ)) (t : ℝ) : 𝓢(E, ℂ) :=
  if ht : t = 0 then f
  else
    ((hg.comp_smul ht).mul_right (f' := (f : E → ℂ))).toSchwartzMap
      ((hCg.comp (contDiff_const.smul contDiff_id)).mul f.smooth')

theorem dilationSchwartzCutoff_apply (g : E → ℂ) (hg : HasCompactSupport g)
    (hCg : ContDiff ℝ ∞ g) (hg0 : g 0 = 1) (f : 𝓢(E, ℂ)) (t : ℝ) (x : E) :
    dilationSchwartzCutoff g hg hCg f t x = g (t • x) * f x := by
  by_cases ht : t = 0
  · simp [dilationSchwartzCutoff, ht, hg0]
  · simp [dilationSchwartzCutoff, ht, Pi.mul_apply]

theorem compactSupport_dilationSchwartzCutoff (g : E → ℂ) (hg : HasCompactSupport g)
    (hCg : ContDiff ℝ ∞ g) (f : 𝓢(E, ℂ)) {t : ℝ} (ht : t ≠ 0) :
    HasCompactSupport (dilationSchwartzCutoff g hg hCg f t : E → ℂ) := by
  rw [dilationSchwartzCutoff, dite_eq_right ht]
  exact (hg.comp_smul ht).mul_right

private theorem zeroOrder_dilation_sub_le {g : E → ℂ} (hCg : ContDiff ℝ ∞ g)
    {C : ℝ} (hC : ∀ x, ‖iteratedFDeriv ℝ 1 g x‖ ≤ C) (hg0 : g 0 = 1) (t : ℝ) (x : E) :
    ‖g (t • x) - 1‖ ≤ C * ‖t‖ * ‖x‖ := by
  have hd : ∀ x : E, ‖fderiv ℝ g x‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_one] using hC
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
    (fun y _ => (hCg.differentiable (by simp)) y)
    (fun y _ => hd y) (convex_univ : Convex ℝ (univ : Set E)) (mem_univ (0:E)) (mem_univ (t • x))
  simpa only [hg0, sub_zero, norm_smul, mul_assoc] using h

private theorem positiveOrder_dilation_sub_le {g : E → ℂ} (hCg : ContDiff ℝ ∞ g)
    {i : ℕ} (hi : 0 < i) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ C) {t : ℝ} (ht : ‖t‖ ≤ 1) (x : E) :
    ‖iteratedFDeriv ℝ i (fun y => g (t • y) - 1) x‖ ≤ C * ‖t‖ := by
  let L : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E
  have hL : ‖L‖ ≤ ‖t‖ :=
    L.opNorm_le_bound (norm_nonneg _) (fun y => by simp [L, norm_smul])
  have hCL : ContDiff ℝ i (g ∘ L) := (hCg.of_le (by simp)).comp L.contDiff
  change ‖iteratedFDeriv ℝ i ((g ∘ L) - fun _ : E => (1:ℂ)) x‖ ≤ _
  rw [iteratedFDeriv_sub hCL contDiff_const, iteratedFDeriv_const_of_ne hi.ne', sub_zero,
    L.iteratedFDeriv_comp_right hCg x (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ i g (L x)‖ * ∏ _j : Fin i, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ C * ∏ _j : Fin i, ‖t‖ := mul_le_mul (hC _) (Finset.prod_le_prod₀
      (fun _ _ => norm_nonneg _) (fun _ _ => hL)) (by positivity) hC0
    _ = C * ‖t‖^i := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC0
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)

private theorem dilationSchwartzCutoff_seminorm_le (g : E → ℂ) (hg : HasCompactSupport g)
    (hCg : ContDiff ℝ ∞ g) (hg0 : g 0 = 1) (f : 𝓢(E, ℂ)) (k j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {t : ℝ}, ‖t‖ ≤ 1 →
      SchwartzMap.seminorm ℂ k j (dilationSchwartzCutoff g hg hCg f t - f) ≤ M * ‖t‖ := by
  obtain ⟨C, hC0, hC⟩ := hg.exists_bound_iteratedFDeriv hCg (max 1 j)
  let A (i : ℕ) : ℝ := SchwartzMap.seminorm ℂ k (j-i) f +
    SchwartzMap.seminorm ℂ (k+1) (j-i) f
  refine ⟨∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * C * A i, by positivity, ?_⟩
  intro t ht
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (mul_nonneg (by positivity) (norm_nonneg _))
  intro x
  have hEq : ((dilationSchwartzCutoff g hg hCg f t - f : 𝓢(E, ℂ)) : E → ℂ) =
      fun y => (g (t • y) - 1) * f y := by
    funext y
    simp only [sub_apply, dilationSchwartzCutoff_apply g hg hCg hg0, sub_mul, one_mul]
  have hCut : ContDiff ℝ ∞ (fun y : E => g (t • y) - 1) :=
    (hCg.comp (contDiff_const.smul contDiff_id)).sub contDiff_const
  rw [hEq]
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hCut f.smooth' x (by simp)) (by positivity)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hI : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  let D (m : ℕ) : ℝ := ‖iteratedFDeriv ℝ m (f : E → ℂ) x‖
  let H (m : ℕ) : ℝ := ‖iteratedFDeriv ℝ m (fun y : E => g (t • y) - 1) x‖
  have hstep : ‖x‖^k * H i * D (j-i) ≤ C * A i * ‖t‖ := by
    by_cases h0 : i = 0
    · subst i
      have hb : H 0 ≤ C * ‖t‖ * ‖x‖ := by
        simpa only [H, norm_iteratedFDeriv_zero] using zeroOrder_dilation_sub_le hCg
          (hC 1 (le_max_left _ _)) hg0 t x
      calc
        _ ≤ ‖x‖^k * (C * ‖t‖ * ‖x‖) * D (j-0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (norm_nonneg _)
        _ = C * (‖x‖^(k+1) * D (j-0)) * ‖t‖ := by rw [pow_succ]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC0) (norm_nonneg _)
          exact (SchwartzMap.le_seminorm ℂ (k+1) (j-0) f x).trans
            (le_add_of_nonneg_left (apply_nonneg _ _))
    · have hb : H i ≤ C * ‖t‖ :=
        positiveOrder_dilation_sub_le hCg (Nat.pos_of_ne_zero h0) hC0
          (hC i (hI.trans (le_max_right _ _))) ht x
      calc
        _ ≤ ‖x‖^k * (C * ‖t‖) * D (j-i) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (norm_nonneg _)
        _ = C * (‖x‖^k * D (j-i)) * ‖t‖ := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC0) (norm_nonneg _)
          exact (SchwartzMap.le_seminorm ℂ k (j-i) f x).trans
            (le_add_of_nonneg_right (apply_nonneg _ _))
  change ‖x‖^k * ((j.choose i : ℝ) * H i * D (j-i)) ≤ ((j.choose i : ℝ) * C * A i) * ‖t‖
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    (mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (j.choose i)))

/-- Removal of smooth dilated cutoffs in the topology of the full
Schwartz space, not just for L¹-dominated families. -/
theorem dilationSchwartzCutoff_tendsto (g : E → ℂ) (hg : HasCompactSupport g)
    (hCg : ContDiff ℝ ∞ g) (hg0 : g 0 = 1) (f : 𝓢(E, ℂ)) :
    Tendsto (dilationSchwartzCutoff g hg hCg f) (𝓝 0) (𝓝 f) := by
  apply ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ f).2
  rintro ⟨k,j⟩ ε hε
  obtain ⟨M, _, hM⟩ := dilationSchwartzCutoff_seminorm_le g hg hCg hg0 f k j
  have hnorm := continuous_norm.tendsto (0:ℝ)
  have hlim : Tendsto (fun t : ℝ => M * ‖t‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using hnorm.const_mul M
  have hB : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ ≤ 1 :=
    (hnorm.eventually (Iio_mem_nhds (show ‖(0:ℝ)‖ < 1 by simp))).mono (fun _ h => h.le)
  filter_upwards [hB, hlim.eventually (Iio_mem_nhds hε)] with t ht hm
  exact (hM ht).trans_lt hm


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.CompactCutoff

open MeasureTheory Function
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.CompactCutoff

/-- Common compactly supported approximants for the full Schwartz topology.
The original support and pointwise norm envelope are preserved; convergence
at each point is also explicit for dominated-convergence arguments. -/
theorem exists_compactSchwartzApprox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : 𝓢(E,ℂ)) :
    ∃ g : ℝ → 𝓢(E,ℂ), Tendsto g (𝓝 0) (𝓝 f) ∧
      (∀ t, t ≠ 0 → HasCompactSupport (g t : E → ℂ)) ∧
      (∀ t, tsupport (g t : E → ℂ) ⊆ tsupport (f : E → ℂ)) ∧
      (∀ t x, ‖g t x‖ ≤ ‖f x‖) ∧
      ∀ x, Tendsto (fun t => g t x) (𝓝 0) (𝓝 (f x)) := by
  let b : ContDiffBump (0 : E) := ⟨1,2,by norm_num,by norm_num⟩
  let c : E → ℂ := fun x => b x
  have hc : HasCompactSupport c := by
    refine HasCompactSupport.of_support_subset_isCompact b.hasCompactSupport ?_
    intro x hx
    apply subset_closure
    simpa [c,Function.mem_support] using hx
  have hd : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp b.contDiff
  have h0 : c 0 = 1 := by
    simp [c, b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0:ℝ) ≤ 1))]
  let g := dilationSchwartzCutoff c hc hd f
  have hg (t : ℝ) (x : E) : g t x = c (t • x)*f x :=
    dilationSchwartzCutoff_apply c hc hd h0 f t x
  refine ⟨g,dilationSchwartzCutoff_tendsto c hc hd h0 f,
    fun t ht => compactSupport_dilationSchwartzCutoff c hc hd f ht,?_,?_,?_⟩
  · intro t
    have h : (g t : E → ℂ) = fun x => c (t • x)*f x := funext (hg t)
    rw [h]
    exact tsupport_mul_subset_right
  · intro t x
    have hb : ‖c (t • x)‖ ≤ 1 := by
      dsimp only [c]
      rw [Complex.norm_real,Real.norm_of_nonneg b.nonneg]
      exact b.le_one
    rw [hg,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hb
  · intro x
    have htx := (continuous_id.smul continuous_const : Continuous (fun t : ℝ => t • x)).tendsto 0
    change Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 ((0:ℝ) • x)) at htx
    rw [zero_smul] at htx
    have hc0 := (hd.continuous.tendsto (0:E)).comp htx
    rw [h0] at hc0
    have hh := hc0.mul (tendsto_const_nhds (x:=f x))
    simpa only [hg,Function.comp_def,one_mul] using hh

/-- Compactly supported Schwartz cutoffs preserve the support of the
original test; absolute integrability gives the exact integral limit. -/
theorem compact_density_exhaust {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (T : 𝓢(E,ℂ) →L[ℂ] ℂ) (K : E → ℂ) (hK : Measurable K)
    (f : 𝓢(E,ℂ)) (hI : Integrable (fun x => K x*f x) μ)
    (hCompact : ∀ g : 𝓢(E,ℂ), HasCompactSupport (g : E → ℂ) →
      tsupport (g : E → ℂ) ⊆ tsupport (f : E → ℂ) → T g = ∫ x, K x*g x ∂μ) :
    T f = ∫ x, K x*f x ∂μ := by
  obtain ⟨g,hg,hgc,hgs,hgb,hgp⟩ := exists_compactSchwartzApprox f
  let l := 𝓝[≠] (0:ℝ)
  have hl : l ≤ 𝓝 0 := nhdsWithin_le_nhds
  have ht := (T.continuous.tendsto f).comp (hg.mono_left hl)
  have hEq : ∀ᶠ t in l, T (g t) = ∫ x, K x*g t x ∂μ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hCompact (g t) (hgc t ht) (hgs t)
  let F (t : ℝ) (x : E) := K x*g t x
  have hmeas (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    (hK.mul (g t).continuous.measurable).aestronglyMeasurable
  have hNorm (t : ℝ) (x : E) : ‖F t x‖ ≤ ‖K x*f x‖ := by
    dsimp only [F]
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (hgb t x) (norm_nonneg _)
  have hPoint (x : E) : Tendsto (fun t => F t x) l (𝓝 (K x*f x)) :=
    tendsto_const_nhds.mul ((hgp x).mono_left hl)
  have hInt : Tendsto (fun t => ∫ x, F t x ∂μ) l (𝓝 (∫ x, K x*f x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun x => ‖K x*f x‖)
      (Eventually.of_forall hmeas) (Eventually.of_forall fun t => Eventually.of_forall (hNorm t))
      hI.norm (Eventually.of_forall hPoint)
  exact tendsto_nhds_unique ht (hInt.congr' (hEq.mono fun _ h => h.symm))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.CompactCutoff
