module

public import TruthMines.Core.Analysis.FluidKinetic.VelocityAveraging

/-!
# The velocity averaging lemma for local solutions

Let `a(v) · ∇ₓ f = g` on `Ω × V` in the sense of distributions, with `f` and `g` square integrable on
compact subsets of `Ω × V`, and let the weight `ψ ∈ L²(μ)` be nondegenerate with exponent `0 < α < 2`
and vanish outside a ball. Then the average `ρ = ∫ f ψ dμ` is locally in `H^{α/2}`: the product `χ ρ` lies
in `H^{α/2}(X)` for every smooth `χ` with compact support in `Ω`
(`IsWeakTransportOn.memSobolev_velocityAverage`).

The proof multiplies the equation by a cutoff `χ(x) η(v)`, which adds the term `f η (a(v) · ∇ χ)` to the
right-hand side (`IsWeakTransportOn.mul_cutoff`), and applies the global averaging lemma.

## References

* F. Golse, P.-L. Lions, B. Perthame, R. Sentis, *Regularity of the moments of the solution of a
  transport equation*, J. Funct. Anal. 76 (1988), 110–125.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Set Filter TemperedDistribution
open scoped RealInnerProductSpace SchwartzMap ContDiff ENNReal NNReal

namespace TruthMines.Core.Analysis.FluidKinetic

variable {X V : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

variable {μ : Measure V} [IsLocallyFiniteMeasure μ] {a : V → X} {Ω : Set X} {f g : X × V → ℂ}

omit [IsLocallyFiniteMeasure μ] in
/-- A continuous function with compact support in `Ω × V` times a function in `L²_loc(Ω × V)` is square
integrable. -/
private lemma memLp_mul_of_hasCompactSupport
    (hf : ∀ K, IsCompact K → K ⊆ Ω ×ˢ univ → MemLp f 2 ((volume.prod μ).restrict K))
    {c : X × V → ℂ} (hc : Continuous c) (hcc : HasCompactSupport c) (hcΩ : tsupport c ⊆ Ω ×ˢ univ) :
    MemLp (fun p => c p * f p) 2 (volume.prod μ) := by
  obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support hcc
  have hfK := hf _ hcc.isCompact hcΩ
  have h1 : MemLp (fun p => c p * f p) 2 ((volume.prod μ).restrict (tsupport c)) :=
    hfK.of_le_mul (c := B) (hc.aestronglyMeasurable.mul hfK.aestronglyMeasurable)
      (.of_forall fun p => by rw [norm_mul]; gcongr; exact hB p)
  have h2 : (tsupport c).indicator (fun p => c p * f p) = fun p => c p * f p := by
    refine indicator_eq_self.mpr fun p hp => subset_tsupport c ?_
    exact left_ne_zero_of_mul hp
  rw [← h2]
  exact (memLp_indicator_iff_restrict (isClosed_tsupport c).measurableSet.nullMeasurableSet).mpr h1

private lemma integrable_mul_of_hasCompactSupport
    (hf : ∀ K, IsCompact K → K ⊆ Ω ×ˢ univ → MemLp f 2 ((volume.prod μ).restrict K))
    {c : X × V → ℂ} (hc : Continuous c) (hcc : HasCompactSupport c) (hcΩ : tsupport c ⊆ Ω ×ˢ univ) :
    Integrable (fun p => c p * f p) (volume.prod μ) := by
  have : IsFiniteMeasure ((volume.prod μ).restrict (tsupport c)) :=
    ⟨by simpa using hcc.isCompact.measure_lt_top⟩
  have h1 := (memLp_mul_of_hasCompactSupport hf hc hcc hcΩ).restrict (tsupport c)
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport c)
    (h1.integrable one_le_two) fun p hp => ?_
  rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]

/-- **Localization of the transport equation.** If `a(v) · ∇ₓ f = g` on `Ω × V`, then the product of `f`
with a cutoff `χ(x) η(v)` solves the equation on `X × V` with right-hand side
`χ η g + (a(v) · ∇ χ) η f`. -/
theorem IsWeakTransportOn.mul_cutoff (h : IsWeakTransportOn μ a Ω f g) (ha : Continuous a)
    (hf : ∀ K, IsCompact K → K ⊆ Ω ×ˢ univ → MemLp f 2 ((volume.prod μ).restrict K))
    (hg : ∀ K, IsCompact K → K ⊆ Ω ×ˢ univ → MemLp g 2 ((volume.prod μ).restrict K))
    {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω)
    {η : V → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    let c : X × V → ℂ := fun p => (χ p.1 * η p.2 : ℝ)
    let c' : X × V → ℂ := fun p => (fderiv ℝ χ p.1 (a p.2) * η p.2 : ℝ)
    MemLp (fun p => c p * f p) 2 (volume.prod μ) ∧
      MemLp (fun p => c p * g p + c' p * f p) 2 (volume.prod μ) ∧
        IsWeakTransport μ a (fun p => c p * f p) fun p => c p * g p + c' p * f p := by
  intro c c'
  have hK : IsCompact (tsupport χ ×ˢ tsupport η) := hχc.isCompact.prod hηc.isCompact
  have hKΩ : tsupport χ ×ˢ tsupport η ⊆ Ω ×ˢ (univ : Set V) := prod_mono hχΩ (subset_univ _)
  have hcs : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp
    ((hχ.comp contDiff_fst).mul (hη.comp contDiff_snd))
  have hc'c : Continuous c' := by
    have h1 : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
    have h2 := hη.continuous
    fun_prop
  have hsub : tsupport c ⊆ tsupport χ ×ˢ tsupport η := by
    refine closure_minimal (fun p hp => ?_) hK.isClosed
    have : χ p.1 * η p.2 ≠ 0 := by simpa [c] using hp
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul this),
      subset_tsupport _ (right_ne_zero_of_mul this)⟩
  have hsub' : tsupport c' ⊆ tsupport χ ×ˢ tsupport η := by
    refine closure_minimal (fun p hp => ?_) hK.isClosed
    have h0 : fderiv ℝ χ p.1 (a p.2) * η p.2 ≠ 0 := by simpa [c'] using hp
    refine ⟨tsupport_fderiv_subset ℝ (subset_tsupport _ fun h1 => ?_),
      subset_tsupport _ (right_ne_zero_of_mul h0)⟩
    exact left_ne_zero_of_mul h0 (by rw [h1]; rfl)
  have hcc : HasCompactSupport c := hK.of_isClosed_subset (isClosed_tsupport _) hsub
  have hcc' : HasCompactSupport c' := hK.of_isClosed_subset (isClosed_tsupport _) hsub'
  have hm1 := memLp_mul_of_hasCompactSupport hf hcs.continuous hcc (hsub.trans hKΩ)
  have hm2 := (memLp_mul_of_hasCompactSupport hg hcs.continuous hcc (hsub.trans hKΩ)).add
    (memLp_mul_of_hasCompactSupport hf hc'c hcc' (hsub'.trans hKΩ))
  have hloc {F : X × V → ℂ} (hF : MemLp F 2 (volume.prod μ)) (S : Set (X × V)) (hS : IsCompact S) :
      IntegrableOn F S (volume.prod μ) :=
    (hF.locallyIntegrable one_le_two).integrableOn_isCompact hS
  refine ⟨hm1, hm2, fun S hS _ => hloc hm1 S hS, fun S hS _ => hloc hm2 S hS,
    fun Φ hΦ hΦc _ => ?_⟩
  have hDΦ : Continuous fun p : X × V => fderiv ℝ Φ p (a p.2, 0) :=
    (hΦ.continuous_fderiv (by simp)).clm_apply (by fun_prop)
  -- the derivative of the localized test function
  have hD : ∀ p : X × V, fderiv ℝ (fun p => c p * Φ p) p (a p.2, 0) =
      c p * fderiv ℝ Φ p (a p.2, 0) + c' p * Φ p := by
    intro p
    have h1 : HasFDerivAt c (Complex.ofRealCLM.comp
        (χ p.1 • (fderiv ℝ η p.2).comp (ContinuousLinearMap.snd ℝ X V) +
          η p.2 • (fderiv ℝ χ p.1).comp (ContinuousLinearMap.fst ℝ X V))) p := by
      have e1 : HasFDerivAt (fun p : X × V => χ p.1)
          ((fderiv ℝ χ p.1).comp (ContinuousLinearMap.fst ℝ X V)) p :=
        ((hχ.differentiable (by simp)) p.1).hasFDerivAt.comp p hasFDerivAt_fst
      have e2 : HasFDerivAt (fun p : X × V => η p.2)
          ((fderiv ℝ η p.2).comp (ContinuousLinearMap.snd ℝ X V)) p :=
        ((hη.differentiable (by simp)) p.2).hasFDerivAt.comp p hasFDerivAt_snd
      exact Complex.ofRealCLM.hasFDerivAt.comp p (e1.mul e2)
    have h2 := (h1.mul ((hΦ.differentiable (by simp)) p).hasFDerivAt).fderiv
    change fderiv ℝ (c * Φ) p (a p.2, 0) = _
    rw [h2]
    simp [c']
    ring
  have hΨc : HasCompactSupport fun p => c p * Φ p := hcc.mul_right
  have hΨ : tsupport (fun p => c p * Φ p) ⊆ Ω ×ˢ univ :=
    (tsupport_mul_subset_left).trans (hsub.trans hKΩ)
  have key := h.integral_eq _ (hcs.mul hΦ) hΨc hΨ
  have i1 : Integrable (fun p => (c p * fderiv ℝ Φ p (a p.2, 0)) * f p) (volume.prod μ) :=
    integrable_mul_of_hasCompactSupport hf (hcs.continuous.mul hDΦ) hcc.mul_right
      (tsupport_mul_subset_left.trans (hsub.trans hKΩ))
  have i2 : Integrable (fun p => (c' p * Φ p) * f p) (volume.prod μ) :=
    integrable_mul_of_hasCompactSupport hf (hc'c.mul hΦ.continuous) hcc'.mul_right
      (tsupport_mul_subset_left.trans (hsub'.trans hKΩ))
  have i3 : Integrable (fun p => (c p * Φ p) * g p) (volume.prod μ) :=
    integrable_mul_of_hasCompactSupport hg (hcs.continuous.mul hΦ.continuous) hΨc hΨ
  have e1 : ∫ p, f p * fderiv ℝ (fun p => c p * Φ p) p (a p.2, 0) ∂(volume.prod μ) =
      ∫ p, (c p * fderiv ℝ Φ p (a p.2, 0)) * f p ∂(volume.prod μ) +
        ∫ p, (c' p * Φ p) * f p ∂(volume.prod μ) := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [hD]
    ring
  have e2 : ∫ p, (c p * g p + c' p * f p) * Φ p ∂(volume.prod μ) =
      ∫ p, (c p * Φ p) * g p ∂(volume.prod μ) + ∫ p, (c' p * Φ p) * f p ∂(volume.prod μ) := by
    rw [← integral_add i3 i2]
    refine integral_congr_ae (.of_forall fun p => ?_)
    ring
  have e3 : ∫ p, g p * (c p * Φ p) ∂(volume.prod μ) = ∫ p, (c p * Φ p) * g p ∂(volume.prod μ) :=
    integral_congr_ae (.of_forall fun p => mul_comm _ _)
  have e4 : ∫ p, c p * f p * fderiv ℝ Φ p (a p.2, 0) ∂(volume.prod μ) =
      ∫ p, (c p * fderiv ℝ Φ p (a p.2, 0)) * f p ∂(volume.prod μ) :=
    integral_congr_ae (.of_forall fun p => by ring)
  rw [e1, e3] at key
  rw [e4, e2, eq_sub_of_add_eq key]
  ring

/-- **The velocity averaging lemma for local solutions.** If `a(v) · ∇ₓ f = g` on `Ω × V` with `f` and `g`
square integrable on compact subsets of `Ω × V`, and the weight `ψ ∈ L²(μ)` is nondegenerate with exponent
`0 < α < 2` and vanishes outside a ball, then `χ(x) ∫ f(x, v) ψ(v) dμ(v)` lies in `H^{α/2}(X)` for every
smooth `χ` with compact support in `Ω`. -/
theorem IsWeakTransportOn.memSobolev_velocityAverage (h : IsWeakTransportOn μ a Ω f g)
    (ha : Continuous a)
    (hf : ∀ K, IsCompact K → K ⊆ Ω ×ˢ univ → MemLp f 2 ((volume.prod μ).restrict K))
    (hg : ∀ K, IsCompact K → K ⊆ Ω ×ˢ univ → MemLp g 2 ((volume.prod μ).restrict K))
    {ψ : V → ℂ} (hψ : MemLp ψ 2 μ) {R : ℝ≥0} (hR : ∀ v, (R : ℝ) < ‖v‖ → ψ v = 0) {α : ℝ} {C : ℝ≥0}
    (hC : IsNondegenerate μ a ψ α C) (hα0 : 0 < α) (hα2 : α < 2) {χ : X → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω) :
    ∃ hρ : MemLp (fun x => (χ x : ℂ) * velocityAverage μ f ψ x) 2 volume,
      MemSobolev (α / 2) 2 (hρ.toLp _ : 𝓢'(X, ℂ)) := by
  let η : ContDiffBump (0 : V) := ⟨R + 1, R + 2, by positivity, by linarith⟩
  obtain ⟨h1, h2, h3⟩ := h.mul_cutoff ha hf hg hχ hχc hχΩ (η := η) η.contDiff η.hasCompactSupport
  have e : velocityAverage μ (fun p : X × V => ((χ p.1 * η p.2 : ℝ) : ℂ) * f p) ψ =
      fun x => (χ x : ℂ) * velocityAverage μ f ψ x := by
    funext x
    rw [velocityAverage, velocityAverage, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v => ?_)
    by_cases hv : ‖v‖ ≤ R
    · have : η v = 1 := η.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff]
        exact hv.trans (le_add_of_nonneg_right zero_le_one))
      simp only [this, mul_one]
      ring
    · simp [hR v (not_le.mp hv)]
  have key : ∃ hρ : MemLp (velocityAverage μ (fun p : X × V => ((χ p.1 * η p.2 : ℝ) : ℂ) * f p) ψ) 2
      volume, MemSobolev (α / 2) 2 (hρ.toLp _ : 𝓢'(X, ℂ)) :=
    ⟨_, FluidKinetic.memSobolev_velocityAverage ha h1 h2 h3 hψ hC hα0 hα2⟩
  rwa [e] at key

end TruthMines.Core.Analysis.FluidKinetic
