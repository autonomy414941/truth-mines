module

public import Mathlib.Analysis.Distribution.Sobolev
public import TruthMines.Core.Analysis.FluidKinetic.VelocityAverage

/-!
# The velocity averaging lemma

Let `f, g ∈ L²(X × V)` with `a(v) · ∇ₓ f = g` in the sense of distributions, and let the weight
`ψ ∈ L²(μ)` satisfy the nondegeneracy condition `∫_{|e · a(v)| ≤ ε} |ψ|² dμ ≤ C ε^α` for all unit
vectors `e` and all `ε > 0`, with `0 < α < 2`. Then the average `ρ(x) = ∫ f(x, v) ψ(v) dμ(v)` lies in
the Sobolev space `H^{α/2}(X)`, although `f` itself need not have any regularity in `x`.

* `lintegral_rpow_mul_fourier_velocityAverage_le`: the homogeneous estimate
  `∫ |ξ|^α |ρ̂|² ≤ C' ‖f‖^{2-α} ‖g‖^α` with an explicit constant `C'`;
* `memSobolev_velocityAverage`: `ρ ∈ H^{α/2}(X)`, in the sense of Mathlib's
  `TemperedDistribution.MemSobolev`.

The proof writes `f = (δ + a(v) · ∇ₓ)⁻¹ (δ f + g)` with one parameter `δ > 0` for all frequencies and
optimizes over `δ` at the end.

## References

* F. Golse, B. Perthame, R. Sentis, *Un résultat de compacité pour les équations de transport et
  application au calcul de la limite de la valeur propre principale d'un opérateur de transport*,
  C. R. Acad. Sci. Paris 301 (1985), 341–344.
* F. Golse, P.-L. Lions, B. Perthame, R. Sentis, *Regularity of the moments of the solution of a
  transport equation*, J. Funct. Anal. 76 (1988), 110–125.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Set Filter Topology TemperedDistribution
open scoped RealInnerProductSpace SchwartzMap FourierTransform ENNReal NNReal

namespace TruthMines.Core.Analysis.FluidKinetic

/-- Optimization in the resolvent parameter. -/
private lemma le_of_forall_resolvent {s c F G α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hF : 0 ≤ F)
    (hG : 0 ≤ G) (h : ∀ δ : ℝ, 0 < δ → s ≤ c * δ ^ (α - 2) * (δ * F + G) ^ 2) :
    s ≤ 4 * c * F ^ (2 - α) * G ^ α := by
  rcases hF.eq_or_lt with rfl | hF
  · rw [Real.zero_rpow (by linarith), mul_zero, zero_mul]
    have hlim : Tendsto (fun δ : ℝ => c * δ ^ (α - 2) * (δ * 0 + G) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun δ : ℝ => δ ^ (α - 2)) atTop (𝓝 0) := by
        have := tendsto_rpow_neg_atTop (show 0 < 2 - α by linarith)
        simpa using this
      simpa using (h1.const_mul c).mul_const (G ^ 2)
    exact ge_of_tendsto hlim ((eventually_gt_atTop 0).mono h)
  rcases hG.eq_or_lt with rfl | hG
  · rw [Real.zero_rpow hα0.ne', mul_zero]
    have hlim : Tendsto (fun δ : ℝ => c * δ ^ α * F ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun δ : ℝ => δ ^ α) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 α (Or.inr hα0.le)).tendsto
        rw [Real.zero_rpow hα0.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      simpa using (h1.const_mul c).mul_const (F ^ 2)
    refine ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun δ hδ => (h δ hδ).trans_eq ?_)
    have hδ' : (0 : ℝ) < δ := hδ
    rw [Real.rpow_sub hδ', Real.rpow_two]
    field_simp
    ring
  · refine (h (G / F) (by positivity)).trans_eq ?_
    rw [Real.div_rpow hG.le hF.le, div_mul_cancel₀ _ hF.ne', Real.rpow_sub hG, Real.rpow_sub hF,
      Real.rpow_sub hF, Real.rpow_two, Real.rpow_two]
    have h1 : 0 < F ^ α := by positivity
    field_simp
    ring

variable {X V : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [IsLocallyFiniteMeasure μ] {a : V → X} {f g : X × V → ℂ} {ψ : V → ℂ}

/-- The homogeneous estimate with the resolvent parameter `δ`, before optimization. -/
theorem lintegral_rpow_mul_fourier_velocityAverage_le_resolvent (ha : Continuous a)
    (hf : MemLp f 2 (volume.prod μ)) (hg : MemLp g 2 (volume.prod μ)) (h : IsWeakTransport μ a f g)
    (hψ : MemLp ψ 2 μ) {α : ℝ} {C : ℝ≥0} (hC : IsNondegenerate μ a ψ α C) (hα0 : 0 < α)
    (hα2 : α < 2) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ α) * ‖𝓕 ((memLp_velocityAverage hf hψ).toLp _) ξ‖ₑ ^ 2 ≤
      eLpNorm (fun p => δ * f p + g p) 2 (volume.prod μ) ^ 2 *
        ENNReal.ofReal (C * averagingConst α * (2 * Real.pi) ^ (-α) * δ ^ (α - 2)) := by
  set ρ : Lp ℂ 2 (volume : Measure X) := (memLp_velocityAverage hf hψ).toLp _ with hρ
  set r : Lp ℂ 2 (volume : Measure X) := 𝓕 ρ with hr
  have hk : MemLp (fun p => δ * f p + g p) 2 (volume.prod μ) := (hf.const_mul (δ : ℂ)).add hg
  set W := resolventWeight μ a ψ δ with hW
  have hWle : ∀ ξ, W ξ ≤ ENNReal.ofReal ((δ ^ 2)⁻¹) * eLpNorm ψ 2 μ ^ 2 := fun ξ =>
    resolventWeight_le hδ hψ.aestronglyMeasurable ξ
  have hbtop : ENNReal.ofReal ((δ ^ 2)⁻¹) * eLpNorm ψ 2 μ ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hψ.ne)
  have hWtop : ∀ ξ, W ξ ≠ ⊤ := fun ξ => ne_top_of_le_ne_top hbtop (hWle ξ)
  let w : X → ℝ := fun ξ => √(W ξ).toReal
  have hw0 : ∀ ξ, 0 ≤ w ξ := fun ξ => Real.sqrt_nonneg _
  have hw2 : ∀ ξ, w ξ ^ 2 = (W ξ).toReal := fun ξ => Real.sq_sqrt ENNReal.toReal_nonneg
  have hWm : AEMeasurable W volume :=
    (aemeasurable_resolvent_integrand ha hδ hψ.aestronglyMeasurable).lintegral_prod_right'
  have hwm : AEStronglyMeasurable w volume :=
    (hWm.ennreal_toReal.sqrt).aestronglyMeasurable
  have hK0 : 0 ≤ C * averagingConst α * (2 * Real.pi) ^ (-α) * δ ^ (α - 2) := by
    have := averagingConst_pos hα2
    positivity
  refine lintegral_rpow_mul_le_of_dual (Lp.memLp r) hwm hw0
    (w₀ := √(ENNReal.ofReal ((δ ^ 2)⁻¹) * eLpNorm ψ 2 μ ^ 2).toReal)
    (fun ξ => Real.sqrt_le_sqrt (ENNReal.toReal_mono hbtop (hWle ξ))) hk.ne hα0 hK0 ?_ ?_
  · intro ξ hξ
    have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have h1 := lintegral_resolventSymbol_le ha.measurable hψ.aestronglyMeasurable hC hα2 hδ hξ
    have hc := averagingConst_pos hα2
    have h2 : (W ξ).toReal ≤
        C * (averagingConst α * δ ^ (α - 2) * (2 * Real.pi * ‖ξ‖) ^ (-α)) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans_eq ?_)
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal]
    rw [hw2]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hn.le, Real.rpow_neg hn.le]
    field_simp
  · intro φ
    have e1 : ∫ ξ, r ξ * φ ξ = ∫ x, velocityAverage μ f ψ x * (𝓕 φ : 𝓢(X, ℂ)) x := by
      have := congrArg (fun T : 𝓢'(X, ℂ) => T φ) (Lp.fourier_toTemperedDistribution_eq ρ)
      simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
        smul_eq_mul] at this
      calc ∫ ξ, r ξ * φ ξ = ∫ ξ, φ ξ * r ξ := by simp only [mul_comm]
        _ = ∫ x, (𝓕 φ : 𝓢(X, ℂ)) x * ρ x := this.symm
        _ = _ := by
          refine integral_congr_ae ?_
          filter_upwards [(memLp_velocityAverage hf hψ).coeFn_toLp] with x hx
          rw [hρ, hx, mul_comm]
    have e2 : (∫⁻ ξ, W ξ * ‖φ ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) = eLpNorm (fun ξ => w ξ • φ ξ) 2 volume := by
      have hm : AEStronglyMeasurable (fun ξ => w ξ • φ ξ) volume :=
        hwm.smul φ.continuous.aestronglyMeasurable
      rw [eLpNorm_two_eq hm]
      congr 1
      refine lintegral_congr fun ξ => ?_
      rw [enorm_smul, mul_pow, Real.enorm_of_nonneg (hw0 ξ), ← ENNReal.ofReal_pow (hw0 ξ), hw2,
        ENNReal.ofReal_toReal (hWtop ξ)]
    rw [e1, ← e2]
    exact enorm_integral_velocityAverage_mul_fourier_le ha hf hg h hψ hδ φ

/-- **The velocity averaging lemma, homogeneous form.** If `a(v) · ∇ₓ f = g` with `f, g ∈ L²` and `ψ` is
nondegenerate with exponent `0 < α < 2`, then the average `ρ = ∫ f ψ dμ` satisfies
`∫ |ξ|^α |ρ̂(ξ)|² dξ ≤ 4 C c(α) (2π)^{-α} ‖f‖^{2-α} ‖g‖^α` with `c(α) = averagingConst α`. -/
theorem lintegral_rpow_mul_fourier_velocityAverage_le (ha : Continuous a)
    (hf : MemLp f 2 (volume.prod μ)) (hg : MemLp g 2 (volume.prod μ)) (h : IsWeakTransport μ a f g)
    (hψ : MemLp ψ 2 μ) {α : ℝ} {C : ℝ≥0} (hC : IsNondegenerate μ a ψ α C) (hα0 : 0 < α)
    (hα2 : α < 2) :
    ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ α) * ‖𝓕 ((memLp_velocityAverage hf hψ).toLp _) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (4 * (C * averagingConst α * (2 * Real.pi) ^ (-α)) *
        lpNorm f 2 (volume.prod μ) ^ (2 - α) * lpNorm g 2 (volume.prod μ) ^ α) := by
  set S := ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ α) *
    ‖𝓕 ((memLp_velocityAverage hf hψ).toLp _) ξ‖ₑ ^ 2 with hS
  set c : ℝ := C * averagingConst α * (2 * Real.pi) ^ (-α) with hc
  have hc0 : 0 ≤ c := by
    have := averagingConst_pos hα2
    positivity
  have hF0 : 0 ≤ lpNorm f 2 (volume.prod μ) := ENNReal.toReal_nonneg
  have hG0 : 0 ≤ lpNorm g 2 (volume.prod μ) := ENNReal.toReal_nonneg
  have hδ : ∀ δ : ℝ, 0 < δ → S ≤ ENNReal.ofReal (c * δ ^ (α - 2) *
      (δ * lpNorm f 2 (volume.prod μ) + lpNorm g 2 (volume.prod μ)) ^ 2) := by
    intro δ hδ
    have h1 := lintegral_rpow_mul_fourier_velocityAverage_le_resolvent ha hf hg h hψ hC hα0 hα2 hδ
    have h2 : eLpNorm (fun p => δ * f p + g p) 2 (volume.prod μ) ≤
        ENNReal.ofReal (δ * lpNorm f 2 (volume.prod μ) + lpNorm g 2 (volume.prod μ)) := by
      have e1 : eLpNorm (fun p => δ * f p) 2 (volume.prod μ) =
          ENNReal.ofReal δ * eLpNorm f 2 (volume.prod μ) := by
        have := eLpNorm_const_smul (δ : ℂ) f 2 (volume.prod μ)
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hδ.le] at this
        exact this
      rw [ENNReal.ofReal_add (by positivity) hG0, ENNReal.ofReal_mul hδ.le, lpNorm, lpNorm,
        ENNReal.ofReal_toReal hf.ne, ENNReal.ofReal_toReal hg.ne, ← e1]
      exact eLpNorm_add_le one_le_two
    refine h1.trans ((mul_le_mul_left (pow_le_pow_left' h2 2) _).trans_eq ?_)
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hStop : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hδ 1 one_pos)
  rw [← ENNReal.ofReal_toReal hStop]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_resolvent hα0 hα2 hF0 hG0 fun δ h0 => ?_)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hδ δ h0)

/-- **The velocity averaging lemma** (Golse–Lions–Perthame–Sentis). If `a(v) · ∇ₓ f = g` in the sense of
distributions with `f, g ∈ L²(X × V)`, and `ψ ∈ L²(μ)` is nondegenerate with exponent `0 < α < 2`,
then the average `∫ f(x, v) ψ(v) dμ(v)` lies in `H^{α/2}(X)`. -/
theorem memSobolev_velocityAverage (ha : Continuous a)
    (hf : MemLp f 2 (volume.prod μ)) (hg : MemLp g 2 (volume.prod μ)) (h : IsWeakTransport μ a f g)
    (hψ : MemLp ψ 2 μ) {α : ℝ} {C : ℝ≥0} (hC : IsNondegenerate μ a ψ α C) (hα0 : 0 < α)
    (hα2 : α < 2) :
    MemSobolev (α / 2) 2 ((memLp_velocityAverage hf hψ).toLp _ : 𝓢'(X, ℂ)) := by
  set ρ : Lp ℂ 2 (volume : Measure X) := (memLp_velocityAverage hf hψ).toLp _ with hρ
  set r : Lp ℂ 2 (volume : Measure X) := 𝓕 ρ with hr
  rw [memSobolev_iff_exists_smulLeftCLM_fourier]
  let m : X → ℝ := fun ξ => (1 + ‖ξ‖ ^ 2) ^ (α / 2 / 2)
  have hm0 : ∀ ξ, 0 ≤ m ξ := fun ξ => by positivity
  have hmg : Function.HasTemperateGrowth fun ξ => (m ξ : ℂ) := by fun_prop
  have hmc : Continuous m := by
    refine Continuous.rpow_const (by fun_prop) fun ξ => Or.inr (by positivity)
  have hmr : AEStronglyMeasurable (fun ξ => m ξ • r ξ) volume :=
    hmc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable r)
  have hbound : ∀ ξ, m ξ ^ 2 ≤ 2 * (1 + ‖ξ‖ ^ α) := by
    intro ξ
    have h1 : m ξ ^ 2 = (1 + ‖ξ‖ ^ 2) ^ (α / 2) := by
      simp only [m]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    have hpow : (‖ξ‖ ^ 2) ^ (α / 2) = ‖ξ‖ ^ α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      push_cast
      ring
    have h2 : (1 + ‖ξ‖ ^ 2) ^ (α / 2) ≤ 1 ^ (α / 2) + (‖ξ‖ ^ 2) ^ (α / 2) :=
      Real.rpow_add_le_add_rpow zero_le_one (by positivity) (by positivity) (by linarith)
    rw [Real.one_rpow, hpow] at h2
    rw [h1]
    have : 0 ≤ ‖ξ‖ ^ α := by positivity
    linarith
  have hfin : MemLp (fun ξ => m ξ • r ξ) 2 volume := by
    refine memLp_iff.mpr ((ENNReal.pow_lt_top_iff.mp ?_).resolve_right two_ne_zero)
    rw [eLpNorm_two_sq hmr]
    have hS := lintegral_rpow_mul_fourier_velocityAverage_le ha hf hg h hψ hC hα0 hα2
    have hrL := eLpNorm_two_sq (Lp.aestronglyMeasurable r)
    calc ∫⁻ ξ, ‖m ξ • r ξ‖ₑ ^ 2
        ≤ ∫⁻ ξ, 2 * (‖r ξ‖ₑ ^ 2 + ENNReal.ofReal (‖ξ‖ ^ α) * ‖r ξ‖ₑ ^ 2) := by
          refine lintegral_mono fun ξ => ?_
          rw [enorm_smul, mul_pow, Real.enorm_of_nonneg (hm0 ξ), ← ENNReal.ofReal_pow (hm0 ξ)]
          refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hbound ξ)) _).trans_eq ?_
          rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_add zero_le_one (by positivity)]
          simp only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
          ring
      _ = 2 * (eLpNorm r 2 volume ^ 2 + ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ α) * ‖r ξ‖ₑ ^ 2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_add_left' ((Lp.aestronglyMeasurable r).enorm.pow_const 2), hrL]
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
          · exact ENNReal.pow_lt_top (Lp.memLp r)
          · exact hS.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hfin.toLp _, ?_⟩
  ext φ
  rw [Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hfin.coeFn_toLp] with ξ hξ
  rw [hξ, SchwartzMap.smulLeftCLM_apply_apply hmg]
  simp only [smul_eq_mul, Complex.real_smul]
  ring

end TruthMines.Core.Analysis.FluidKinetic
