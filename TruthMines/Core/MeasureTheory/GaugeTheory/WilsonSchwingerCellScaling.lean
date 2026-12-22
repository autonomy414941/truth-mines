module

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteWilsonTranslation
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTestFunctions

/-!
# Schwinger cutoff compactness and continuous translations for Wilson cell moments

A single proper filter refining the cutoff filter yields a weak tempered limit at
every order and for every label of a cutoff family with uniform cell moment
bounds. The full continuous translation group acts trivially on the limiting
Schwinger functional in the diagonal spacetime translation action.

The moving-test argument is the continuum translation argument of Fernández,
Fröhlich and Sokal, *Random Walks, Critical Phenomena, and Triviality in Quantum
Field Theory*, Proposition 15.1, for cell-interpolated Wilson moments on the
Schwartz space. Its input is genuine finite Wilson Gibbs invariance. The
compactness step uses the Alaoglu--Bourbaki argument in the pointwise tempered
dual, not norm compactness or probability tightness on distributions.

No rotation recovery, nontrivial renormalized limit, or mass gap is inferred
from these moment bounds and translation symmetry.
-/

public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Set
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open scoped Topology SchwartzMap ENNReal NNReal

noncomputable section

private theorem dominatedUltrafilterLimit {I E : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (u : Ultrafilter I) (F : I → E →Lₚₜ[ℂ] ℂ)
    (p : Seminorm ℂ E) (hp : Continuous p)
    (h : ∀ x, ∀ᶠ i in (u : Filter I), ‖F i x‖ ≤ p x) :
    ∃ A : E →Lₚₜ[ℂ] ℂ, Tendsto F (u : Filter I) (𝓝 A) ∧ ∀ x, ‖A x‖ ≤ p x := by
  have hEval (x : E) : ∃ z ∈ Metric.closedBall (0 : ℂ) (p x),
      Tendsto (fun i => F i x) (u : Filter I) (𝓝 z) := by
    have hm : ((u.map (fun i => F i x) : Ultrafilter ℂ) : Filter ℂ) ≤
        𝓟 (Metric.closedBall (0 : ℂ) (p x)) := by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact (h x).mono fun i hi => by simpa [Metric.mem_closedBall, dist_zero_right] using hi
    obtain ⟨z, hz, hzlim⟩ :=
      (isCompact_closedBall (0 : ℂ) (p x)).ultrafilter_le_nhds _ hm
    exact ⟨z, hz, hzlim⟩
  choose A hA hConv using hEval
  have hbound (x : E) : ‖A x‖ ≤ p x := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hA x
  have hadd (x y : E) : A (x+y) = A x + A y := by
    apply tendsto_nhds_unique (hConv (x+y))
    simpa only [map_add] using (hConv x).add (hConv y)
  have hsmul (c : ℂ) (x : E) : A (c • x) = c • A x := by
    apply tendsto_nhds_unique (hConv (c • x))
    simpa only [map_smul] using (hConv x).const_smul c
  let L : E →ₗ[ℂ] ℂ :=
    { toFun := A
      map_add' := hadd
      map_smul' := hsmul }
  have hb (x : E) : ‖L x‖ ≤ p x := hbound x
  have hL0 : ContinuousAt L 0 := by
    rw [ContinuousAt, map_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hp0 : Tendsto p (𝓝 (0 : E)) (𝓝 0) := by
      simpa only [ContinuousAt, map_zero] using hp.continuousAt (x := (0 : E))
    exact squeeze_zero (fun _ => norm_nonneg _) hb hp0
  let C : E →L[ℂ] ℂ := ⟨L, continuous_of_continuousAt_zero L.toAddMonoidHom hL0⟩
  let D : E →Lₚₜ[ℂ] ℂ := C.toPointwiseConvergenceCLM _ _ _ _
  exact ⟨D, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr hConv, hbound⟩

/-- One cutoff ultrafilter captures a weak limit for all orders and labels.
The hypotheses concern the actual smeared tests, so the cutoff distributions need
not be given by bounded densities or be regular at coincident arguments. -/
theorem exists_schwingerPointwiseScaleLimit_of_seminorm_bounds
    {I Label : Type*} {l : Filter I} [l.NeBot] (F : I → Family Label)
    (p : (n : ℕ) → (Fin n → Label) → Seminorm ℂ (Test n))
    (hp : ∀ n w, Continuous (p n w))
    (h : ∀ n w x, ∀ᶠ i in l, ‖F i n w x‖ ≤ p n w x) :
    ∃ u : Ultrafilter I, (u : Filter I) ≤ l ∧
      ∃ A : Family Label, PointwiseScaleConvergence F (u : Filter I) A ∧
        ∀ n w x, ‖A n w x‖ ≤ p n w x := by
  let u := Ultrafilter.of l
  have hu : (u : Filter I) ≤ l := Ultrafilter.of_le l
  have hA (n : ℕ) (w : Fin n → Label) :
      ∃ A : 𝓢'(Fin n → EuclideanSpace ℝ (Fin 4), ℂ),
        Tendsto (fun i => F i n w) (u : Filter I) (𝓝 A) ∧ ∀ x, ‖A x‖ ≤ p n w x :=
    dominatedUltrafilterLimit u (fun i => F i n w) (p n w) (hp n w)
      (fun x => (h n w x).filter_mono hu)
  choose A hConv hBound using hA
  exact ⟨u, hu, A, hConv, hBound⟩

private theorem bounded_memLp_top {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (M : ℝ≥0)
    (hb : ∀ x, ‖f x‖ ≤ M) : MemLp f ⊤ μ :=
  memLp_top_of_bound hf.aestronglyMeasurable M (ae_of_all μ hb)

private noncomputable def boundedTestDistribution {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.HasTemperateGrowth]
    (f : X → ℂ) (hf : Measurable f) (M : ℝ≥0) (hb : ∀ x, ‖f x‖ ≤ M) :
    𝓢'(X, ℂ) :=
    letI : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  MeasureTheory.Lp.toTemperedDistribution ((bounded_memLp_top (μ := μ) hf M hb).toLp f)

private theorem boundedTestDistribution_apply {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.HasTemperateGrowth]
    (f : X → ℂ) (hf : Measurable f) (M : ℝ≥0) (hb : ∀ x, ‖f x‖ ≤ M)
    (φ : 𝓢(X, ℂ)) :
    boundedTestDistribution μ f hf M hb φ = ∫ x, φ x * f x ∂μ := by
  let _ : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  rw [boundedTestDistribution, MeasureTheory.Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [(bounded_memLp_top (μ := μ) hf M hb).coeFn_toLp] with x hx
  simp [hx, smul_eq_mul]

private noncomputable def schwartzL1Domination {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.HasTemperateGrowth] (M : ℝ≥0) : Seminorm ℂ 𝓢(X, ℂ) :=
  M • (normSeminorm ℂ (Lp ℂ 1 μ)).comp (SchwartzMap.toLpCLM ℂ ℂ 1 μ).toLinearMap

private theorem continuous_schwartzL1Domination {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.HasTemperateGrowth] (M : ℝ≥0) :
    Continuous (schwartzL1Domination μ M) :=
  continuous_const.mul (SchwartzMap.toLpCLM ℂ ℂ 1 μ).continuous.norm

private theorem boundedTestDistribution_bound {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.HasTemperateGrowth]
    (f : X → ℂ) (hf : Measurable f) (M : ℝ≥0) (hb : ∀ x, ‖f x‖ ≤ M)
    (φ : 𝓢(X, ℂ)) :
    ‖boundedTestDistribution μ f hf M hb φ‖ ≤ schwartzL1Domination μ M φ := by
  rw [boundedTestDistribution_apply]
  change ‖∫ x, φ x * f x ∂μ‖ ≤ (M : ℝ) * ‖φ.toLp 1 μ‖
  rw [SchwartzMap.norm_toLp_one, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (φ.integrable.norm.const_mul (M : ℝ))
  exact ae_of_all μ fun x => by
    rw [norm_mul, mul_comm (M : ℝ)]
    exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)

/-- The reference Lebesgue measure is the canonical finite product of
four-dimensional Lebesgue measures. The estimate uses the sup product norm
on the existing Schwartz domain, without changing geometric types. -/
local instance wilsonSchwingerVolumeHasTemperateGrowth (n : ℕ) :
    (volume : Measure (Fin n → EuclideanSpace ℝ (Fin 4))).HasTemperateGrowth := by
  let ν : Measure (EuclideanSpace ℝ (Fin 4)) := volume
  let k := ν.integrablePower
  refine ⟨n*k, ?_⟩
  have h0 : Integrable (fun x : EuclideanSpace ℝ (Fin 4) =>
      (1 + ‖x‖) ^ (-(k : ℝ))) ν := ν.integrable_pow_neg_integrablePower
  have hprod : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin 4) =>
      ∏ j : Fin n, (1 + ‖x j‖) ^ (-(k : ℝ))) (Measure.pi fun _ => ν) :=
    Integrable.fintype_prod (fun _ => h0)
  refine hprod.mono' ?_ (ae_of_all _ fun x => ?_)
  · apply Continuous.aestronglyMeasurable
    rw [continuous_iff_continuousAt]
    intro x
    have hbase : ContinuousAt
        (fun y : Fin n → EuclideanSpace ℝ (Fin 4) => 1 + ‖y‖) x :=
      (continuous_const.add continuous_norm).continuousAt
    exact ContinuousAt.comp (f := fun y : Fin n → EuclideanSpace ℝ (Fin 4) => 1 + ‖y‖)
      (Real.continuousAt_rpow_const _ _ (Or.inl (by positivity : 0 < 1 + ‖x‖).ne')) hbase
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    calc
      _ = ∏ _j : Fin n, (1 + ‖x‖) ^ (-(k : ℝ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        push_cast
        congr 1
        ring
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (by positivity) _) fun j _ =>
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (add_le_add (le_refl _) (norm_le_pi_norm x j)) (neg_nonpos.mpr (Nat.cast_nonneg k))

private noncomputable def boundedCorrelationTemperedFamily {I Label : Type*}
    (C : I → (n : ℕ) → (Fin n → Label) → (Fin n → EuclideanSpace ℝ (Fin 4)) → ℂ)
    (M : (n : ℕ) → (Fin n → Label) → ℝ≥0)
    (hC : ∀ i n w, Measurable (C i n w))
    (hM : ∀ i n w x, ‖C i n w x‖ ≤ M n w) :
    I → (n : ℕ) → (Fin n → Label) → 𝓢'(Fin n → EuclideanSpace ℝ (Fin 4), ℂ) :=
  fun i n w => boundedTestDistribution volume (C i n w) (hC i n w) (M n w) (hM i n w)

private theorem boundedCorrelationTemperedFamily_tight {I Label : Type*} (l : Filter I) [l.NeBot]
    (C : I → (n : ℕ) → (Fin n → Label) → (Fin n → EuclideanSpace ℝ (Fin 4)) → ℂ)
    (M : (n : ℕ) → (Fin n → Label) → ℝ≥0)
    (hC : ∀ i n w, Measurable (C i n w))
    (hM : ∀ i n w x, ‖C i n w x‖ ≤ M n w) :
    ∃ u : Ultrafilter I, (u : Filter I) ≤ l ∧
      ∃ A : (n : ℕ) → (Fin n → Label) → 𝓢'(Fin n → EuclideanSpace ℝ (Fin 4), ℂ),
        (∀ n w, Tendsto (fun i => boundedCorrelationTemperedFamily C M hC hM i n w)
          (u : Filter I) (𝓝 (A n w))) ∧
        ∀ n w x, ‖A n w x‖ ≤ schwartzL1Domination volume (M n w) x :=
  exists_schwingerPointwiseScaleLimit_of_seminorm_bounds (boundedCorrelationTemperedFamily C M hC hM)
    (fun n w => schwartzL1Domination volume (M n w))
    (fun n w => continuous_schwartzL1Domination volume (M n w))
    (fun i w x => Eventually.of_forall fun j =>
      boundedTestDistribution_bound volume (C j i w) (hC j i w) (M i w) (hM j i w) x)

private def wilsonIntegerCell {n : ℕ} (a : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin 4)) :
    Fin n → (Fin 4 → ℤ) := fun j μ => ⌊(x j) μ / a⌋

private theorem measurable_wilsonIntegerCell (n : ℕ) (a : ℝ) :
    Measurable (wilsonIntegerCell (n := n) a) := by
  refine Measurable.of_eval (fun j => Measurable.of_eval (fun μ => ?_))
  exact Int.measurable_floor.comp
    (((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 4 => ℝ) μ).comp (continuous_apply j)).measurable.div_const a)

/-- The cell-interpolated joint moment against the actual finite-volume Wilson Gibbs law.
Each spacetime argument is assigned to its half-open lattice cell independently. -/
noncomputable def finiteWilsonCellCorrelation {Label : Type*} {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)]
    (β a : ℝ) (A : Label → (Fin 4 → ℤ) → GaugeConfig N L → ℂ)
    (n : ℕ) (w : Fin n → Label) (x : Fin n → EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ∫ U, ∏ j : Fin n, A (w j) (wilsonIntegerCell a x j) U ∂(wilsonMeasure N L β)

private theorem measurable_finiteWilsonCellCorrelation {Label : Type*} {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)]
    (β a : ℝ) (A : Label → (Fin 4 → ℤ) → GaugeConfig N L → ℂ) (n : ℕ) (w : Fin n → Label) :
    Measurable (finiteWilsonCellCorrelation β a A n w) :=
  (measurable_of_countable
    (fun z : Fin n → Fin 4 → ℤ => ∫ U, ∏ j : Fin n, A (w j) (z j) U ∂(wilsonMeasure N L β))).comp
      (measurable_wilsonIntegerCell n a)

/-- Normalized real trace of the positively oriented (0,1)-plaquette at an integer cell. -/
@[expose] def normalizedPlaquetteTraceAtCell {N : ℕ} {L : Fin 4 → ℕ}
    (z : Fin 4 → ℤ) (U : GaugeConfig N L) : ℂ :=
  let p : Plaquette4D L := ⟨(fun μ => (z μ : ZMod (L μ)), 0, 1), by change (0 : Fin 4) < 1; decide⟩
  ((plaquetteHolonomy U p).1.trace.re / (N : ℝ) : ℝ)

private theorem normalizedPlaquetteTraceAtCell_nonexpansive {N : ℕ} {L : Fin 4 → ℕ} (hN : 0 < N)
    (z : Fin 4 → ℤ) (U : GaugeConfig N L) :
    ‖normalizedPlaquetteTraceAtCell z U‖ ≤ 1 := by
  let p : Plaquette4D L := ⟨(fun μ => (z μ : ZMod (L μ)), 0, 1), by change (0 : Fin 4) < 1; decide⟩
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  change ‖(((plaquetteHolonomy U p).1.trace.re / (N : ℝ) : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hNr]
  exact (div_le_one hNr).mpr <| abs_re_trace_le_dim_of_mem_unitaryGroup
    ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)

/-- The normalized plaquette observable is gauge invariant. -/
theorem normalizedPlaquetteTraceAtCell_gaugeInvariant {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) (z : Fin 4 → ℤ) (U : GaugeConfig N L) :
    normalizedPlaquetteTraceAtCell z (gaugeTransform g U) = normalizedPlaquetteTraceAtCell z U := by
  simp [normalizedPlaquetteTraceAtCell, trace_plaquetteHolonomy_gaugeTransform]

private theorem continuous_normalizedPlaquetteTraceAtCell {N : ℕ} {L : Fin 4 → ℕ} (z : Fin 4 → ℤ) :
    Continuous (fun U : GaugeConfig N L => normalizedPlaquetteTraceAtCell z U) := by
  let p : Plaquette4D L := ⟨(fun μ => (z μ : ZMod (L μ)), 0, 1), by change (0 : Fin 4) < 1; decide⟩
  exact Complex.continuous_ofReal.comp
    ((Complex.continuous_re.comp (continuous_plaquetteHolonomy p).subtype_val.matrix_trace).div_const _)

private theorem product_le_mean_powers {n : ℕ} (hn : 0 < n)
    (r : Fin n → ℝ) (hr : ∀ j, 0 ≤ r j) :
    (∏ j : Fin n, r j) ≤ ∑ j : Fin n, (n : ℝ)⁻¹ * (r j)^n := by
  have H : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hw : (∑ _j : Fin n, (n : ℝ)⁻¹) = 1 := by simp [nsmul_eq_mul, H]
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin n => (n : ℝ)⁻¹)
    (fun j => (r j)^n) (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg n)) hw
    (fun i _ => pow_nonneg (hr i) n)
  have he (j : Fin n) : ((r j)^n) ^ ((n : ℝ)⁻¹) = r j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hr j), mul_inv_cancel₀ H, Real.rpow_one]
  simpa only [he] using h

private theorem norm_finiteWilsonCellCorrelation_le_of_moments
    {Label : Type*} {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β a : ℝ) (A : Label → (Fin 4 → ℤ) → GaugeConfig N L → ℂ)
    (M : ℕ → ℝ≥0)
    (hA : ∀ n > 0, ∀ l z,
      Integrable (fun U => ‖A l z U‖ ^ n) (wilsonMeasure N L β) ∧
        (∫ U, ‖A l z U‖ ^ n ∂(wilsonMeasure N L β)) ≤ M n)
    (n : ℕ) (w : Fin n → Label) (x : Fin n → EuclideanSpace ℝ (Fin 4)) :
    ‖finiteWilsonCellCorrelation β a A n w x‖ ≤ (if n = 0 then 1 else M n : ℝ≥0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [finiteWilsonCellCorrelation]
  · let μ := wilsonMeasure N L β
    let r (j : Fin n) (U : GaugeConfig N L) := ‖A (w j) (wilsonIntegerCell a x j) U‖
    let D (U : GaugeConfig N L) := ∑ j : Fin n, (n : ℝ)⁻¹ * r j U ^ n
    have hi (j : Fin n) : Integrable (fun U => (n : ℝ)⁻¹ * r j U ^ n) μ :=
      ((hA n hn (w j) (wilsonIntegerCell a x j)).1).const_mul _
    have hD : Integrable D μ := integrable_finsetSum _ (fun j _ => hi j)
    have hDdom : ∀ U : GaugeConfig N L, ‖∏ j : Fin n, A (w j) (wilsonIntegerCell a x j) U‖ ≤ D U := by
      intro U
      rw [norm_prod]
      exact product_le_mean_powers hn (fun j => r j U) (fun _ => norm_nonneg _)
    have hint : (∫ U, D U ∂μ) ≤ M n := by
      unfold D
      rw [integral_finsetSum _ (fun j _ => hi j)]
      calc
        _ = ∑ j : Fin n, (n : ℝ)⁻¹ * ∫ U, r j U ^ n ∂μ := by simp_rw [integral_const_mul]
        _ ≤ ∑ _j : Fin n, (n : ℝ)⁻¹ * (M n : ℝ) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (hA n hn (w j) (wilsonIntegerCell a x j)).2 (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = _ := by
          have H : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
          simp [nsmul_eq_mul, H]
    simpa [finiteWilsonCellCorrelation, hn.ne'] using
      (norm_integral_le_of_norm_le hD (ae_of_all μ hDdom)).trans hint

private theorem measurePreserving_translateConfig_wilson {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (k : Site4D L) :
    MeasurePreserving (translateConfig (N := N) k)
      (wilsonMeasure N L β) (wilsonMeasure N L β) := by
  have hH := measurePreserving_translateConfig (N := N) k
  let D := wilsonDensityENN N L β
  have hD : Measurable D :=
    (ENNReal.continuous_ofReal.comp ((continuous_boltzmannWeight β).div_const _)).measurable
  have hsD (U : GaugeConfig N L) : D (translateConfig k U) = D U := by
    simp only [D, wilsonDensityENN, boltzmannWeight, wilsonAction_translateConfig]
  refine ⟨hH.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hH.measurable hs]
  change ((configHaar N L).withDensity D) (translateConfig k ⁻¹' s) =
    ((configHaar N L).withDensity D) s
  rw [withDensity_apply D (hH.measurable hs), withDensity_apply D hs]
  simpa only [hsD] using hH.setLIntegral_comp_preimage hs hD

/-- Physical translation vector associated to an integer lattice shift at mesh `a`. -/
@[expose] def latticeDisplacement (a : ℝ) (k : Fin 4 → ℤ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun μ => a * (k μ : ℝ))

private def snapToCell (a : ℝ) (p : EuclideanSpace ℝ (Fin 4)) : Fin 4 → ℤ :=
  fun μ => ⌊p μ / a⌋

private theorem cellDisplacement_tendsto {I : Type*} {l : Filter I}
    (a : I → ℝ) (ha : Tendsto a l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < a i)
    (p : EuclideanSpace ℝ (Fin 4)) :
    Tendsto (fun i => latticeDisplacement (a i) (snapToCell (a i) p)) l (𝓝 p) := by
  unfold latticeDisplacement
  have h : Tendsto (fun i μ => a i * ((snapToCell (a i) p μ : ℤ) : ℝ)) l
      (𝓝 (fun μ => p μ)) := by
    apply tendsto_pi_nhds.2
    intro μ
    have hlo : Tendsto (fun i => p μ - a i) l (𝓝 (p μ)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub ha
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hpos] with i hi
      change p μ - a i ≤ a i * (⌊p μ / a i⌋ : ℝ)
      have hh := (div_lt_iff₀ hi).mp (Int.lt_floor_add_one (p μ / a i))
      nlinarith only [hh]
    · filter_upwards [hpos] with i hi
      change a i * (⌊p μ / a i⌋ : ℝ) ≤ p μ
      rw [mul_comm]
      exact (le_div_iff₀ hi).mp (Int.floor_le _)
  exact (PiLp.continuous_toLp 2 (β := fun _ : Fin 4 => ℝ)).continuousAt.tendsto.comp h

private theorem wilsonIntegerCell_add_latticeDisplacement {n : ℕ} {a : ℝ} (ha : a ≠ 0)
    (k : Fin 4 → ℤ) (x : Fin n → EuclideanSpace ℝ (Fin 4)) (j : Fin n) :
    wilsonIntegerCell a (fun q => x q + latticeDisplacement a k) j =
      wilsonIntegerCell a x j + k := by
  funext μ
  change ⌊((x j) μ + a * (k μ : ℝ)) / a⌋ = ⌊(x j) μ / a⌋ + k μ
  rw [add_div, mul_comm a, mul_div_cancel_right₀ _ ha, Int.floor_add_intCast]

private theorem finiteWilsonCellCorrelation_latticeInvariant {Label : Type*} {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) {a : ℝ} (ha : a ≠ 0)
    (A : Label → (Fin 4 → ℤ) → GaugeConfig N L → ℂ)
    (hm : ∀ w z, Measurable (A w z))
    (hc : ∀ w z k U, A w (z + k) U = A w z (translateConfig (fun μ => (k μ : ZMod (L μ))) U))
    (n : ℕ) (w : Fin n → Label) (x : Fin n → EuclideanSpace ℝ (Fin 4)) (k : Fin 4 → ℤ) :
    finiteWilsonCellCorrelation β a A n w (fun j => x j + latticeDisplacement a k) =
      finiteWilsonCellCorrelation β a A n w x := by
  let q : Site4D L := fun μ => (k μ : ZMod (L μ))
  let F (U : GaugeConfig N L) := ∏ j : Fin n, A (w j) (wilsonIntegerCell a x j) U
  have hF : Measurable F := Finset.measurable_prod _ (fun j _ => hm (w j) _)
  have hpres := measurePreserving_translateConfig_wilson (N := N) β q
  have hcomp : (∫ U, F (translateConfig q U) ∂(wilsonMeasure N L β)) =
      ∫ U, F U ∂(wilsonMeasure N L β) := by
    calc
      _ = ∫ U, F U ∂Measure.map (translateConfig q) (wilsonMeasure N L β) :=
        (integral_map hpres.measurable.aemeasurable hF.aestronglyMeasurable).symm
      _ = _ := by rw [hpres.map_eq]
  simpa only [F, q, finiteWilsonCellCorrelation, wilsonIntegerCell_add_latticeDisplacement ha, hc]
    using hcomp

private theorem translatedCellSmearedMoment_eq {Label : Type*} {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) {a : ℝ} (ha : a ≠ 0)
    (A : Label → (Fin 4 → ℤ) → GaugeConfig N L → ℂ)
    (hm : ∀ w z, Measurable (A w z))
    (hc : ∀ w z k U, A w (z + k) U = A w z (translateConfig (fun μ => (k μ : ZMod (L μ))) U))
    (n : ℕ) (w : Fin n → Label) (k : Fin 4 → ℤ)
    (φ : (Fin n → EuclideanSpace ℝ (Fin 4)) → ℂ) :
    (∫ x, φ (fun j => x j + latticeDisplacement a k) * finiteWilsonCellCorrelation β a A n w x) =
      ∫ x, φ x * finiteWilsonCellCorrelation β a A n w x := by
  let F (x : Fin n → EuclideanSpace ℝ (Fin 4)) := φ x * finiteWilsonCellCorrelation β a A n w x
  have hshift : (∫ x : Fin n → EuclideanSpace ℝ (Fin 4), φ (fun j => x j + latticeDisplacement a k) *
      finiteWilsonCellCorrelation β a A n w (fun j => x j + latticeDisplacement a k)) =
        ∫ x, φ x * finiteWilsonCellCorrelation β a A n w x :=
    integral_add_right_eq_self
      (μ := (volume : Measure (Fin n → EuclideanSpace ℝ (Fin 4)))) F
      (fun _ : Fin n => latticeDisplacement a k)
  simpa only [finiteWilsonCellCorrelation_latticeInvariant β ha A hm hc] using hshift

private theorem normalizedPlaquetteTraceAtCell_translation {N : ℕ} {L : Fin 4 → ℕ}
    (z k : Fin 4 → ℤ) (U : GaugeConfig N L) :
    normalizedPlaquetteTraceAtCell (z + k) U =
      normalizedPlaquetteTraceAtCell z (translateConfig (fun μ => (k μ : ZMod (L μ))) U) := by
  dsimp only [normalizedPlaquetteTraceAtCell]
  rw [plaquetteHolonomy_translateConfig]
  simp only [translatePlaquetteEquiv_mk, Pi.add_apply, Int.cast_add]
  rfl

private theorem continuous_diagonalTranslationTest (n : ℕ) (φ : Test n) :
    Continuous (fun t : Euclidean4 => translationTest n t φ) := by
  have hEq : (fun t : Euclidean4 => translationTest n t φ) =
      fun t : Euclidean4 => φ.compSubConstCLM ℂ (fun _ : Fin n => -t) := by
    funext t
    ext x
    simp only [translationTest_apply, SchwartzMap.compSubConstCLM_apply]
    congr 1
    funext j
    simp
  rw [hEq]
  exact (translation_parameter_continuous φ).comp (continuous_pi fun _ => continuous_neg)


/-- Translation recovery at the level of the moving-test defect in Proposition
15.1 of Fernández--Fröhlich--Sokal. Domination is uniform over the test on a
cutoff tail; unlike a pointwise bound on moment densities, this also applies to
singular cutoff distributions such as lattice combs. -/
theorem schwingerTranslationDefect_tendsto_of_latticeInvariant
    {I Label : Type*} {l : Filter I} (F : I → Family Label)
    (a : I → ℝ) (ha : Tendsto a l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < a i)
    (n : ℕ) (w : Fin n → Label) (p : Seminorm ℂ (Test n)) (hp : Continuous p)
    (hb : ∀ᶠ i in l, ∀ ψ : Test n, ‖F i n w ψ‖ ≤ p ψ)
    (ht : ∀ᶠ i in l, ∀ (k : Fin 4 → ℤ) (ψ : Test n),
      F i n w (translationTest n (latticeDisplacement (a i) k) ψ) = F i n w ψ)
    (φ : Test n) (t : Euclidean4) :
    Tendsto (fun i => F i n w φ - F i n w (translationTest n t φ)) l (𝓝 0) := by
  let q i := latticeDisplacement (a i) (snapToCell (a i) t)
  let T (s : Euclidean4) := translationTest n s φ
  have hT : Tendsto (fun i => T (q i)) l (𝓝 (T t)) :=
    (continuous_diagonalTranslationTest n φ).continuousAt.tendsto.comp
      (cellDisplacement_tendsto a ha hpos t)
  have hz : Tendsto (fun i => T (q i) - T t) l (𝓝 0) := by
    simpa only [sub_self] using hT.sub (tendsto_const_nhds (x := T t))
  have hp0 : Tendsto p (𝓝 (0 : Test n)) (𝓝 0) := by
    simpa only [map_zero] using hp.tendsto 0
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ (hp0.comp hz)
  filter_upwards [hb, ht] with i hi hj
  have hq : F i n w (T (q i)) = F i n w φ := hj (snapToCell (a i) t) φ
  change ‖F i n w φ - F i n w (T t)‖ ≤ p (T (q i) - T t)
  rw [← hq, ← map_sub]
  exact hi _

/-- Bounds on each positive integral moment of the local observable at each lattice cell.
The orderwise constant need not bound the observable pointwise at a cutoff. -/
@[expose] def UniformWilsonCellMoments {I Label : Type*} {N : ℕ}
    (L : I → Fin 4 → ℕ) [∀ i μ, NeZero (L i μ)] (β : I → ℝ)
    (A : (i : I) → Label → (Fin 4 → ℤ) → GaugeConfig N (L i) → ℂ)
    (M : ℕ → ℝ≥0) : Prop :=
  ∀ i n, 0 < n → ∀ w z,
    Integrable (fun U => ‖A i w z U‖ ^ n) (wilsonMeasure N (L i) (β i)) ∧
      (∫ U, ‖A i w z U‖ ^ n ∂(wilsonMeasure N (L i) (β i))) ≤ M n

private theorem finiteWilsonUniformCorrelationBound {I Label : Type*} {N : ℕ}
    (L : I → Fin 4 → ℕ) [∀ i μ, NeZero (L i μ)] (β a : I → ℝ)
    (A : (i : I) → Label → (Fin 4 → ℤ) → GaugeConfig N (L i) → ℂ)
    (M : ℕ → ℝ≥0) (hA : UniformWilsonCellMoments L β A M)
    (i : I) (n : ℕ) (w : Fin n → Label) (x : Fin n → Euclidean4) :
    ‖finiteWilsonCellCorrelation (β i) (a i) (A i) n w x‖ ≤ (if n = 0 then 1 else M n : ℝ≥0) :=
  norm_finiteWilsonCellCorrelation_le_of_moments (β i) (a i) (A i) M (hA i) n w x

/-- The actual interpolated finite-Wilson moment densities viewed as the canonical
weak Schwartz family used by continuum Osterwalder--Schrader inputs. -/
noncomputable def wilsonCellSchwingerFamily {I Label : Type*} {N : ℕ}
    (L : I → Fin 4 → ℕ) [∀ i μ, NeZero (L i μ)] (β a : I → ℝ)
    (A : (i : I) → Label → (Fin 4 → ℤ) → GaugeConfig N (L i) → ℂ)
    (M : ℕ → ℝ≥0) (hA : UniformWilsonCellMoments L β A M) : I → Family Label :=
  boundedCorrelationTemperedFamily
    (fun i n w => finiteWilsonCellCorrelation (β i) (a i) (A i) n w)
    (fun n _ => if n = 0 then 1 else M n)
    (fun i => measurable_finiteWilsonCellCorrelation (β i) (a i) (A i))
    (finiteWilsonUniformCorrelationBound L β a A M hA)

/-- Evaluation is the actual Lebesgue smearing of the Wilson expectation with no
change of reference measure, cutoff density, or normalization. -/
theorem wilsonCellSchwingerFamily_apply {I Label : Type*} {N : ℕ}
    (L : I → Fin 4 → ℕ) [∀ i μ, NeZero (L i μ)] (β a : I → ℝ)
    (A : (i : I) → Label → (Fin 4 → ℤ) → GaugeConfig N (L i) → ℂ)
    (M : ℕ → ℝ≥0) (hA : UniformWilsonCellMoments L β A M)
    (i : I) (n : ℕ) (w : Fin n → Label) (φ : Test n) :
    wilsonCellSchwingerFamily L β a A M hA i n w φ =
      ∫ x, φ x * finiteWilsonCellCorrelation (β i) (a i) (A i) n w x := by
  simp only [wilsonCellSchwingerFamily, boundedCorrelationTemperedFamily, boundedTestDistribution_apply]


/-- The degree-zero moment is normalized by the actual Wilson probability.
The zero-point test space has a single spacetime configuration. -/
theorem wilsonCellSchwingerFamily_orderZero {I Label : Type*} {N : ℕ}
    (L : I → Fin 4 → ℕ) [∀ i μ, NeZero (L i μ)] (β a : I → ℝ)
    (A : (i : I) → Label → (Fin 4 → ℤ) → GaugeConfig N (L i) → ℂ)
    (M : ℕ → ℝ≥0) (hA : UniformWilsonCellMoments L β A M)
    (i : I) (w : Fin 0 → Label) (φ : Test 0) :
    wilsonCellSchwingerFamily L β a A M hA i 0 w φ = φ (fun j => Fin.elim0 j) := by
  have hφ (x : Fin 0 → Euclidean4) : φ x = φ (fun j => Fin.elim0 j) :=
    congrArg (φ : (Fin 0 → Euclidean4) → ℂ) (Subsingleton.elim _ _)
  have hVol : (volume : Measure (Fin 0 → Euclidean4)) Set.univ = 1 := by
    change (Measure.pi (fun _ : Fin 0 => (volume : Measure Euclidean4))) Set.univ = 1
    simp
  rw [wilsonCellSchwingerFamily_apply]
  simp_rw [hφ, finiteWilsonCellCorrelation, Finset.univ_eq_empty, Finset.prod_empty, integral_const,
    Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, mul_one]
  simp [hVol]

/-- The exact input translation defect tends to zero already on the original
cutoff filter. Mesh positivity is only required eventually. -/
theorem wilsonCellSchwingerFamily_translationDefect_tendsto {I Label : Type*} {N : ℕ}
    {l : Filter I} (L : I → Fin 4 → ℕ) [∀ i μ, NeZero (L i μ)] (β a : I → ℝ)
    (ha : Tendsto a l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < a i)
    (A : (i : I) → Label → (Fin 4 → ℤ) → GaugeConfig N (L i) → ℂ)
    (hAm : ∀ i w z, Measurable (A i w z))
    (hcov : ∀ i w z k U,
      A i w (z + k) U = A i w z (translateConfig (fun μ => (k μ : ZMod (L i μ))) U))
    (M : ℕ → ℝ≥0) (hA : UniformWilsonCellMoments L β A M)
    (n : ℕ) (w : Fin n → Label) (φ : Test n) (t : Euclidean4) :
    Tendsto (fun i => wilsonCellSchwingerFamily L β a A M hA i n w φ -
      wilsonCellSchwingerFamily L β a A M hA i n w (translationTest n t φ)) l (𝓝 0) := by
  let B : ℝ≥0 := if n = 0 then 1 else M n
  refine schwingerTranslationDefect_tendsto_of_latticeInvariant
    (wilsonCellSchwingerFamily L β a A M hA) a ha hpos n w (schwartzL1Domination volume B)
    (continuous_schwartzL1Domination volume B) ?_ ?_ φ t
  · exact Eventually.of_forall fun i ψ => boundedTestDistribution_bound volume
      (finiteWilsonCellCorrelation (β i) (a i) (A i) n w)
      (measurable_finiteWilsonCellCorrelation (β i) (a i) (A i) n w) B
      (finiteWilsonUniformCorrelationBound L β a A M hA i n w) ψ
  · filter_upwards [hpos] with i hi k ψ
    simp only [wilsonCellSchwingerFamily_apply, translationTest_apply]
    exact translatedCellSmearedMoment_eq (β i) hi.ne' (A i) (hAm i) (hcov i) n w k ψ

/-- A single proper filter refining the input cutoff filter gives a common all-order,
all-label weak Schwartz limit of the actual Wilson moments. The limit is invariant
under every simultaneous Euclidean translation and retains the orderwise L¹
test bound. Arbitrarily many labels can be used; no sequential or separability
claim is implicit in the filter refinement. -/
theorem exists_wilsonCellSchwinger_translationInvariant_limit
    {I Label : Type*} {N : ℕ} (l : Filter I) [l.NeBot]
    (L : I → Fin 4 → ℕ) [∀ i μ, NeZero (L i μ)] (β a : I → ℝ)
    (ha : Tendsto a l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < a i)
    (A : (i : I) → Label → (Fin 4 → ℤ) → GaugeConfig N (L i) → ℂ)
    (hAm : ∀ i w z, Measurable (A i w z))
    (hcov : ∀ i w z k U,
      A i w (z + k) U = A i w z (translateConfig (fun μ => (k μ : ZMod (L i μ))) U))
    (M : ℕ → ℝ≥0) (hA : UniformWilsonCellMoments L β A M) :
    ∃ u : Ultrafilter I, (u : Filter I) ≤ l ∧
      ∃ S : Family Label,
        PointwiseScaleConvergence (wilsonCellSchwingerFamily L β a A M hA) (u : Filter I) S ∧
        (∀ w (φ : Test 0), S 0 w φ = φ (fun j => Fin.elim0 j)) ∧
        (∀ n w φ t, S n w φ = S n w (translationTest n t φ)) ∧
        ∀ n w (φ : Test n), ‖S n w φ‖ ≤
          ((if n = 0 then 1 else M n : ℝ≥0) : ℝ) * ∫ x, ‖φ x‖ := by
  obtain ⟨u, hu, S, hconv, hbound⟩ := boundedCorrelationTemperedFamily_tight l
    (fun i n w => finiteWilsonCellCorrelation (β i) (a i) (A i) n w)
    (fun n _ => if n = 0 then 1 else M n)
    (fun i => measurable_finiteWilsonCellCorrelation (β i) (a i) (A i))
    (finiteWilsonUniformCorrelationBound L β a A M hA)
  change PointwiseScaleConvergence (wilsonCellSchwingerFamily L β a A M hA)
    (u : Filter I) S at hconv
  refine ⟨u, hu, S, hconv, ?_, ?_, ?_⟩
  · intro w φ
    apply tendsto_nhds_unique (eval_limit hconv 0 w φ)
    simp_rw [wilsonCellSchwingerFamily_orderZero]
    exact tendsto_const_nhds
  · apply translation_recovery hconv
    intro n w φ t
    exact (wilsonCellSchwingerFamily_translationDefect_tendsto L β a ha hpos A hAm hcov M hA n w φ t).mono_left hu
  · intro n w φ
    have h := hbound n w φ
    change ‖S n w φ‖ ≤ ((if n = 0 then 1 else M n : ℝ≥0) : ℝ) * ‖φ.toLp 1 volume‖ at h
    rwa [SchwartzMap.norm_toLp_one] at h

private theorem normalizedWilsonCellMoments {I : Type*} {N : ℕ}
    (hN : 0 < N) (L : I → Fin 4 → ℕ) [∀ i μ, NeZero (L i μ)] (β : I → ℝ) :
    UniformWilsonCellMoments (N := N) L β
      (fun (_i : I) (_ : Unit) z U => normalizedPlaquetteTraceAtCell z U) (fun _ => 1) := by
  intro i n hn w z
  let μ := wilsonMeasure N (L i) (β i)
  let f (U : GaugeConfig N (L i)) : ℝ := ‖normalizedPlaquetteTraceAtCell z U‖ ^ n
  have hf : Continuous f := (continuous_normalizedPlaquetteTraceAtCell z).norm.pow n
  have hf0 (U : GaugeConfig N (L i)) : 0 ≤ f U := pow_nonneg (norm_nonneg _) _
  have hf1 (U : GaugeConfig N (L i)) : f U ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (normalizedPlaquetteTraceAtCell_nonexpansive hN z U)
  have hI : Integrable f μ :=
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ fun U =>
      (Real.norm_of_nonneg (hf0 U)).symm ▸ hf1 U)
  refine ⟨hI, ?_⟩
  simpa [μ, Measure.real_def] using integral_mono hI (integrable_const (1 : ℝ)) hf1

/-- The canonical finite-Wilson cell family of the (0,1)-plaquette trace. -/
noncomputable def normalizedWilsonCellSchwingerFamily {I : Type*} {N : ℕ}
    (hN : 0 < N) (L : I → Fin 4 → ℕ) [∀ i μ, NeZero (L i μ)] (β a : I → ℝ) :
    I → Family Unit :=
  wilsonCellSchwingerFamily (N := N) L β a
    (fun _ _ z U => normalizedPlaquetteTraceAtCell z U) (fun _ => 1)
    (normalizedWilsonCellMoments hN L β)

/-- Unconditional model witness: for every positive rank and every varying finite
SU(N) Wilson torus/coupling, the gauge-invariant normalized plaquette trace has
common weak limit families on suitable refinements as the positive mesh shrinks.
No hypothesis about the bare coupling or the physical side lengths is needed
for compactness and translations alone; all cutoff conditions along the original
filter remain valid on the refinement. -/
theorem exists_normalizedWilsonCellSchwinger_translationInvariant_limit
    {I : Type*} {N : ℕ} (hN : 0 < N) (l : Filter I) [l.NeBot]
    (L : I → Fin 4 → ℕ) [∀ i μ, NeZero (L i μ)] (β a : I → ℝ)
    (ha : Tendsto a l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < a i) :
    ∃ u : Ultrafilter I, (u : Filter I) ≤ l ∧
      ∃ S : Family Unit,
        PointwiseScaleConvergence (normalizedWilsonCellSchwingerFamily hN L β a) (u : Filter I) S ∧
        (∀ w (φ : Test 0), S 0 w φ = φ (fun j => Fin.elim0 j)) ∧
        (∀ n w φ t, S n w φ = S n w (translationTest n t φ)) ∧
        ∀ n w (φ : Test n), ‖S n w φ‖ ≤ ∫ x, ‖φ x‖ := by
  obtain ⟨u, hu, S, hconv, hZ, ht, hb⟩ :=
    exists_wilsonCellSchwinger_translationInvariant_limit (N := N) l L β a ha hpos
      (fun _ (_ : Unit) z U => normalizedPlaquetteTraceAtCell z U)
      (fun _ _ z => (continuous_normalizedPlaquetteTraceAtCell z).measurable)
      (fun _ _ z k U => normalizedPlaquetteTraceAtCell_translation z k U)
      (fun _ => 1) (normalizedWilsonCellMoments hN L β)
  refine ⟨u, hu, S, hconv, hZ, ht, ?_⟩
  intro n w φ
  simpa using hb n w φ

end

end TruthMines.Core.MeasureTheory.GaugeTheory
