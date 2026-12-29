module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteWilsonTranslation
public import TruthMines.Core.MeasureTheory.GaugeTheory.FutureObservables
public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionGeometry
public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionPositivity
public import TruthMines.Core.MeasureTheory.GaugeTheory.OSReflectionPositivity
public import TruthMines.Core.MeasureTheory.GaugeTheory.SpacetimeTranslation
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonExpectationReal
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.DiscreteMeasure
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Statement.Periodic

/-!
# Infinite-volume Wilson OS space, transfer step, and spatial translations

Minimal verbatim definitions and supporting lemmas extracted from `PeriodicInfiniteVolumeLimit`,
`InfiniteTransfer.Geometry`, `InfiniteTransfer.Observables`, `InfiniteTransfer.LimitLaw`,
`InfiniteTransfer.Positivity`, `InfiniteTransfer.Physical`, and `InfiniteTransfer.SpacetimeLaw`
so downstream `Statement` files (`YangMills4DPlaquetteCorrelationLength.Statement` and
`LatticeSpectralCondition.Statement`) reference the exact original constants without duplication.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory

theorem integral_wilsonPeriodicProbMeasure {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {F : InfiniteGaugeConfig N → ℝ} (hF : Continuous F) :
    ∫ ω, F ω ∂(wilsonPeriodicProbMeasure N L β : Measure (InfiniteGaugeConfig N)) =
      wilsonExpectation N L β (fun U => F (periodicLiftConfig U)) := by
  change ∫ ω, F ω ∂((wilsonMeasure N L β).map periodicLiftConfig) = _
  rw [integral_map continuous_periodicLiftConfig.aemeasurable hF.aestronglyMeasurable,
    integral_wilsonMeasure]

end TruthMines.YangMills4DPlaquetteCorrelationLength

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open MeasureTheory Filter
open scoped Topology ENNReal

variable {N : ℕ}

theorem lift_timeSite (L : Fin 4 → ℕ) (j : ℤ) (x : SiteZ4) :
    periodicLiftSite L (timeSite j x) = timeShiftSite (j : ZMod (L 0)) (periodicLiftSite L x) := by
  ext i
  by_cases h : i = 0
  · subst h; simp [timeSite, periodicLiftSite, timeShiftSite]
  · simp [timeSite, periodicLiftSite, timeShiftSite, Function.update_of_ne h]

theorem lift_reflectSite (L : Fin 4 → ℕ) (x : SiteZ4) :
    periodicLiftSite L (reflectSite x) = siteReflect (periodicLiftSite L x) := by
  ext i
  by_cases h : i = 0
  · subst h; simp [reflectSite, periodicLiftSite, siteReflect]
  · simp [reflectSite, periodicLiftSite, siteReflect, Function.update_of_ne h]

theorem translate_lift {L : Fin 4 → ℕ} (j : ℤ) (U : GaugeConfig N L) :
    translate j (periodicLiftConfig U) = periodicLiftConfig (timeShiftConfig (j : ZMod (L 0)) U) := by
  funext e
  change U (periodicLiftSite L (timeSite j e.1),e.2) =
    timeShiftConfig (j : ZMod (L 0)) U (periodicLiftSite L e.1,e.2)
  rw [timeShiftConfig_apply, lift_timeSite]

theorem reflection_lift {L : Fin 4 → ℕ} (U : GaugeConfig N L) :
    reflection (periodicLiftConfig U) = periodicLiftConfig (siteReflectConfig U) := by
  funext e
  by_cases h : e.2 = 0
  · have hsite : periodicLiftSite L (timeSite (-1) (reflectSite e.1)) =
        siteReflectShift (periodicLiftSite L e.1) := by
      rw [lift_timeSite, lift_reflectSite]
      ext i
      by_cases hi : i = 0
      · subst hi; simp [timeShiftSite, siteReflect, siteReflectShift, sub_eq_add_neg]
      · simp [timeShiftSite, siteReflect, siteReflectShift, Function.update_of_ne hi]
    simp [reflection, periodicLiftConfig, siteReflectConfig, reflectPartnerLink, h, hsite]
  · simp [reflection, periodicLiftConfig, siteReflectConfig, reflectPartnerLink, h, lift_reflectSite]


/-- Integer representatives in a positive time window do not wrap around a larger torus. -/
theorem period_time_val {l : ℕ} [NeZero l] {t : ℤ} (ht : 0 ≤ t) (hl : t < l) :
    ((t : ZMod l).val : ℤ) = t := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt ht hl]

/-- Pullback of an infinite-time-window observable to a sufficiently large even torus
has exactly the existing site-reflection support hypothesis. -/
theorem site_support_lift {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] {M b : ℕ}
    (heven : L 0 = 2*M) (hbM : b < M) {F : InfiniteGaugeConfig N → ℂ}
    (hF : DependsOnWindow 0 b F) (u v : GaugeConfig N L)
    (h : ∀ e : Link4D L, IsClosedPosHalfLink M e → u e = v e) :
    F (periodicLiftConfig u) = F (periodicLiftConfig v) := by
  apply hF
  intro e h0 hb
  apply h
  have hval := period_time_val (l := L 0) h0 (by omega : e.1 0 < (L 0 : ℤ))
  change (if e.2 = 0 then ((e.1 0 : ZMod (L 0)).val < M)
    else ((e.1 0 : ZMod (L 0)).val ≤ M))
  split <;> omega


theorem integral_periodic_complex {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] (β : ℝ)
    {F : InfiniteGaugeConfig N → ℂ} (hF : Continuous F) :
    ∫ ω, F ω ∂(wilsonPeriodicProbMeasure N L β : Measure (InfiniteGaugeConfig N)) =
      wilsonExpectationC N L β (fun U => F (periodicLiftConfig U)) := by
  change ∫ ω, F ω ∂((wilsonMeasure N L β).map periodicLiftConfig) = _
  rw [integral_map continuous_periodicLiftConfig.aemeasurable hF.aestronglyMeasurable,
    integral_wilsonMeasure_complex]

/-- Reflection as an invariance of normalized real expectation, before taking a weak limit. -/
theorem wilsonExpectation_siteReflect {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] (β : ℝ)
    (f : GaugeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => f (siteReflectConfig U)) = wilsonExpectation N L β f :=
  wilsonExpectation_comp_siteReflect β f

/-- Time symmetries of every finite-periodic Wilson expectation survive in each weak limit. -/
theorem limit_preserves_of_periodic_invariance {β : ℝ}
    {μ : ProbabilityMeasure (InfiniteGaugeConfig N)} (hμ : IsEvenTimePeriodicLimit N β μ)
    (σ : InfiniteGaugeConfig N → InfiniteGaugeConfig N) (hσ : Continuous σ)
    (hfinite : ∀ (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] (f : BoundedContinuousFunction (InfiniteGaugeConfig N) ℝ),
      wilsonExpectation N L β (fun U => f (σ (periodicLiftConfig U))) =
        wilsonExpectation N L β (fun U => f (periodicLiftConfig U))) :
    MeasurePreserving σ (μ : Measure _) μ := by
  refine ⟨hσ.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map hσ.aemeasurable f.continuous.aestronglyMeasurable]
  obtain ⟨L, M, hpos, _heven, _hgrows, hlim⟩ := hμ
  let ν (k : ℕ) := @wilsonPeriodicProbMeasure N (L k) (hpos k) β
  let g : BoundedContinuousFunction (InfiniteGaugeConfig N) ℝ := BoundedContinuousFunction.mkOfCompact ⟨f ∘ σ, f.continuous.comp hσ⟩
  have hf := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f
  have hg := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim g
  have heq (k : ℕ) : (∫ x, g x ∂(ν k : Measure _)) = ∫ x, f x ∂(ν k : Measure _) := by
    let : ∀ i, NeZero (L k i) := hpos k
    rw [show ν k = wilsonPeriodicProbMeasure N (L k) β from rfl,
      integral_wilsonPeriodicProbMeasure β g.continuous,
      integral_wilsonPeriodicProbMeasure β f.continuous]
    exact hfinite (L k) f
  exact tendsto_nhds_unique (hg.congr' (Filter.Eventually.of_forall heq)) hf

theorem limit_preserves_translate {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) (j : ℤ) :
    MeasurePreserving (translation (G := SUN N) j) (μ : Measure _) μ := by
  apply limit_preserves_of_periodic_invariance hμ _ (continuous_translate j)
  intro L _ f
  simp_rw [translate_lift]
  exact wilsonExpectation_timeShiftConfig β (j : ZMod (L 0)) (fun ω => f (periodicLiftConfig ω))

theorem limit_preserves_reflection {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) :
    MeasurePreserving (reflectedEquiv (G := SUN N)) (μ : Measure _) μ := by
  apply limit_preserves_of_periodic_invariance hμ _ continuous_reflection
  intro L _ f
  simp_rw [reflection_lift]
  exact wilsonExpectation_siteReflect β (fun ω => f (periodicLiftConfig ω))


section Positivity

variable {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}

/-- A bounded continuous test that is positive on all sufficiently long even time circles
retains its inequality for every one of the actual weak Wilson limits. -/
theorem limit_test_re_nonneg (hμ : IsEvenTimePeriodicLimit N β μ)
    {G : InfiniteGaugeConfig N → ℂ} (hG : Continuous G) (threshold : ℕ)
    (hfinite : ∀ (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] (M : ℕ), L 0 = 2*M →
      threshold ≤ M → 0 ≤ (wilsonExpectationC N L β (fun U => G (periodicLiftConfig U))).re) :
    0 ≤ (∫ ω, G ω ∂(μ : Measure _)).re := by
  obtain ⟨L, M, hpos, heven, hdiv, hlim⟩ := hμ
  let g : BoundedContinuousFunction (InfiniteGaugeConfig N) ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨G, hG⟩
  have hg := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim g
  have hre := (Complex.continuous_re.tendsto _).comp hg
  apply ge_of_tendsto hre
  filter_upwards [(hdiv 0).eventually_ge_atTop (2*threshold)] with k hk
  let : ∀ i, NeZero (L k i) := hpos k
  change 0 ≤ (∫ ω, G ω ∂(wilsonPeriodicProbMeasure N (L k) β : Measure _)).re
  rw [integral_periodic_complex β hG]
  exact hfinite (L k) (M k) (heven k) (by have := heven k; omega)

/-- Site reflection positivity for all continuous gauge-invariant positive-time windows
of the infinite Wilson lattice; no exponential cluster bound or chosen sequence of boxes. -/
theorem limit_site_nonneg (hμ : IsEvenTimePeriodicLimit N β μ) (F : futureObservables (SUN N)) :
    0 ≤ (∫ ω, star (F.val (reflection ω)) * F.val ω ∂(μ : Measure _)).re := by
  obtain ⟨b, hb⟩ := F.property.2
  apply limit_test_re_nonneg hμ ((F.val.continuous.comp continuous_reflection).star.mul F.val.continuous) (b+1)
  intro L _ M heven hlen
  have h := (wilsonExpectationC_siteReflect_pos heven β (F.val.continuous.comp continuous_periodicLiftConfig)
    (site_support_lift heven (by omega) hb)).2
  change 0 ≤ (wilsonExpectationC N L β (fun U =>
    star (F.val (reflection (periodicLiftConfig U))) * F.val (periodicLiftConfig U))).re
  simp_rw [reflection_lift]
  exact h


end Positivity

section Physical

variable {β : ℝ}
variable (μ : ProbabilityMeasure (InfiniteGaugeConfig N))

/-- Embed actual continuous positive-time observables as ordinary L² equivalence classes. -/
def observableL2 : futureObservables (SUN N) →ₗ[ℂ] Lp ℂ 2 (μ : Measure (InfiniteGaugeConfig N)) :=
  (ContinuousMap.toLp 2 (μ : Measure (InfiniteGaugeConfig N)) ℂ).toLinearMap.comp (futureObservables (SUN N)).subtype

theorem observableL2_ae (F : futureObservables (SUN N)) :
    observableL2 μ F =ᵐ[(μ : Measure (InfiniteGaugeConfig N))] F.val :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (μ := (μ : Measure (InfiniteGaugeConfig N))) F.val

/-- Representatives may be evaluated after either of two actual measure-preserving maps.
This respects the a.e. quotient, including for the reflected and time-shifted factors. -/
theorem observableL2_pair_integral (a b : InfiniteGaugeConfig N → InfiniteGaugeConfig N)
    (ha : MeasurePreserving a (μ : Measure (InfiniteGaugeConfig N)) μ) (hb : MeasurePreserving b (μ : Measure (InfiniteGaugeConfig N)) μ)
    (F G : futureObservables (SUN N)) :
    (∫ x, star (observableL2 μ F (a x)) * observableL2 μ G (b x) ∂(μ : Measure (InfiniteGaugeConfig N))) =
      ∫ x, star (F.val (a x)) * G.val (b x) ∂(μ : Measure (InfiniteGaugeConfig N)) := by
  apply integral_congr_ae
  filter_upwards [ha.quasiMeasurePreserving.tendsto_ae.eventually (observableL2_ae μ F),
    hb.quasiMeasurePreserving.tendsto_ae.eventually (observableL2_ae μ G)] with x hx hy
  rw [hx, hy]

variable {μ} (hμ : IsEvenTimePeriodicLimit N β μ)

/-- The genuine Wilson limit as a Core reflection-positive measure, with no extra
positivity assumption. -/
def measureData : ReflectionPositiveMeasure (μ : Measure (InfiniteGaugeConfig N)) where
  reflection := reflectedEquiv
  measure_reflection := limit_preserves_reflection hμ
  involutive := reflection_involutive
  positive := (observableL2 μ).range
  nonnegative := by
    rintro ⟨v, F, rfl⟩
    have h := observableL2_pair_integral μ reflectedEquiv id (limit_preserves_reflection hμ)
      (MeasurePreserving.id _) F F
    change 0 ≤ (∫ x, star (observableL2 μ F (reflectedEquiv x)) * observableL2 μ F (id x) ∂(μ : Measure (InfiniteGaugeConfig N))).re
    rw [h]
    exact limit_site_nonneg hμ F

/-- The actual Koopman translation is the translated continuous observable in L². -/
theorem koopman_observableL2 (n : ℕ) (F : futureObservables (SUN N)) :
    Lp.compMeasurePreserving (translation (n : ℤ)) (limit_preserves_translate hμ n) (observableL2 μ F) =
      observableL2 μ (forwardObservable n F) := by
  apply Lp.ext
  have ht := limit_preserves_translate hμ (n : ℤ)
  filter_upwards [Lp.coeFn_compMeasurePreserving (observableL2 μ F) ht,
    ht.quasiMeasurePreserving.tendsto_ae.eventually (observableL2_ae μ F),
    observableL2_ae μ (forwardObservable n F)] with x h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

/-- Integer time on the limit preserves the full positive-time observable image; contrast
the lack of this invariance on a finite time circle. -/
def measureStep : (measureData hμ).Step where
  shift := translation 1
  preserves_measure := limit_preserves_translate hμ 1
  reverses := translate_reflection 1
  preserves_future := by
    rintro _ ⟨F, rfl⟩
    exact ⟨forwardObservable 1 F, (koopman_observableL2 hμ 1 F).symm⟩


/-- The physical map is the composite of the actual L² image and the existing OS projection. -/
def localQ : futureObservables (SUN N) →ₗ[ℂ] (measureData hμ).space.PhysicalHilbert :=
  (measureData hμ).space.q.comp (observableL2 μ).rangeRestrict

theorem denseRange_localQ : DenseRange (localQ hμ) := by
  have hs : Function.Surjective (observableL2 μ).rangeRestrict :=
    fun ⟨v, F, hF⟩ => ⟨F, Subtype.ext hF⟩
  exact (FormDomain.denseRange_quantize (measureData hμ).space.form).comp hs.denseRange (measureData hμ).space.qL.continuous

theorem localQ_inner (F G : futureObservables (SUN N)) :
    inner ℂ (localQ hμ F) (localQ hμ G) =
      ∫ x, star (F.val (reflection x)) * G.val x ∂(μ : Measure (InfiniteGaugeConfig N)) :=
  ((measureData hμ).inner_q ((observableL2 μ).rangeRestrict F) ((observableL2 μ).rangeRestrict G)).trans
    (observableL2_pair_integral μ reflectedEquiv id (limit_preserves_reflection hμ)
      (MeasurePreserving.id _) F G)


end Physical

section Spacetime

variable {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}

theorem periodicLiftSite_add_displacement (L : Fin 4 → ℕ) (x a : SiteZ4) :
    periodicLiftSite L (x+a) = periodicLiftSite L x + periodicLiftSite L a := by
  funext i
  simp [periodicLiftSite]

theorem latticeTranslate_lift {L : Fin 4 → ℕ} (d : SiteZ4) (U : GaugeConfig N L) :
    latticeTranslate d (periodicLiftConfig U) =
      periodicLiftConfig (translateConfig (periodicLiftSite L d) U) := by
  funext e
  change U (periodicLiftSite L (e.1+d), e.2) =
    U (periodicLiftSite L e.1 + periodicLiftSite L d, e.2)
  rw [periodicLiftSite_add_displacement]

variable (hμ : IsEvenTimePeriodicLimit N β μ)

include hμ in
/-- All four lattice translations preserve every genuine periodic weak limit. -/
theorem limit_preserves_latticeTranslate (d : SiteZ4) :
    MeasurePreserving (latticeTranslate (G := SUN N) d) (μ : Measure _) μ := by
  apply limit_preserves_of_periodic_invariance hμ _ (continuous_latticeTranslate d)
  intro L _ f
  simp_rw [latticeTranslate_lift]
  exact wilsonExpectation_translateConfig β (periodicLiftSite L d)
    (f.continuous.comp continuous_periodicLiftConfig)

/-- Spatial translation preserves the original reflected scalar product before descent. -/
theorem localQ_spatial_inner (a : Fin 3 → ℤ) (F G : futureObservables (SUN N)) :
    inner ℂ (localQ hμ (spatialObservable a F)) (localQ hμ (spatialObservable a G)) =
      inner ℂ (localQ hμ F) (localQ hμ G) := by
  let p : InfiniteGaugeConfig N → ℂ := fun ω => star (F.val (reflection ω)) * G.val ω
  have hp : Continuous p := (F.val.continuous.comp continuous_reflection).star.mul G.val.continuous
  have h := limit_preserves_latticeTranslate hμ (spatialOffset a)
  calc
    _ = ∫ ω, p (latticeTranslate (spatialOffset a) ω) ∂(μ : Measure _) := by
      rw [localQ_inner]
      apply integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      change star (F.val (latticeTranslate (spatialOffset a) (reflection ω))) * _ = _
      rw [spatialTranslate_reflection]
      rfl
    _ = ∫ ω, p ω ∂((μ : Measure (InfiniteGaugeConfig N)).map
        (latticeTranslate (spatialOffset a))) :=
      (integral_map h.measurable.aemeasurable hp.aestronglyMeasurable).symm
    _ = ∫ ω, p ω ∂(μ : Measure _) := by rw [h.map_eq]
    _ = _ := (localQ_inner hμ F G).symm

theorem localQ_spatial_norm (a : Fin 3 → ℤ) (F : futureObservables (SUN N)) :
    ‖localQ hμ (spatialObservable a F)‖ = ‖localQ hμ F‖ := by
  have hr := congrArg Complex.re (localQ_spatial_inner hμ a F F)
  have hs : ‖localQ hμ (spatialObservable a F)‖^2 = ‖localQ hμ F‖^2 :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans
      (hr.trans (inner_self_eq_norm_sq (𝕜 := ℂ) _))
  nlinarith [norm_nonneg (localQ hμ (spatialObservable a F)), norm_nonneg (localQ hμ F)]

/-- The actual spatial translation unitary on the same physical Hilbert space as the transfer. -/
def spatialUnitary (a : Fin 3 → ℤ) :
    (measureData hμ).space.PhysicalHilbert ≃ₗᵢ[ℂ] (measureData hμ).space.PhysicalHilbert :=
  (spatialObservableEquiv (G := SUN N) a).extendOfIsometry (localQ hμ) (localQ hμ)
    (denseRange_localQ hμ) (denseRange_localQ hμ) (localQ_spatial_norm hμ a)


end Spacetime

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
