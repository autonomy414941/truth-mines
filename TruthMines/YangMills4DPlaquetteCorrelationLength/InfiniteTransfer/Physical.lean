module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Positivity
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.DiscreteMeasure

/-!
# The Wilson OS measure and its one-step physical transfer

Positive-time L² vectors are precisely the image of the genuine finite-window
observables. Their completion after killing the OS radical is taken by the common Core
construction. The ambient group acts by actual measure-preserving integer shifts.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open TruthMines.Core.MeasureTheory.GaugeTheory

open MeasureTheory Filter
open TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {N : ℕ} {β : ℝ}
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

/-- Positivity of the transferred Wilson time-step derived from genuine link positivity,
not from self-adjointness or any fractional lattice time. -/
theorem wilson_transfer_positive (hβ : 0 ≤ β) : (measureStep hμ).forward.transfer.IsPositive := by
  apply (measureStep hμ).isPositive_transfer_of_shifted_form
  rintro ⟨v, F, rfl⟩
  have h := observableL2_pair_integral μ reflectedEquiv (translation 1)
    (limit_preserves_reflection hμ) (limit_preserves_translate hμ 1) F F
  rw [show (∫ x, star (observableL2 μ F ((measureData hμ).reflection x)) *
      observableL2 μ F ((measureStep hμ).shift x) ∂(μ : Measure (InfiniteGaugeConfig N))) =
      ∫ x, star (F.val (reflection x)) * F.val (translate 1 x) ∂(μ : Measure (InfiniteGaugeConfig N)) from h]
  exact limit_link_oneStep_nonneg hμ hβ F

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

theorem transfer_localQ (F : futureObservables (SUN N)) :
    (measureStep hμ).forward.transfer (localQ hμ F) = localQ hμ (forwardObservable 1 F) :=
  ((measureStep hμ).forward.transfer_q ((observableL2 μ).rangeRestrict F)).trans
    (congrArg (measureData hμ).space.q (Subtype.ext (koopman_observableL2 hμ 1 F)))

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
