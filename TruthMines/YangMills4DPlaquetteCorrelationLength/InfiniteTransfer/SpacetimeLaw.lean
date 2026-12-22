module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SpacetimeTranslation
public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Theorem
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteWilsonTranslation
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Spatial translations on the actual infinite-volume Wilson Hilbert space

Use the original finite-torus invariance under *all* translations and weak convergence;
spatial stationarity of the limiting law is not postulated. The gauge-invariant
future space is preserved in both directions, so the OS-quotient maps are unitaries.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}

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

theorem spatialUnitary_localQ (a : Fin 3 → ℤ) (F : futureObservables (SUN N)) :
    spatialUnitary hμ a (localQ hμ F) = localQ hμ (spatialObservable a F) :=
  (spatialObservableEquiv (G := SUN N) a).extendOfIsometry_eq (localQ hμ) (localQ hμ)
    (denseRange_localQ hμ) (denseRange_localQ hμ) (localQ_spatial_norm hμ a) F

theorem spatialUnitary_zero (x : (measureData hμ).space.PhysicalHilbert) :
    spatialUnitary hμ 0 x = x := by
  refine (denseRange_localQ hμ).induction_on (p := fun y => spatialUnitary hμ 0 y = y) x
    (isClosed_eq (spatialUnitary hμ 0).continuous continuous_id) ?_
  intro F
  exact (spatialUnitary_localQ hμ 0 F).trans
    (congrArg (localQ hμ) (spatialObservable_zero F))

theorem spatialUnitary_add (a b : Fin 3 → ℤ) (x : (measureData hμ).space.PhysicalHilbert) :
    spatialUnitary hμ a (spatialUnitary hμ b x) = spatialUnitary hμ (a+b) x := by
  refine (denseRange_localQ hμ).induction_on
    (p := fun y => spatialUnitary hμ a (spatialUnitary hμ b y) = spatialUnitary hμ (a+b) y) x (isClosed_eq
      ((spatialUnitary hμ a).continuous.comp (spatialUnitary hμ b).continuous)
      (spatialUnitary hμ (a+b)).continuous) ?_
  intro F
  calc
    _ = spatialUnitary hμ a (localQ hμ (spatialObservable b F)) :=
      congrArg (spatialUnitary hμ a) (spatialUnitary_localQ hμ b F)
    _ = localQ hμ (spatialObservable a (spatialObservable b F)) :=
      spatialUnitary_localQ hμ a (spatialObservable b F)
    _ = localQ hμ (spatialObservable (a+b) F) :=
      congrArg (localQ hμ) (spatialObservable_add a b F)
    _ = _ := (spatialUnitary_localQ hμ (a+b) F).symm

theorem spatialUnitary_transfer (a : Fin 3 → ℤ) (x : (measureData hμ).space.PhysicalHilbert) :
    (measureStep hμ).forward.transfer (spatialUnitary hμ a x) =
      spatialUnitary hμ a ((measureStep hμ).forward.transfer x) := by
  refine (denseRange_localQ hμ).induction_on (p := fun y =>
    (measureStep hμ).forward.transfer (spatialUnitary hμ a y) =
      spatialUnitary hμ a ((measureStep hμ).forward.transfer y)) x (isClosed_eq
      ((measureStep hμ).forward.transfer.continuous.comp (spatialUnitary hμ a).continuous)
      ((spatialUnitary hμ a).continuous.comp (measureStep hμ).forward.transfer.continuous)) ?_
  intro F
  calc
    _ = (measureStep hμ).forward.transfer (localQ hμ (spatialObservable a F)) :=
      congrArg (measureStep hμ).forward.transfer (spatialUnitary_localQ hμ a F)
    _ = localQ hμ (forwardObservable 1 (spatialObservable a F)) :=
      transfer_localQ hμ (spatialObservable a F)
    _ = localQ hμ (spatialObservable a (forwardObservable 1 F)) :=
      congrArg (localQ hμ) (forward_spatialObservable 1 a F)
    _ = spatialUnitary hμ a (localQ hμ (forwardObservable 1 F)) :=
      (spatialUnitary_localQ hμ a (forwardObservable 1 F)).symm
    _ = _ := congrArg (spatialUnitary hμ a) (transfer_localQ hμ F).symm

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
