module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SpacetimeTranslation
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Theorem
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Statement.Physical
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
variable (hμ : IsEvenTimePeriodicLimit N β μ)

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
