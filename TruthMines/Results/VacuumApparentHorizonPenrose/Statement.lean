module

public import TruthMines.Results.VacuumApparentHorizonPenrose.Statement.Defs

/-!
# Statements for Outermost MOTS Violating the Penrose Inequality in Pure Vacuum

Declares the 3 headline claims extracted verbatim from `Main.lean`.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Measure Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.Results.VacuumApparentHorizonPenrose

open TruthMines.VacuumApparentHorizonPenrose
open TruthMines.VacuumTrappedSurfaces

/-- The chosen-end convention, the global defining-function definition and
    the larger class allowing local inward supports give the same frontier. -/
def Claim.exists_vacuum_counterexample_with_local_frontier : Prop :=
  ∀ (_certificate : VacuumIntervalCertificate),
    ∃ (g k : Sym2Field3) (m_ADM : ℝ) (S_H : BoundingSurfaceP3),
      0 < m_ADM ∧
      IsCompleteTwoEndedAFVacuumData3 g k m_ADM 0 m_ADM ∧
      ContDiffOn ℝ (⊤ : ℕ∞) S_H.definingFn puncturedSpace3 ∧
      IsOutermostFutureMOTSP3 g k S_H ∧
      IsPathConnected S_H.carrier ∧
      SelectedEndRegion g k (closedSide S_H) ∧
      selectedTrappedRegion g k = closedSide S_H ∧
      S_H.carrier = puncturedSpace3 ∩ frontier (selectedTrappedRegion g k) ∧
      localTrappedRegion g k = closedSide S_H ∧
      S_H.carrier = puncturedSpace3 ∩ frontier (localTrappedRegion g k) ∧
      (∀ x ∈ S_H.carrier, 0 < surfaceTrace3 g k S_H.definingFn x) ∧
      (∀ x ∈ S_H.carrier,
        meanCurvature3 g S_H.definingFn x - surfaceTrace3 g k S_H.definingFn x < 0) ∧
      21 / 20 * (16 * Real.pi * m_ADM ^ 2) < riemannianSurfaceAreaP3 g S_H

/-- Reduction of the two-ended, zero-momentum, positive-trace counterexample
    to an interval certificate consisting of two finite polynomial chains. -/
def Claim.exists_pure_vacuum_outermost_mots_violating_penrose_inequality : Prop :=
  ∀ (_certificate : VacuumIntervalCertificate),
    ∃ (g k : Sym2Field3) (m_ADM : ℝ) (S_H : BoundingSurfaceP3),
      0 < m_ADM ∧
      IsCompleteTwoEndedAFVacuumData3 g k m_ADM 0 m_ADM ∧
      ContDiffOn ℝ (⊤ : ℕ∞) S_H.definingFn puncturedSpace3 ∧
      IsOutermostFutureMOTSP3 g k S_H ∧
      (∀ x ∈ S_H.carrier, 0 < surfaceTrace3 g k S_H.definingFn x) ∧
      (∀ x ∈ S_H.carrier,
        meanCurvature3 g S_H.definingFn x - surfaceTrace3 g k S_H.definingFn x < 0) ∧
      16 * Real.pi * m_ADM ^ 2 < riemannianSurfaceAreaP3 g S_H

/-- Under the same certified numerical obligations, the future-only inequality fails. -/
def Claim.pure_vacuum_apparent_horizon_penrose_conjecture_false : Prop :=
  ∀ (_certificate : VacuumIntervalCertificate),
    ¬ PureVacuumOutermostMOTSPenroseInequality

end TruthMines.Results.VacuumApparentHorizonPenrose
