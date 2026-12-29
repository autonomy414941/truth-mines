/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.AngularInversion
public import TruthMines.Results.TripleProductBasic.PeriodLevels

/-!
# Normalized free-coordinate measures and truncated integrals
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

@[expose] public def law (x : Base) : Measure (Free v) :=
  Q v (-(size x.b : ℤ)) • (freeMeasure v).restrict (rectangle v x.b)

public lemma probability (x : Base) : IsProbabilityMeasure (law v x) := by
  rw [isProbabilityMeasure_iff,law,Measure.smul_apply,Measure.restrict_apply_univ,
    rectangle_mass,smul_eq_mul,← Q_add,show widthSum x.b = (size x.b : ℤ) by simp [widthSum,size],
    neg_add_cancel,Q_zero]

public lemma box_ae (x : Base) : ∀ᵐ c ∂law v x, c ∈ rectangle v x.b := by
  rw [ae_iff,law,Measure.smul_apply,smul_eq_mul,
    ae_iff.mp (ae_restrict_mem (μ := freeMeasure v) (rectangle_measurable v x.b)),mul_zero]

@[expose] public def cumulative (x : Base) (n : ℤ) (h : Free v → ℂ) : ℂ :=
  ∫ c in window v x 1 n, h c ∂law v x

variable {v} (x : Base) (n : ℤ) (h : Free v → ℂ)

public lemma cumulative_indicator :
    cumulative v x n h = q v ^ (-(size x.b : ℤ)) *
    ∫ c in window v x 1 n, (rectangle v x.b).indicator h c ∂freeMeasure v := by
  rw [cumulative,law,Measure.restrict_smul,integral_smul_measure,Complex.real_smul,Q_complex,
    setIntegral_indicator (rectangle_measurable v _),Measure.restrict_restrict
    (window_clopen v x 1 n).isClosed.measurableSet]

public lemma cumulative_tail (hn : upperBound x ≤ n) :
    cumulative v x n h = ∫ c, h c ∂law v x := by
  rw [cumulative,← integral_indicator (window_clopen v x 1 n).isClosed.measurableSet]
  exact integral_congr_ae ((box_ae v x).mono fun _ he =>
    Set.indicator_of_mem (window_max v x 1 hn he) h)

variable (ξ : Scale v)

public lemma cumulative_step
    (hi : Integrable ((rectangle v x.b).indicator h) (freeMeasure v))
    (hu : ∀ (z : Angular v) c, (rectangle v x.b).indicator h (unitChange v z 1 c) =
      (rectangle v x.b).indicator h c) :
    q v * cumulative v x n h - cumulative v x (n+1) h =
      (q v - 1) * (q v ^ (-(size x.b : ℤ)) *
        waveIntegral v ξ x n ((rectangle v x.b).indicator h)) := by
  rw [cumulative_indicator,cumulative_indicator,mul_left_comm,← mul_sub,
    invert_wave ξ x n hi hu,mul_left_comm (q v ^ _)]

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
