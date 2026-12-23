module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Multiplication by continuous functions on L²

This is the common Hölder multiplier used for spectral models and for
physical gauge-invariant spatial observables. Compactness bounds the
continuous multiplier; no metric structure on the configuration space
enters the construction or the representative formulas.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader

open _root_.MeasureTheory
open scoped ENNReal

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Multiplication on L² by an actual bounded continuous function. -/
def continuousL2Multiplier (ν : Measure K) [IsFiniteMeasure ν] (g : C(K, ℂ)) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL ν ∞ 2 2 (ContinuousMap.toLp ∞ ν ℂ g)

theorem continuousL2Multiplier_ae (ν : Measure K) [IsFiniteMeasure ν]
    (g : C(K, ℂ)) (f : Lp ℂ 2 ν) :
    continuousL2Multiplier ν g f =ᵐ[ν] (fun p => g p * f p) := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder
    (r := 2) (ContinuousMap.toLp ∞ ν ℂ g) f, ContinuousMap.coeFn_toLp (p := ∞) ν (𝕜 := ℂ) g]
    with p hp hg
  exact hp.trans (congrArg (· * f p) hg)

/-- Multiplication on L² really multiplies representatives of continuous tests. -/
theorem continuousL2Multiplier_toLp (ν : Measure K) [IsFiniteMeasure ν] (g h : C(K, ℂ)) :
    continuousL2Multiplier ν g (ContinuousMap.toLp 2 ν ℂ h) = ContinuousMap.toLp 2 ν ℂ (g*h) := by
  apply Lp.ext
  filter_upwards [continuousL2Multiplier_ae ν g (ContinuousMap.toLp 2 ν ℂ h),
    ContinuousMap.coeFn_toLp (p := 2) ν (𝕜 := ℂ) h,
    ContinuousMap.coeFn_toLp (p := 2) ν (𝕜 := ℂ) (g*h)] with p hm hh hk
  exact hm.trans ((congrArg (g p * ·) hh).trans hk.symm)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader
