module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Operations on continuous paths

Brownian scaling, the shift by a time, and stopping, as measurable maps of the space `C(ℝ≥0, ℝ)` of
continuous paths, and the fact that a finite measure on this space is determined by its
finite-dimensional laws.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The path which is equal to `U` up to time `s` and constant after time `s`. -/
def stopPath (s : ℝ≥0) (U : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun t ↦ U (min t s), by fun_prop⟩

@[simp]
theorem stopPath_apply (s : ℝ≥0) (U : C(ℝ≥0, ℝ)) (t : ℝ≥0) : stopPath s U t = U (min t s) := rfl

/-- The increments of `U` after time `s`: the path `t ↦ U (s + t) - U s`. -/
def shiftPath (s : ℝ≥0) (U : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun t ↦ U (s + t) - U s, by fun_prop⟩

@[simp]
theorem shiftPath_apply (s : ℝ≥0) (U : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    shiftPath s U t = U (s + t) - U s := rfl

/-- Brownian scaling: the path `t ↦ a U (t / a ^ 2)`. -/
noncomputable def scalePath (a : ℝ≥0) (U : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ a * U (t / a ^ 2), by fun_prop⟩

@[simp]
theorem scalePath_apply (a : ℝ≥0) (U : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    scalePath a U t = a * U (t / a ^ 2) := rfl

theorem measurable_stopPath (s : ℝ≥0) : Measurable (stopPath s) :=
  ContinuousMap.measurable_iff_eval.2 fun _ ↦ ContinuousMap.measurable_eval _

theorem measurable_shiftPath (s : ℝ≥0) : Measurable (shiftPath s) :=
  ContinuousMap.measurable_iff_eval.2 fun _ ↦
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)

theorem measurable_scalePath (a : ℝ≥0) : Measurable (scalePath a) :=
  ContinuousMap.measurable_iff_eval.2 fun _ ↦ (ContinuousMap.measurable_eval _).const_mul _

theorem measurable_restrict_continuousMap (I : Finset ℝ≥0) :
    Measurable fun f : C(ℝ≥0, ℝ) ↦ I.restrict (f ·) :=
  Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _

/-- A finite measure on `C(ℝ≥0, ℝ)` is determined by its finite-dimensional laws. -/
theorem measure_continuousMap_ext {μ ν : Measure C(ℝ≥0, ℝ)} [IsFiniteMeasure μ]
    (h : ∀ I : Finset ℝ≥0, μ.map (fun f ↦ I.restrict (f ·)) =
      ν.map (fun f ↦ I.restrict (f ·))) :
    μ = ν := by
  have hm : Measurable fun (f : C(ℝ≥0, ℝ)) (t : ℝ≥0) ↦ f t :=
    Measurable.of_eval ContinuousMap.measurable_eval
  have h1 : μ.map (fun f t ↦ f t) = ν.map (fun f t ↦ f t) := by
    have hμ := isProjectiveLimit_map (P := μ) hm.aemeasurable
    have hν := isProjectiveLimit_map (P := ν) hm.aemeasurable
    have : (fun I : Finset ℝ≥0 ↦ μ.map fun f ↦ I.restrict (f ·)) =
      fun I : Finset ℝ≥0 ↦ ν.map fun f ↦ I.restrict (f ·) := funext h
    rw [this] at hμ
    have (I : Finset ℝ≥0) : IsFiniteMeasure (ν.map fun f ↦ I.restrict (f ·)) := by
      rw [← h I]
      infer_instance
    exact hμ.unique hν
  have h2 : (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ≥0, ℝ)) ≤
      MeasurableSpace.comap (fun (f : C(ℝ≥0, ℝ)) (t : ℝ≥0) ↦ f t) inferInstance := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    refine iSup_le fun t ↦ ?_
    rw [← measurable_iff_comap_le]
    exact (measurable_pi_apply t).comp (comap_measurable _)
  ext s hs
  obtain ⟨A, hA, rfl⟩ := h2 s hs
  rw [← Measure.map_apply hm hA, h1, Measure.map_apply hm hA]

end TruthMines.Core.Probability.StatMech
