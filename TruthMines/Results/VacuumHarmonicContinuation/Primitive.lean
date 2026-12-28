module

public import TruthMines.Results.VacuumHarmonicContinuation.PastCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A primitive regular up to the initial time -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Past

def startValue (a : ℝ) (f : ℝ → ℝ) (s : ℝ) := f (max a s)

def primitive (a : ℝ) (f : ℝ → ℝ) (t : ℝ) := ∫ s in a..t, startValue a f s

variable {a t : ℝ} {f : ℝ → ℝ}

theorem start_cont (ha : a < 0) (hf : ContinuousOn f (Ico a 0)) :
    ContinuousOn (startValue a f) (Iio 0) :=
  hf.comp (f := fun s => max a s) (by fun_prop)
    (fun s hs => ⟨le_max_left _ _,max_lt ha hs⟩)

theorem primitive_deriv (ha : a < 0) (hf : ContinuousOn f (Ico a 0)) (ht : t < 0) :
    HasDerivAt (primitive a f) (startValue a f t) t := by
  have hc := start_cont ha hf
  have he : uIcc a t ⊆ Iio 0 := fun _ h => lt_of_le_of_lt h.2 (max_lt ha ht)
  exact intervalIntegral.integral_hasDerivAt_right (hc.mono he).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Iio _ ht)
    (hc.continuousAt (Iio_mem_nhds ht))

theorem primitive_smooth (ha : a < 0) (hf : ContinuousOn f (Ico a 0)) :
    ContDiffOn ℝ 1 (primitive a f) (Iio 0) := by
  rw [show (1 : ℕ∞ω) = 0+1 from (zero_add _).symm,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
  refine ⟨fun t ht => (primitive_deriv ha hf ht).differentiableAt.differentiableWithinAt,
    by simp,?_⟩
  rw [contDiffOn_zero]
  exact (start_cont ha hf).congr fun _ ht => (primitive_deriv ha hf ht).deriv

theorem primitive_at (hf : ContinuousOn f (Ico a 0)) (ht : t ∈ Ico a 0) :
    HasDerivAt (primitive a f) (f t) t := by
  simpa only [startValue,max_eq_right ht.1] using
    primitive_deriv (ht.1.trans_lt ht.2) hf ht.2

theorem primitive_eq (ht : a ≤ t) (f : ℝ → ℝ) :
    primitive a f t = ∫ s in a..t, f s := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  exact fun _ hs => congrArg f (max_eq_right hs.1)

theorem primitive_nonneg (ht : t ∈ Ico a 0) (hn : ∀ s ∈ Ico a 0, 0 ≤ f s) :
    0 ≤ primitive a f t := by
  rw [primitive_eq ht.1]
  exact intervalIntegral.integral_nonneg ht.1 fun _ hs => hn _ (start_sub ht hs)

theorem primitive_start (a : ℝ) (f : ℝ → ℝ) : primitive a f a = 0 := by
  simp [primitive]

end Past

end TruthMines.Results.VacuumHarmonicContinuation
