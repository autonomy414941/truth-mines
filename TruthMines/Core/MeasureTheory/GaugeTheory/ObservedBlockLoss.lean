module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedBlocks
import Mathlib.Tactic

/-!
# The exact cubic loss under observation

A positive conditional variance controls loss of cubic mass.
All terms in the correction have a definite sign. The factor three
is approached for a small hidden component of a rank-one form.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

namespace Blocks

variable {μ} (b : Blocks μ)

def mixed (i : Bool) :=
  triple μ (b.part i i) (b.part i (!i)) (b.part (!i) i)

def defect := ∫ x, energy μ b.whole (sectionAt (b.row true) x) ∂μ

theorem mixed_nonneg {i : Bool} (h : Positive μ (b.part i i)) : 0 ≤ b.mixed i := by
  rw [mixed, reverse_sections μ _ _ _ (b.symm i (!i))]
  exact integral_nonneg fun _ => h _

theorem side (i : Bool) :
    triple μ (b.row i) b.whole b.whole =
      cube μ (b.part i i) + 2*b.mixed i + b.mixed (!i) := by
  rw [whole, plus]
  simp only [b.cycle]
  unfold mixed cube
  cases i
  · simp only [Bool.not_false, Bool.not_true]
    rw [turn μ (b.part false true) (b.part true false) (b.part false false),
      turn μ (b.part false true) (b.part true true) (b.part true false),
      turn μ (b.part true false) (b.part false true) (b.part true true)]
    ring
  · simp only [Bool.not_false, Bool.not_true]
    rw [turn μ (b.part true false) (b.part false true) (b.part true true),
      turn μ (b.part true false) (b.part false false) (b.part false true),
      turn μ (b.part false true) (b.part true false) (b.part false false)]
    ring

theorem lost :
    cube μ b.whole = cube μ (b.part false false) + cube μ (b.part true true) +
      3 * (b.mixed false + b.mixed true) := by
  have h : cube μ b.whole =
      triple μ (b.row false) b.whole b.whole + triple μ (b.row true) b.whole b.whole :=
    add μ _ _ _ _
  rw [h,b.side,b.side]
  simp only [Bool.not_true, Bool.not_false]
  ring

theorem correction :
    cube μ b.whole + 2*cube μ (b.part true true) + 3*b.mixed true =
      cube μ (b.part false false) + 3*b.defect := by
  rw [b.lost,defect,← b.defect_integral,b.side]
  simp only [Bool.not_true]
  ring

theorem fine (hp : Positive μ (b.part true true)) :
    cube μ b.whole ≤ cube μ (b.part false false) + 3*b.defect := by
  have hu : 0 ≤ cube μ (b.part true true) := hp.test (b.diagonal true)
  linarith only [b.correction, b.mixed_nonneg hp, hu]

theorem coarse (hv : Positive μ (b.part false false)) (hp : Positive μ (b.part true true)) :
    cube μ (b.part false false) + b.defect ≤ cube μ b.whole := by
  rw [b.lost,defect,← b.defect_integral,b.side]
  simp only [Bool.not_true]
  linarith only [b.mixed_nonneg hv, b.mixed_nonneg hp]

end Blocks


end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
