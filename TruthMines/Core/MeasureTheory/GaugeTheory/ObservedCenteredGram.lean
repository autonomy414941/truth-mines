module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedDiagonal
import Mathlib.Tactic

/-!
# The two-step fluctuation kernel is an exact Gram kernel

The mean at the middle spin depends on the full outer law. Its
squared norm is subtracted from the integrated diagonal.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

variable (ν : Measure X) [IsProbabilityMeasure ν] {W : Form X}

theorem middle_entry (h : Sym W) (x y : X) :
    join ν W W (x,y) = dot ν (sectionAt W x) (sectionAt W y) := by
  rw [join_apply]
  unfold dot
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change W (x,z) * W (z,y) = W (x,z) * W (y,z)
  rw [h z y]

theorem middle_row (W : Form X) (x : X) :
    act μ (join ν W W) 1 x = dot ν (sectionAt W x) (act μ W 1) := by
  rw [middle_action]
  rfl

theorem gram_entry (h : Sym W) (x y : X) :
    center μ (join ν W W) (x,y) =
      dot ν (sectionAt W x - act μ W 1) (sectionAt W y - act μ W 1) := by
  rw [center_apply, middle_entry ν h, middle_row μ ν W, middle_row μ ν W,
    middle_energy μ ν h, dot_sub, dot_comm ν _ (_ - _), dot_sub,
    dot_comm ν (act μ W 1) (_ - _), dot_sub, dot_comm ν (sectionAt W y) (sectionAt W x),
    dot_comm ν (act μ W 1) (sectionAt W x)]
  ring

theorem gram_minors (h : Sym W) : Minors (center μ (join ν W W)) := by
  constructor
  · intro x
    rw [gram_entry μ ν h]
    exact dot_nn ν _
  · intro x y
    rw [gram_entry μ ν h, gram_entry μ ν h, gram_entry μ ν h]
    exact dot_cs ν _ _

variable {μ ν} {π : Measure X} [IsProbabilityMeasure π] {u : ℝ}

theorem center_middle_cost (h : Sym W)
    (hub : ∀ f, dot π f f ≤ u * dot ν f f)
    (hu : 0 ≤ u) :
    cube μ (center μ (join π W W)) ≤
      (u * (diag μ (join ν W W) - energy μ (join ν W W) 1))^3 := by
  have hs := middle_sym ν h
  have hs' := middle_sym π h
  have hz : Positive μ (u • center μ (join ν W W) - center μ (join π W W)) := by
    intro f
    rw [energy_sub, energy_smul, energy_fluct μ hs, energy_fluct μ hs',
      middle_energy μ ν h, middle_energy μ π h]
    exact sub_nonneg.mpr (hub _)
  apply (order (sym_scale (center_sym μ hs) u) (center_sym μ hs') hz).trans
  rw [middle_scale, mul_pow, ← centered_diag]
  exact mul_le_mul_of_nonneg_left (cube_diag_upper μ (gram_minors μ ν h)) (pow_nonneg hu 3)

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
