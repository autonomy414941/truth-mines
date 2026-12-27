module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedCenterForms
import Mathlib.Tactic

/-!
# Mixtures of actual observed kernels

The same probability and the same choice weights are used on each
bond of a cycle. The choice itself is independent across bonds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

open Finset

variable {I : Type*} {s : Finset I} {w : I → ℝ}
    {B S : I → Form X}

theorem act_mix (s : Finset I) (w : I → ℝ) (S : I → Form X) (f : C(X, ℝ)) (x : X) :
    act μ (mix s w S) f x = ∑ i ∈ s, w i * act μ (S i) f x := by
  simp only [act_apply, mix_apply, sum_mul, mul_assoc, ← integral_const_mul]
  exact integral_finsetSum _ fun i _ => finite (by fun_prop)

theorem center_mix (s : Finset I) (w : I → ℝ) (S : I → Form X) :
    center μ (mix s w S) = mix s w (fun i => center μ (S i)) := by
  ext ⟨x,y⟩
  simp only [center_apply, mix_apply, act_mix, mix_energy, mul_add, mul_sub, sum_add_distrib,
    sum_sub_distrib]

omit [T2Space X] [MeasurableSpace X] [CompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] in
theorem close_mix (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ i ∈ s, Close (S i) (B i)) :
    Close (mix s w S) (mix s w B) := by
  constructor
  · intro x y
    rw [mix_apply]
    exact sum_nonneg fun i hi => mul_nonneg (hw i hi) ((h i hi).law _ _)
  · intro x y
    rw [mix_apply]
    exact sum_nonneg fun i hi => mul_nonneg (hw i hi) ((h i hi).companion _ _)
  · intro x y
    rw [mix_apply, mix_apply, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((h i hi).short x y) (hw i hi)
  · intro x y
    rw [mix_apply, mix_apply, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((h i hi).long x y) (hw i hi)

structure Observation (Q : C(X, ℝ) → C(X, ℝ)) (A T B S : Form X) : Prop where
  major : Average μ Q A B
  actual : Average μ Q T S
  positive : Positive μ A
  dominates : Positive μ (A-T)
  symA : Sym A
  symT : Sym T
  symB : Sym B
  symS : Sym S
  relative : Close S B

variable {μ} {A T : I → Form X} {Q : I → C(X, ℝ) → C(X, ℝ)}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∑ i ∈ s, w i = 1)
    (h : ∀ i ∈ s, Observation μ (Q i) (A i) (T i) (B i) (S i))

include h in
theorem blend_mean :
    energy μ (mix s w S) 1 = ∑ i ∈ s, w i * energy μ (T i) 1 := by
  rw [mix_energy]
  refine sum_congr rfl fun i hi => ?_
  rw [(h i hi).actual.weak.mean (h i hi).actual.constants]

include h hw in
theorem blend_lower : (1-1152/10^9)^2 * sixth μ (mix s w S) ≤ cube μ (mix s w S) ^ 2 :=
  comparison_lower μ (close_mix hw (fun i hi => (h i hi).relative))
    (mix_sym w fun i hi => (h i hi).symB)
    (mix_pos hw fun i hi => (h i hi).major.weak.positive (h i hi).positive)

include h hw hu in
theorem blend_cube :
    cube μ (center μ (mix s w S)) ≤ ∑ i ∈ s, w i * cube μ (center μ (A i)) := by
  rw [center_mix]
  exact channels hw hu fun i hi =>
    (h i hi).major.channel (h i hi).actual (h i hi).symA (h i hi).symT
      (h i hi).symB (h i hi).symS (h i hi).positive (h i hi).dominates

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
