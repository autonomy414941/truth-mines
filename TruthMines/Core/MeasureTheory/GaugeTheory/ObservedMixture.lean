module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedProjection
import Mathlib.Tactic

/-!
# Mixtures of conditionally projected transfer kernels

A hidden geometry or an observation rule may be chosen independently
for each bond in time. The mixture on the observed state space is
tested against its own positive comparison. No cross terms between
different choices have to be estimated separately.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open Finset _root_.MeasureTheory

variable {X I : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]

def mix (s : Finset I) (w : I → ℝ) (B : I → Form X) : Form X :=
  ∑ i ∈ s, w i • B i

omit [MeasurableSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem mix_apply (s : Finset I) (w : I → ℝ) (B : I → Form X) (p : X × X) :
    mix s w B p = ∑ i ∈ s, w i * B i p := by
  simp [mix, ContinuousMap.sum_apply, smul_eq_mul]

theorem mix_energy (s : Finset I) (w : I → ℝ) (B : I → Form X) (f : C(X, ℝ)) :
    energy μ (mix s w B) f = ∑ i ∈ s, w i * energy μ (B i) f := by
  unfold energy
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (integrable_energy μ (B i) f).const_mul (w i))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [mix_apply, mul_sum, sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem mix_triple (s : Finset I) (w : I → ℝ) (B : I → Form X) (K : Form X) :
    triple μ (mix s w B) K K = ∑ i ∈ s, w i * triple μ (B i) K K := by
  unfold triple
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (integrable_walk μ (B i) K K).const_mul (w i))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  unfold walk
  rw [mix_apply, sum_mul, sum_mul]
  exact sum_congr rfl fun i _ => by ring

variable {μ} {s : Finset I} {w : I → ℝ} {B S : I → Form X}

omit [MeasurableSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem mix_sym (w : I → ℝ) (h : ∀ i ∈ s, Sym (B i)) : Sym (mix s w B) := by
  intro x y
  simp only [mix_apply]
  exact sum_congr rfl fun i hi => by rw [h i hi x y]

theorem mix_pos (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ i ∈ s, Positive μ (B i)) :
    Positive μ (mix s w B) := by
  intro f
  rw [mix_energy]
  exact sum_nonneg fun i hi => mul_nonneg (hw i hi) (h i hi _)

theorem mix_order (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ∀ i ∈ s, Positive μ (B i - S i)) :
    Positive μ (mix s w B - mix s w S) := by
  intro f
  rw [energy_sub, mix_energy, mix_energy, ← sum_sub_distrib]
  refine sum_nonneg fun i hi => ?_
  rw [← mul_sub, ← energy_sub]
  exact mul_nonneg (hw i hi) (h i hi _)

theorem convex (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∑ i ∈ s, w i = 1)
    (h : ∀ i ∈ s, Positive μ (B i)) (hb : ∀ i ∈ s, Sym (B i)) :
    cube μ (mix s w B) ≤ ∑ i ∈ s, w i * cube μ (B i) := by
  let M := mix s w B
  have hM := mix_pos hw h
  have hm := mix_sym w hb
  have hs : ∑ i ∈ s, w i * (3 * triple μ (B i) M M) ≤
      ∑ i ∈ s, w i * (cube μ (B i) + 2 * cube μ M) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (tangent (hb i hi) hm (h i hi) hM) (hw i hi)
  simp only [mul_left_comm (w _) 3, mul_add, sum_add_distrib, ← mul_sum, ← sum_mul, hu] at hs
  rw [← mix_triple] at hs
  unfold cube M at *
  linarith only [hs]

/-- The original and observed kernels may have signed spectrum.
All the positive comparisons and sign comparisons are on centered kernels. -/
structure Channel (μ : Measure X) (Q : C(X, ℝ) → C(X, ℝ)) (A T B S : Form X) : Prop where
  source : Positive μ A
  dominates : Positive μ (A-T)
  sourceSym : Sym A
  major : Projection μ Q A B
  actual : Projection μ Q T S
  majorSym : Sym B
  actualSym : Sym S

theorem channels {A T : I → Form X} {Q : I → C(X, ℝ) → C(X, ℝ)}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∑ i ∈ s, w i = 1)
    (h : ∀ i ∈ s, Channel μ (Q i) (A i) (T i) (B i) (S i)) :
    cube μ (mix s w S) ≤ ∑ i ∈ s, w i * cube μ (A i) := by
  refine (order (mix_sym w fun i hi => (h i hi).majorSym)
    (mix_sym w fun i hi => (h i hi).actualSym)
    (mix_order hw fun i hi =>
      (h i hi).major.domination (h i hi).actual (h i hi).dominates)).trans ?_
  apply (convex hw hu (fun i hi => (h i hi).major.positive (h i hi).source)
    (fun i hi => (h i hi).majorSym)).trans
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    ((h i hi).major.absolute (h i hi).source (h i hi).sourceSym (h i hi).majorSym) (hw i hi)

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
