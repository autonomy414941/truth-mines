module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedMixture
public import TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernelSquare
import Mathlib.Tactic

/-!
# Pairings and powers of a continuous slab kernel

Real pairings of continuous tests suffice for the three short powers.
The integral of the square of the third kernel bounds the sixth
power of every normalized quadratic test.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

def act (K : Form X) (f : C(X, ℝ)) : C(X, ℝ) :=
  ⟨fun x => ∫ y, K (x,y) * f y ∂μ, continuousInt μ (by unfold Function.uncurry; fun_prop)⟩

def dot (f g : C(X, ℝ)) := ∫ x, f x * g x ∂μ

def sixth (K : Form X) := hs μ μ (slab μ K 2)

theorem act_apply (K : Form X) (f : C(X, ℝ)) (x : X) :
    act μ K f x = ∫ y, K (x,y)*f y ∂μ := rfl

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [IsProbabilityMeasure μ] in
theorem dot_comm (f g : C(X, ℝ)) : dot μ f g = dot μ g f := by
  simp only [dot, mul_comm]

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [IsProbabilityMeasure μ] in
theorem dot_nn (f : C(X, ℝ)) : 0 ≤ dot μ f f :=
  integral_nonneg fun _ => mul_self_nonneg _

omit [T2Space X] [SecondCountableTopology X] in
theorem dot_cs (f g : C(X, ℝ)) : dot μ f g ^ 2 ≤ dot μ f f * dot μ g g := by
  simpa only [dot, sq] using square_le μ f.continuous g.continuous

omit [T2Space X] [SecondCountableTopology X] [CompactSpace X] [BorelSpace X] in
theorem one_one : dot μ 1 1 = 1 := by simp [dot]

theorem evaluate (A : Form X) (f : C(X, ℝ)) :
    energy μ A f = dot μ f (act μ A f) := by
  unfold energy dot
  rw [integral_prod _ (integrable_energy μ A f)]
  simp only [act_apply, ← integral_const_mul, mul_assoc]

theorem transpose {A : Form X} (h : Sym A) (f g : C(X, ℝ)) :
    dot μ f (act μ A g) = dot μ (act μ A f) g := by
  unfold dot
  simp only [act_apply, ← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap (finite (by unfold Function.uncurry; fun_prop) :
    Integrable (Function.uncurry fun x y => f x * (A (x,y) * g y)) (μ.prod μ))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [h x y]
  ring

theorem act_join (A B : Form X) (f : C(X, ℝ)) :
    act μ (join μ A B) f = act μ A (act μ B f) := by
  ext x
  simp only [act_apply, join_apply, ← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap (finite (by unfold Function.uncurry; fun_prop) :
    Integrable (Function.uncurry fun y z => A (x,z) * B (z,y) * f y) (μ.prod μ))]
  simp only [mul_assoc]

theorem dot_hs (A : Form X) (f : C(X, ℝ)) :
    dot μ (act μ A f) (act μ A f) ≤ hs μ μ A * dot μ f f := by
  unfold hs dot
  rw [← integral_mul_const]
  refine integral_mono (finite (by fun_prop))
    (finite ((continuousInt μ (by unfold Function.uncurry; fun_prop)).mul continuous_const)) ?_
  intro x
  simpa only [sq, act_apply] using square_le μ (a := fun y => A (x,y)) (by fun_prop) f.continuous

theorem three_steps (A : Form X) (f : C(X, ℝ)) :
    dot μ (act μ A (act μ A (act μ A f))) (act μ A (act μ A (act μ A f))) ≤
      sixth μ A * dot μ f f := by
  simpa only [sixth, slab, act_join] using dot_hs μ (slab μ A 2) f

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
