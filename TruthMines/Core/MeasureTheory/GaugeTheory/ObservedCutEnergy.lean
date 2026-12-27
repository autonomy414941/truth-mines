module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedCuts
import Mathlib.Tactic

/-!
# Observation error from one conditional energy

The conditional projection commutes with the energy pairing at
the opposite endpoint. The cubic loss lies between one and three
times the variance of a row in the original positive form.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

theorem adjoint_flip (A : Form X) (f g : C(X, ℝ)) :
    dot μ f (act μ (revForm A) g) = dot μ (act μ A f) g := by
  unfold dot
  simp only [act_apply, revForm_apply, ← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap (finite (by unfold Function.uncurry; fun_prop) :
    Integrable (Function.uncurry fun x y => f x * (A (y,x) * g y)) (μ.prod μ))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  ring

namespace Cut

variable {μ} {K : Form X} (c : Cut μ K)

theorem act_eq {L R : Form X} (h : ∀ x, sectionAt R x = c.Q (sectionAt L x))
    (f : C(X, ℝ)) : act μ R f = act μ L (c.Q f) := by
  ext x
  change dot μ (sectionAt R x) f = dot μ (sectionAt L x) (c.Q f)
  rw [h, c.adj]

theorem visible_energy (f : C(X, ℝ)) :
    energy μ c.visible f = energy μ K (c.Q f) := by
  rw [evaluate, c.act_eq c.second, adjoint_flip, c.act_eq c.first, dot_comm, evaluate]

theorem hidden_energy (f : C(X, ℝ)) :
    energy μ (c.piece true true) f = energy μ K (f-c.Q f) := by
  rw [piece, energy_sub, energy_sub, energy_sub, c.visible_energy]
  simp only [evaluate, adjoint_flip, c.act_eq c.first, act_diff]
  rw [dot_sub, dot_comm μ f (_ - _), dot_sub, dot_comm μ (c.Q f) (_ - _), dot_sub,
    dot_comm μ (act μ K f) f, dot_comm μ (act μ K (c.Q f)) f,
    dot_comm μ (act μ K (c.Q f)) (c.Q f), dot_comm μ (act μ K f) (c.Q f),
    transpose μ c.sym (c.Q f) f, dot_comm μ (act μ K (c.Q f)) f]

def variance := ∫ x,
  energy μ K (sectionAt K x - sectionAt (revForm c.right) x) ∂μ

theorem defect_eq : c.blocks.defect = c.variance := by
  rw [Blocks.defect, c.whole, c.row_eq]
  simp only [leftHalf, ↓reduceIte, section_sub, variance]

theorem positive_hidden (h : Positive μ K) : Positive μ (c.blocks.part true true) := by
  intro f
  change 0 ≤ energy μ (c.piece true true) f
  rw [c.hidden_energy]
  exact h _

theorem positive_visible (h : Positive μ K) : Positive μ c.visible := by
  intro f
  rw [c.visible_energy]
  exact h _

theorem losses (h : Positive μ K) :
    cube μ c.visible + c.variance ≤ cube μ K ∧
    cube μ K ≤ cube μ c.visible + 3*c.variance := by
  have hp := c.positive_hidden h
  have hf := c.blocks.fine hp
  have hg := c.blocks.coarse (c.positive_visible h) hp
  rw [c.defect_eq,c.whole] at hf hg
  exact ⟨hg,hf⟩

end Cut


end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
