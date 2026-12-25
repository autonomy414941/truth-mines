module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import TruthMines.Results.Unlinking.Statement
/-! # Standard normal coordinates in dimension three

We use the Mathlib standard Gaussian and parameterize it by a shared
coordinate w followed by two independent coordinates x and y. -/

@[expose] public noncomputable section

open scoped Classical RealInnerProductSpace ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory WithLp
namespace TruthMines.Results.Unlinking


abbrev γ := gaussianReal 0 1
abbrev μ := stdGaussian V
abbrev Triple := ℝ × ℝ × ℝ
abbrev triple (ν : Measure ℝ) := ν.prod (ν.prod ν)

def vector (p : Triple) : V := toLp 2 ![p.1, p.2.1, p.2.2]

theorem vector_norm (p : Triple) :
    ‖vector p‖^2 = p.1^2 + p.2.1^2 + p.2.2^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

theorem triple_pi (ν : Measure ℝ) [SigmaFinite ν] :
    MeasurePreserving (fun p : Triple => ![p.1, p.2.1, p.2.2])
      (triple ν) (Measure.pi fun _ : Fin 3 => ν) := by
  have h := (measurePreserving_piFinSuccAbove (α := fun _ : Fin 3 => ℝ)
    (fun _ => ν) 0).symm
  have hh := h.comp ((MeasurePreserving.id ν).prod (measurePreserving_finTwoArrow ν).symm)
  convert hh using 1
  funext p i
  fin_cases i <;> rfl

theorem vector_gaussian : MeasurePreserving vector (triple γ) μ := by
  have hh : MeasurePreserving (toLp 2) (Measure.pi fun _ : Fin 3 => γ) μ :=
    ⟨measurable_toLp _ _, map_pi_eq_stdGaussian⟩
  exact hh.comp (triple_pi _)

theorem vector_volume : MeasurePreserving vector volume volume :=
  (PiLp.volume_preserving_toLp (Fin 3)).comp (triple_pi volume)

end TruthMines.Results.Unlinking
