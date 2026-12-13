module

public import TruthMines.PlanarSlicing.Reconstruction

/-!
# Comparing quadratic costs at a single scale

The two constants added to the dual potentials cancel between the
probability measures. All errors are quadratic in the scale after
multiplying the comparison by that scale.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PlanarSlicing

variable {h : ℝ}

variable (μ ν : Measure Disk) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def remainderCost := 2*errorCost + fieldCost

lemma remainderCost_pos : 0 < remainderCost := by
  have := errorCost_pos
  unfold remainderCost fieldCost
  positivity

lemma payoff_approximation (hh : 0 < h) (h1 : h ≤ 1) (p : Potentials Disk) :
    ∃ g : ℂ → ℝ, Bounded g ∧ mass * payoff μ ν id p ≤
      ((∫ x, regularized h g x ∂μ) - ∫ x, regularized h g x ∂ν) + 2*h*errorCost := by
  obtain ⟨c,b,hb⟩ := sandwich p
  let g := b.density h
  let u := regularized h g
  have hg : Bounded g := b.density_bounded hh
  have hi : Integrable u μ := regularized_int μ hh hg
  have hj : Integrable u ν := regularized_int ν hh hg
  have hl (x : Disk) : mass * p.left x ≤ u x + (h * errorCost - mass * c) := by
    have H : |u x - mass * b.envelope x| ≤ h*errorCost := b.representation hh h1 x
    linarith only [(abs_le.mp H).1, mul_le_mul_of_nonneg_left (hb x).1 mass_pos.le]
  have hr (x : Disk) : mass * p.right x ≤ -u x + (h * errorCost + mass * c) := by
    have H : |u x - mass * b.envelope x| ≤ h*errorCost := b.representation hh h1 x
    linarith only [(abs_le.mp H).2, mul_le_mul_of_nonneg_left (hb x).2 mass_pos.le]
  have H := integral_mono ((disk_int (μ := μ) p.left.continuous).const_mul mass)
    (hi.add (integrable_const (h * errorCost - mass * c))) hl
  have G := integral_mono ((disk_int (μ := ν) p.right.continuous).const_mul mass)
    (hj.neg.add (integrable_const (h * errorCost + mass * c))) hr
  rw [integral_const_mul, integral_add' hi (integrable_const _),
    integral_const, probReal_univ, one_smul] at H
  rw [integral_const_mul, integral_add' hj.neg (integrable_const _),
    integral_neg', integral_const, probReal_univ, one_smul] at G
  refine ⟨g, hg, ?_⟩
  change mass * ((∫ x, p.left x ∂μ) + ∫ x, p.right x ∂ν) ≤
    ((∫ x, u x ∂μ) - ∫ x, u x ∂ν) + 2*h*errorCost
  linarith only [H,G]

lemma payoff_estimate (hh : 0 < h) (h1 : h ≤ 1) (p : Potentials Disk) :
    h * mass * payoff μ ν id p ≤ lineCost * sliced μ ν + h^2 * remainderCost := by
  obtain ⟨g,hg,H⟩ := payoff_approximation μ ν hh h1 p
  unfold remainderCost
  linarith only [regularized_estimate μ ν hh hg, mul_le_mul_of_nonneg_left H hh.le]

theorem comparison (hh : 0 < h) (h1 : h ≤ 1) :
    h * mass * full μ ν ≤ lineCost * sliced μ ν + h^2 * remainderCost := by
  have hp := mul_pos hh mass_pos
  rw [mul_comm (h*mass), ← le_div_iff₀ hp]
  apply ciSup_le
  intro p
  rw [le_div_iff₀ hp, mul_comm]
  exact payoff_estimate μ ν hh h1 p

end TruthMines.PlanarSlicing
