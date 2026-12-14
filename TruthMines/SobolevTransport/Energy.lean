module

public import TruthMines.WeightedFourier.Upper

/-!
# Homogeneous negative Sobolev discrepancy and its scale energies
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SobolevTransport

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical
open TruthMines.SlicingSharpness hiding band level
open TruthMines.WeightedFourier

open Finset

variable {d : ℕ} (μ ν : Measure (Space d))

/-- The characteristic functions are evaluated at 2πξ. The value of the
integrand at zero is set to zero by the real division convention. -/
def density (h : ℝ) (ξ : Space d) :=
  residual μ ν ξ ^ 2 / ‖ξ‖^(2*h+(d:ℝ))

/-- Finite discrepancy of Sobolev order -(h+d/2), bounded by D. -/
structure Energy (h D : ℝ) : Prop where
  nn : 0 ≤ D
  int : Integrable (density μ ν h)
  bound : (∫ ξ, density μ ν h ξ) ≤ D^2

lemma density_nn (h : ℝ) (ξ : Space d) : 0 ≤ density μ ν h ξ := by
  unfold density
  positivity

def portion (h x : ℝ) (ξ : Space d) := density μ ν h ξ * band (2/‖ξ‖) x

def level (h x : ℝ) := √(∫ ξ, portion μ ν h x ξ)

variable {μ ν} {h D x L : ℝ}

lemma portion_nn (μ ν : Measure (Space d)) (h : ℝ) (hx : 0 < x) (ξ : Space d) :
    0 ≤ portion μ ν h x ξ := mul_nonneg (density_nn ..) (band_nn (by positivity) hx)

lemma level_nn (μ ν : Measure (Space d)) (h x : ℝ) : 0 ≤ level μ ν h x :=
  Real.sqrt_nonneg _

lemma level_sq (μ ν : Measure (Space d)) (h : ℝ) (hx : 0 < x) :
    level μ ν h x ^ 2 = ∫ ξ, portion μ ν h x ξ :=
  Real.sq_sqrt (integral_nonneg (portion_nn _ _ _ hx))

namespace Energy

variable (H : Energy μ ν h D)
include H

lemma portion_int (hx : 0 < x) : Integrable (portion μ ν h x) := by
  refine H.int.mono' ?_ (ae_of_all _ fun ξ => ?_)
  · exact H.int.aestronglyMeasurable.mul
      (show Measurable (fun ξ : Space d => band (2/‖ξ‖) x) by unfold band; fun_prop).aestronglyMeasurable
  rw [Real.norm_of_nonneg (portion_nn _ _ _ hx ξ)]
  exact mul_le_of_le_one_right (density_nn ..) (band_unit hx)

lemma sum_sq (hL : 0 < L) (N : ℕ) :
    (∑ i ∈ range (N+1), level μ ν h (size L i) ^ 2) ≤ 4 * D^2 := by
  simp_rw [level_sq _ _ _ (size_pos hL _)]
  rw [← integral_finsetSum _ (fun i _ => H.portion_int (size_pos hL i))]
  have hi := integrable_finsetSum (range (N+1))
    (fun i _ => H.portion_int (size_pos hL i))
  refine (integral_mono hi (H.int.mul_const 4) ?_).trans ?_
  · intro ξ
    simp only [portion,← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (density_nn ..)
    have he := band_sum one_pos (by positivity : 0 ≤ 2/‖ξ‖) hL N
    norm_num [total] at he
    exact he
  rw [integral_mul_const,mul_comm]
  exact mul_le_mul_of_nonneg_left H.bound (by norm_num)

end Energy

end TruthMines.SobolevTransport
