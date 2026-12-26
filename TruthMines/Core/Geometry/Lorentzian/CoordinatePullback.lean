module

public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus
import Mathlib.Tactic.Ring

/-!
# Pullback law for a finite-coordinate Levi-Civita connection

Differentiate the metric identity once. Metric compatibility writes its derivative
as the sum of two pairings. The Koszul combination isolates one pairing, and
nonsingularity cancels the pairing matrix. In particular this proof does not
expand the coordinates or require a smooth inverse map.
-/

@[expose] public noncomputable section

open Filter Finset Matrix Set
open scoped ContDiff Topology

namespace TruthMines.Core.Geometry.Lorentzian.Coordinate

variable {ι : Type*} [Fintype ι]

private theorem rotate_sum (v : ι → ι → ι → ℝ) :
    ∑ i, ∑ j, ∑ k, v i j k = ∑ k, ∑ i, ∑ j, v i j k := by
  conv_rhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

/-- The covariant Hessian before subtracting the source connection term. -/
private def acceleration (J : Matrix ι ι ℝ) (H Γ : ι → ι → ι → ℝ) (a b l : ι) : ℝ :=
  H l a b + ∑ i, ∑ j, Γ l i j * J i a * J j b

private theorem pair_acceleration (G J : Matrix ι ι ℝ) (H Γ : ι → ι → ι → ℝ) (a b c : ι) :
    ((J.transpose * G).mulVec (acceleration J H Γ a b)) c =
      (∑ k, ∑ l, G k l * J k c * H l a b) +
      ∑ i, ∑ j, ∑ k, (∑ l, G k l * Γ l i j) * J i a * J j b * J k c := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, acceleration,
    mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    ring
  · rw [Finset.sum_comm, rotate_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [rotate_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    ring

private theorem pullback_derivative (G J : Matrix ι ι ℝ) (H Γ dG : ι → ι → ι → ℝ)
    (hs : ∀ i j, G i j = G j i)
    (hd : ∀ i j k, dG i j k = (∑ l, G k l * Γ l i j) + ∑ l, G j l * Γ l i k)
    (a b c : ι) :
    (∑ j, ∑ k, ((∑ i, J i a * dG i j k) * J j b * J k c +
        G j k * H j a b * J k c + G j k * J j b * H k a c)) =
      ((J.transpose * G).mulVec (acceleration J H Γ a b)) c +
      ((J.transpose * G).mulVec (acceleration J H Γ a c)) b := by
  rw [pair_acceleration, pair_acceleration]
  simp only [Finset.sum_add_distrib, Finset.sum_mul]
  rw [rotate_sum]
  have h₁ : (∑ j, ∑ k, G j k * H j a b * J k c) =
      ∑ k, ∑ j, G k j * J k c * H j a b := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    rw [hs k j]
    ring
  rw [h₁, add_add_add_comm]
  -- The two terms differentiated in the Jacobian are now identical on both sides.
  conv_lhs => rw [add_assoc, add_comm]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [← Finset.sum_mul, hd]
  ring

end TruthMines.Core.Geometry.Lorentzian.Coordinate
