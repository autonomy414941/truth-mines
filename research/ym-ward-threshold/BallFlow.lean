import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.GCongr

/-!
# Separated flow of the linearized curvature field

The first three lemmas are noncommutative operator identities. The
locality hypotheses express disjoint supports of the relevant rows or
columns. The analytic estimates on a single row are in the paper.
-/

set_option autoImplicit false

noncomputable section
namespace BallFlow

section
variable {R : Type*} [Ring R]

/-- Each nonconstant term of a power series remains in both
projection ideals. -/
theorem positive_power {P L : R} (hl : P * L = L) (hr : L * P = L) (n : ℕ) :
    P * L^(n+1) = L^(n+1) ∧ L^(n+1) * P = L^(n+1) := by
  constructor
  · rw [pow_succ', ← mul_assoc, hl]
  · rw [pow_succ, mul_assoc, hr]

/-- Flow through disjoint supports preserves the cross covariance
between localized tests. The two times may differ. -/
theorem disjoint {P A B X Y : R} (ha : A * P = A) (hb : P * B = B)
    (hd : A * B = 0) (hx : X * B = 0) (hy : A * Y = 0) :
    X * (1 + A) * P * (1 + B) * Y = X * P * Y := by
  have h : (1 + A) * P * (1 + B) = P + A + B := by
    rw [add_mul, one_mul, ha, mul_add, mul_one, add_mul, hb, hd, add_zero]
  rw [mul_assoc X (1 + A), mul_assoc X _ (1 + B), h]
  simp only [mul_add, add_mul, hx, add_zero, mul_assoc X A Y, hy, mul_zero]

/-- Self covariance differs from the bare covariance by K²−I,
with K = I + A. -/
theorem self {P A : R} (ha : A * P = A) (hb : P * A = A) :
    (1+A) * P * (1+A) = P + ((1+A)^2 - 1) := by
  rw [add_mul, one_mul, ha, mul_add, mul_one, add_mul, hb]
  noncomm_ring

end

/-- The covariance used to extract the second Hermite coefficient.
Use the difference formula for two independent copies. -/
theorem double_copy {ι : Type*} [Fintype ι] (w X Y : ι → ℝ)
    (hw : ∑ i, w i = 1) :
    ∑ i, ∑ j, w i * w j * ((X i-X j)*(Y i-Y j)) =
      2*((∑ i, w i * (X i*Y i))-(∑ i, w i * X i)*(∑ i, w i * Y i)) := by
  calc
    _ = ((∑ i, w i * (X i*Y i))*(∑ j, w j)
        - (∑ i, w i * X i)*(∑ j, w j * Y j))
        + ((∑ i, w i)*(∑ j, w j * (X j*Y j))
        - (∑ i, w i * Y i)*(∑ j, w j * X j)) := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by rw [hw]; ring

/-- The second-order part of an orthogonal series provides a lower
bound, and on indices of total degree at least two the largest
singular value squared bounds every remaining monomial. -/
theorem hermite_bounds {ι : Type*} [Fintype ι] (w r : ι → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (hw : ∑ i, w i ≤ 1)
    (h : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ c)
    (s : Finset ι) :
    ∑ i ∈ s, w i*r i ≤ ∑ i, w i*r i ∧ ∑ i, w i*r i ≤ c := by
  constructor
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      fun i _ _ => mul_nonneg (h i) (hr i).1
  · calc
      _ ≤ ∑ i, w i * c :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i).2 (h i)
      _ ≤ c := by rw [← Finset.sum_mul]; simpa using mul_le_mul_of_nonneg_right hw hc

end BallFlow
