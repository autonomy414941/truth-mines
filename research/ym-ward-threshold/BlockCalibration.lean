import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Calibration of a block by a scalar harmonic extension

These lemmas apply to arbitrary finite incidence matrices and any
finite number of longitudinal steps. They cover the algebra of the
calibration, the angular loss, and the normalization of the disjoint
boundary test. The choice of paths in a compact group and the
concentration and propagation theorems are in the companion paper.
-/

set_option autoImplicit false
noncomputable section
namespace BlockCalibration

variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]

/-- Integrated harmonicity with the boundary contribution fixed.
Each column starts and ends at values of the measured potential u.
Here D is incidence and g is the target increment on each step. -/
theorem harmonic_paths (D : E → V → ℝ) (g : E → ℝ) (f u : V → ℝ)
    (p : E → T → ℝ) (B : Set V)
    (hB : ∀ j ∈ B, u j = f j)
    (harm : ∀ j ∉ B, ∑ i, g i * D i j = 0)
    (hpath : ∀ i, ∑ t, (p i t - g i) = ∑ j, D i j * (u j - f j)) :
    ∑ i, ∑ t, g i * p i t = ∑ i, ∑ _ : T, g i ^ 2 := by
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i, ∑ j, g i * D i j * (u j - f j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa only [Finset.mul_sum, mul_sub, sq, Finset.sum_sub_distrib, mul_assoc]
        using congrArg (fun x : ℝ => g i * x) (hpath i)
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      rw [← Finset.sum_mul]
      by_cases hb : j ∈ B
      · rw [hB j hb, sub_self, mul_zero]
      · rw [harm j hb, zero_mul]

/-- A radial lower supporting inequality yields the signed calibration.
The extra angular term is essential for the single-step volume integral. -/
theorem angular (r g p A W c C : ℝ) (hp : |p| ≤ r)
    (hs : A - |g| * r ≥ W - g^2 - C * g^6 + c * (r - |g|)^2) :
    W - g^2 - C * g^6 + c * (r - |g|)^2 + |g| * (r - |p|)
    ≤ A - g * p ∧ 0 ≤ |g| * (r - |p|) := by
  have h := le_abs_self (g * p)
  rw [abs_mul] at h
  exact ⟨by linarith, mul_nonneg (abs_nonneg g) (sub_nonneg.mpr hp)⟩

theorem calibrated_action (g : E → ℝ) (p A W price : E → T → ℝ)
    (hc : ∑ i, ∑ t, g i * p i t = ∑ i, ∑ _ : T, g i ^ 2)
    (step : ∀ i t, W i t - g i ^ 2 + price i t ≤ A i t - g i * p i t) :
    (∑ i, ∑ t, W i t) + (∑ i, ∑ t, price i t) ≤ ∑ i, ∑ t, A i t := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Finset.sum_le_sum (s := Finset.univ) (fun t _ => step i t))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hc] at h
  linarith

/-- A disagreement lower bound d j for each patch gives a lower bound
for the sum over external edges divided by the update count m. -/
theorem patches [DecidableEq E] (s : T → Finset E) (a : E → ℝ)
    (cost : T → ℝ) (m ρ : ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (disj : ∀ i, (Finset.univ.filter fun j => i ∈ s j).card ≤ 1)
    (hu : ∀ j, cost j ≤ ∑ i ∈ s j, a i)
    (norm : m * ρ = ∑ i, a i) :
    ∑ j, cost j ≤ m * ρ := by
  rw [norm]
  calc
    _ ≤ ∑ j, ∑ i ∈ s j, a i := Finset.sum_le_sum fun j _ => hu j
    _ = ∑ i, ∑ j, if i ∈ s j then a i else 0 := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset E))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter]
      simp
    _ ≤ ∑ i, a i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h : ((Finset.univ.filter fun j => i ∈ s j).card : ℝ) ≤ 1 := by
        exact_mod_cast disj i
      exact mul_le_of_le_one_left (ha i) h

/-- Equal readings p under a coupling require one of the two experiments
to have a large deviation from its own target. -/
theorem matching_cost (p a b : ℝ) :
    (a - b)^2 ≤ 2 * ((p - a)^2 + (p - b)^2) := by
  nlinarith [sq_nonneg (2*p-a-b)]

end BlockCalibration
