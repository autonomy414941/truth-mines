import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Selected calculations and the crossing argument for the scalar ring spectrum.
This file assumes the analytic input when treating eigenvalue curves. -/
namespace RingSpectrum

theorem prefactor (x v q : ℝ) :
    -(1+v*x)*(v*(-2*x*(1-q*x)-q*(1-x^2)) +
       x*((2*v+q)*(1-v^2)-2*v^2*(v+q))) +
       2*(v^2*(1-x^2)*(1-q*x)+x^2*v*(v+q)*(1-v^2)) =
       (1+v*x)^2*(-q*x+2*v^2+q*v) := by ring

theorem ratio (L q z : ℝ) (h : z = 1-q*L) :
    L^2*(z+q^2) = (1+z)^2 + (L^2-4)*z := by rw [h]; ring

/-- The subtracted total radial derivative in the quadratic form. -/
theorem hardy (v f d : ℝ) :
    v^2*(1-v^2)*d^2+2*v^2*f^2 =
       (1-v^2)*(v*d+f/2)^2+(1/4+3*v^2/4)*f^2 -
       ((1-3*v^2)*f^2/2+v*(1-v^2)*f*d) := by ring

theorem trial {k : ℝ} (h : 5 ≤ k) :
    k*(k+1)-k^2/4+k^2/(4*(2*k+3)) < k^2-1/4 := by
  have a : 0 ≤ k-5 := by linarith
  have b : 0 < 2*(k-5)^3 + 24*(k-5)^2 + 76*(k-5) + 27 := by positivity
  have c : 0 < 4*(2*k+3) := by linarith
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ c]
  linarith

theorem low {k : ℝ} (h : 0 ≤ k) (j : k ≤ 4) :
    k^2-1/4 < k*(k+1)-k^2/4 := by nlinarith

/-- A complex locked exponent with nonzero imaginary part cannot be
an indicial root of nonnegative real order. -/
theorem exponent {α n : ℝ} (h : α ≠ 0) (j : 0 ≤ n) :
    α*(2*n+1) ≠ 0 := mul_ne_zero h (by positivity)

/-- The angular coercive derivative, separated into the axis term
and the part present for all larger characters. -/
theorem split {C D k : ℝ} (h : 1/2 < C) (j : 1/2 < C-D)
    (b : 1 ≤ k^2) : k^2/2 < k^2*C-D := by
  nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr h.le)]

open Set in
theorem crossing {a b : ℝ} (ab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (dec : StrictAntiOn f (Icc a b))
    (ha : 0 < f a) :
    (∃! t, t ∈ Ioo a b ∧ f t = 0) ↔ f b < 0 := by
  constructor
  · rintro ⟨t, ⟨ht, h0⟩, _⟩
    rw [← h0]
    exact dec (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr ab.le) ht.2
  · intro hb
    obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' ab.le hf ⟨hb.le, ha.le⟩
    refine ⟨t, ⟨⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,h0⟩,?_⟩
    · intro e
      exact ha.ne' ((congrArg f e).trans h0)
    · intro e
      exact hb.ne ((congrArg f e.symm).trans h0)
    · rintro u ⟨hu,h1⟩
      exact dec.injOn (Ioo_subset_Icc_self hu) ht (h1.trans h0.symm)

end RingSpectrum
