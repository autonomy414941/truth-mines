import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalEulerMass
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Translating signed angular windows. The scalar comparison has no
summability assumption. It also applies to a matrix of signed correlations
by polarization. -/

set_option autoImplicit false
noncomputable section

namespace Projection.Stationary

open Filter Topology Set

/-- Pair two translates of a single test with the lower estimate on the
difference. Averaging the conclusion against any probability twice gives
the upper estimate for the averaged test. -/
theorem translate {q a C d : ℝ} (h : -(C * (d+d)^2) ≤ q - 2*a + q) :
    a ≤ q + 2*C*d^2 := by linarith only [h]

/-- The signed defect gives a product estimate even when it is only
bounded from one side. Apply to the residual form after removing the mean. -/
theorem polar {u v a C d e : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : ℝ, -(C * (|x| * d + e)^2) ≤ x^2*u + 2*x*a + v) :
    a^2 ≤ (u+2*C*d^2)*(v+2*C*e^2) := by
  have hh : ∀ x : ℝ, 0 ≤ (u+2*C*d^2)*(x*x) + 2*a*x + (v+2*C*e^2) := by
    intro x
    have he := mul_nonneg hC (sq_nonneg (|x| * d - e))
    have hv := h x
    simp only [sub_sq, add_sq, mul_pow, sq_abs] at he hv
    linarith only [he,hv]
  have hd := discrim_le_zero hh
  unfold discrim at hd
  linarith only [hd]

/-- An arbitrary fixed-interval upper comparison determines the full
continuous limit. The numerator K of the endpoint error can grow with
the comparison interval. -/
theorem radial_limit (q : ℝ → ℝ) (C : ℝ)
    (low : ∀ x : ℝ, 1 ≤ x → 0 ≤ q x + C/x)
    (high : ∀ x : ℝ, 1 ≤ x → ∃ K : ℝ, ∀ y : ℝ, 1 ≤ y →
      q y ≤ q x + C/x + K/y) :
    ∃ b : ℝ, 0 ≤ b ∧ Tendsto q atTop (𝓝 b) ∧
      (∀ x : ℝ, 1 ≤ x → b ≤ q x + C/x) := by
  let S := (fun x => q x + C/x) '' Ici 1
  have hs : S.Nonempty := ⟨_, 1, mem_Ici.mpr le_rfl, rfl⟩
  have hzero : ∀ y ∈ S, 0 ≤ y := by
    rintro _ ⟨x,hx,rfl⟩
    exact low x hx
  have hmin (x : ℝ) (hx : 1 ≤ x) : sInf S ≤ q x + C/x :=
    csInf_le ⟨0,hzero⟩ ⟨x,hx,rfl⟩
  refine ⟨sInf S, le_csInf hs hzero, tendsto_order.mpr ⟨?_,?_⟩, hmin⟩
  · intro y hy
    have h : Tendsto (fun x : ℝ => C/x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_order.mp h).2 (sInf S-y)
      (by linarith)] with x hx he
    linarith only [hmin x hx, he]
  · intro y hy
    obtain ⟨z,⟨x,hx,rfl⟩,hz⟩ := exists_lt_of_csInf_lt hs hy
    obtain ⟨K,hK⟩ := high x hx
    have h : Tendsto (fun t : ℝ => K/t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_order.mp h).2 (y-(q x+C/x))
      (by linarith)] with t ht he
    linarith only [hK t ht, he]

end Projection.Stationary
