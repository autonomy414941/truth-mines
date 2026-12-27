module

public import Scratch15.StarCost

public section
noncomputable section
set_option autoImplicit false

namespace Projection.MaskAverage
open Finset

/-- Integrated prefix comparison, for a positive finite threshold rule.
The ranks in the sum may be supported on different subsets for every
threshold. One candidate works for the entire rule. -/
theorem one_mask {ι θ : Type*} (s : Finset ι) (levels : Finset θ)
    (source cost : θ → ℝ) (kept : ι → θ → ℝ)
    {uncovered : ℝ} (hs : 0 < (s.card : ℝ))
    (hc : ∀ a ∈ levels, 0 ≤ cost a)
    (hr : ∀ a ∈ levels, source a - uncovered ≤ ∑ i ∈ s, kept i a) :
    ∃ i ∈ s, (∑ a ∈ levels, cost a * source a) - uncovered * ∑ a ∈ levels, cost a ≤
      s.card * ∑ a ∈ levels, cost a * kept i a := by
  have h : (∑ a ∈ levels, cost a * source a) - uncovered * ∑ a ∈ levels, cost a ≤
        ∑ i ∈ s, ∑ a ∈ levels, cost a * kept i a := by
    rw [mul_sum, ← sum_sub_distrib, sum_comm (s := s)]
    refine sum_le_sum ?_
    intro a ha
    rw [mul_comm uncovered, ← mul_sub, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (hr a ha) (hc a ha)
  by_contra! hno
  have hne : s.Nonempty := card_pos.mp (by exact_mod_cast hs)
  have hlt := sum_lt_sum_of_nonempty hne hno
  rw [← mul_sum, sum_const, nsmul_eq_mul] at hlt
  exact (not_lt_of_ge h) (lt_of_mul_lt_mul_left hlt hs.le)

/-- Turn the common limiting drops into the correction per unit of
width. The maximal incomplete cell has mass m. -/
theorem combine {r n m t b S D W E U : ℝ}
    (hr : 0 < r) (hn : 0 < n) (hnr : n*m ≤ r)
    (hpay : W ≤ t*D)
    (hstep : U ≤ t*S-E)
    (hE : t*D-W - (r-n*m)*(t*b) ≤ n*E) :
    U ≤ t*S - m/r*(t*D-W) + (r-n*m)*(t*b)/n := by
  have hk : m/r * (t*D-W) ≤ 1/n * (t*D-W) := by
    have h := (div_le_div_iff₀ hr hn).mpr (by simpa only [one_mul,mul_one,mul_comm] using hnr :
      m*n ≤ 1*r)
    exact mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hpay)
  have hz := (div_le_iff₀ hn).mpr (by rwa [mul_comm E] : t*D-W-(r-n*m)*(t*b) ≤ E*n)
  rw [sub_div] at hz
  rw [div_mul_eq_mul_div 1, one_mul] at hk
  linarith only [hk, hz, hstep]

/-- Summation over an arbitrary polygonal path. T is vertical position,
D the scaled change of the base loss, A the interpolated energy.
The last secant has a favorable sign. -/
theorem path {n : ℕ} (Z T D g a A L error : ℕ → ℝ)
    (hm : ∀ i < n, (T (i+1)-T i)*D (i+1) ≤ g i*(L (i+1)-L i))
    (hs : ∀ i < n, T i*(D (i+1)-D i)-a i*(A (i+1)-A i)-error i ≤ Z (i+1)-Z i) :
    T n*D n - T 0*D 0 - (∑ i ∈ range n,
      (g i*(L (i+1)-L i)+a i*(A (i+1)-A i)+error i)) ≤ Z n-Z 0 := by

  have h : ∑ i ∈ range n, ((T (i+1)*D (i+1)-Z (i+1))-(T i*D i-Z i)) ≤
      ∑ i ∈ range n, (g i*(L (i+1)-L i)+a i*(A (i+1)-A i)+error i) :=
    sum_le_sum (fun i hi => by linarith only [hm i (mem_range.mp hi), hs i (mem_range.mp hi)])
  rw [sum_range_sub (fun i => T i * D i - Z i)] at h
  linarith only [h]

/-- One segment with time ratio 1/g. -/
theorem diagonal {k q g a c d e M dc : ℝ} (hg : 0 < g)
    (h : 2*c - k*dc ≤ M + q/(1/g)*(a-d) + g*(1/g)*(c-e) - g*(k/g)*dc) :
    c+e ≤ M+q*g*(a-d) := by
  rw [show q/(1/g) = q*g by field_simp, show g*(1/g) = 1 by field_simp,
    show g*(k/g) = k by field_simp] at h
  linarith

end Projection.MaskAverage
