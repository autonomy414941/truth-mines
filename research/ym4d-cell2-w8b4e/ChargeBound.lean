module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
An algebraic comparison of the full-time electric probabilities with the
ordinary half-time trace. This file verifies the charge inequality only.
The lattice realization and the Wilson winding argument are in Flux.md.
-/

namespace PeriodicCharge

/-- The first and second linear inequalities are the two transverse
    Fourier tests in the odd projection. -/
public theorem projected_charge
    {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (h₁ : 0 ≤ u^2 - t^2) (h₂ : 0 ≤ u^2 + t^2 - 2*v^2) :
    0 ≤ (3*u + 3*v + t)^2 - 8*(u^2 + 2*v^2 + t^2) ∧
    u^2 - t^2 ≤ (3*u + 3*v + t)^2 - 8*(u^2 + 2*v^2 + t^2) := by
  have htu : t ≤ u := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < t + u by linarith)]
  have hvu : v ≤ u := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < v + u by linarith)]
  have h : u^2 - t^2 ≤ (3*u + 3*v + t)^2 - 8*(u^2 + 2*v^2 + t^2) := by
    nlinarith [mul_nonneg ht (sub_nonneg.mpr htu),
      mul_nonneg hv (show 0 ≤ 18*u - 7*v + 6*t by linarith)]
  exact ⟨h₁.trans h, h⟩

/-- Sector heat weights have square roots z,u,v,t for charges of
    Hamming weight 0,1,2,3 respectively. R bounds their sum from above.
    The conclusion is R ≥ sqrt(1-2q) + sqrt(8q). -/
public theorem half_trace_envelope
    {z u v t q a b R : ℝ}
    (hz : 0 ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (h₁ : 0 ≤ u^2 - t^2) (h₂ : 0 ≤ u^2 + t^2 - 2*v^2)
    (hnorm : z^2 + 3*u^2 + 3*v^2 + t^2 = 1)
    (hq : q = u^2 + 2*v^2 + t^2) (hqmax : q ≤ 1/50)
    (_ha : 0 ≤ a) (hasq : a^2 = 8*q)
    (hb : 0 ≤ b) (hbsq : b^2 = 1 - 2*q)
    (hR : z + (3*u + 3*v + t) ≤ R) : b + a ≤ R := by
  let p := 3*u + 3*v + t
  have hp : 0 ≤ p := by unfold p; linarith
  have hpoly := projected_charge hu hv ht h₁ h₂
  have hpa : a ≤ p := by
    by_contra! h
    have hpos := mul_pos (sub_pos.mpr h) (show 0 < a + p by linarith)
    unfold p at *
    nlinarith [hpoly.1]
  have hdef : (b-z)*(b+z) ≤ (p-a)*(p+a) := by
    unfold p
    nlinarith [hpoly.2, sq_nonneg v]
  have hub : u ≤ 1/7 := by nlinarith [sq_nonneg (u-1/7),sq_nonneg v,sq_nonneg t]
  have hvb : v ≤ 1/7 := by nlinarith [sq_nonneg (v-1/7),sq_nonneg u,sq_nonneg t]
  have htb : t ≤ 1/7 := by nlinarith [sq_nonneg (t-1/7),sq_nonneg u,sq_nonneg v]
  have hab : a ≤ 2/5 := by nlinarith [sq_nonneg (a-2/5)]
  have hzb : 9/10 ≤ z := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 9/10+z by linarith),
      sq_nonneg v, sq_nonneg t]
  have hbb : 9/10 ≤ b := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 9/10+b by linarith)]
  have hsum : p+a ≤ b+z := by unfold p; linarith
  have hlast : b-z ≤ p-a := by
    by_contra! h
    exact (not_lt.mpr hdef) (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hpa))
      (mul_lt_mul_of_pos_right h (by linarith)))
  unfold p at hlast
  linarith

/-- A corner of the cone achieving the bound when its mass is small. -/
public theorem corner {s z : ℝ} (hs : 0 ≤ s) (hz : 0 ≤ z)
    (hn : z^2 + 4*s^2 = 1) :
    0 ≤ s^2 - s^2 ∧ 0 ≤ s^2 + s^2 - 2*(0:ℝ)^2 ∧
    z^2 + 3*s^2 + 3*(0:ℝ)^2 + s^2 = 1 ∧
    (4*s)^2 = 8*(s^2 + 2*(0:ℝ)^2 + s^2) ∧
    z + (3*s + 3*0 + s) = z + 4*s ∧ 0 ≤ z + 4*s := by
  refine ⟨by linarith, by nlinarith [sq_nonneg s], by nlinarith,
    by ring, by ring, by linarith⟩

/-- The crossing at one percent has R strictly above 1.27. -/
public theorem crossing_cost {a b R : ℝ}
    (ha : 0 ≤ a) (ha2 : a^2 = 8*(1/100))
    (hb : 0 ≤ b) (hb2 : b^2 = 1 - 2*(1/100))
    (h : b + a ≤ R) : 127/100 < R := by
  have a1 : 282/1000 < a := by
    by_contra! h'
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 282/1000 + a by linarith)]
  have b1 : 989/1000 < b := by
    by_contra! h'
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 989/1000 + b by linarith)]
  linarith

/-- Scalar last step of the ribbon estimate at β ≥ 24 L². -/
public theorem ribbon_test {q r v w A : ℝ}
    (hv : v^2 ≤ q) (hw : w^2 ≤ r) (hr : r ≤ 2*q)
    (hlo : 1 - 7/24 ≤ A) (hhi : A ≤ 4*v + 2*w) :
    1/100 < q := by
  by_contra! hq
  have vm : v ≤ 1/10 := by nlinarith [sq_nonneg (v - 1/10)]
  have wm : w ≤ 1/7 := by nlinarith [sq_nonneg (w - 1/7)]
  linarith

end PeriodicCharge
