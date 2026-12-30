module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Scalar and spectral estimates used in BroadLine.md. The input
arrays can repeat eigenvalues and have zero eigenvalues. No assertion
about construction of a lattice transfer is part of this file.
-/

namespace ThermalOccupation

/-- A tangent-line inequality for nonnegative arguments, including zero. -/
public theorem tangent (m : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ((m : ℝ) + 1) * t^m * s ≤ s^(m+1) + m * t^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := mul_le_mul_of_nonneg_left ih hs
    have hp := mul_nonneg
      (mul_nonneg (show 0 ≤ (m : ℝ) + 1 by positivity) (pow_nonneg ht m))
      (sq_nonneg (s - t))
    simp only [Nat.cast_succ, pow_succ] at h ⊢
    linarith only [h, hp]

/-- Paired, even-odd version at half of a time period 2(m+1). -/
public theorem pair_step (m : ℕ) {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 ≤ r) (d : ℝ) :
    ((m : ℝ) + 1) * r^m *
      (((x^m)^2*x*y + (y^m)^2*y*x)*d^2) ≤
    2 * ((x^(m+1)*d) * (y^(m+1)*d)) +
      (m : ℝ) * r^(m+1) * ((x^(m+1)*d)^2 + (y^(m+1)*d)^2) := by
  have hxy := mul_le_mul_of_nonneg_right (tangent m hy (mul_nonneg hr hx))
    (show 0 ≤ x^(m+1)*d^2 by positivity)
  have hyx := mul_le_mul_of_nonneg_right (tangent m hx (mul_nonneg hr hy))
    (show 0 ≤ y^(m+1)*d^2 by positivity)
  simp only [mul_pow, pow_succ] at hxy hyx ⊢
  linarith only [hxy, hyx]

/-- Spectral pairs have eigenvalues x and y, and d is the matrix
    element divided by the square root of the partition function.
    X,Y are their visible contributions to the squared multiplier,
    V the sum, and T the one-step correlation. -/
public theorem partial_bounds {ι : Type*} (s : Finset ι) (m : ℕ)
    (x y d : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    {X Y V T C r : ℝ}
    (hX : X = ∑ i ∈ s, ((x i)^(m+1)*d i)^2)
    (hY : Y = ∑ i ∈ s, ((y i)^(m+1)*d i)^2)
    (hV : V = X + Y)
    (hT : T = ∑ i ∈ s, (((x i)^m)^2*x i*y i + ((y i)^m)^2*y i*x i)*(d i)^2)
    (hC : C = 2 * ∑ i ∈ s, ((x i)^(m+1)*d i)*((y i)^(m+1)*d i))
    (hr : 0 ≤ r) :
    ((m : ℝ)+1)*r^m*T ≤ C + (m : ℝ)*r^(m+1)*V ∧ C^2 ≤ 4*X*Y := by
  let u (i : ι) := (x i)^(m+1)*d i
  let v (i : ι) := (y i)^(m+1)*d i
  let W := ∑ i ∈ s, u i * v i
  have hcs : W^2 ≤ X * Y := by
    rw [hX, hY]
    exact Finset.sum_mul_sq_le_sq_mul_sq s u v
  have H : ((m : ℝ) + 1)*r^m*T ≤ 2*W + (m : ℝ)*r^(m+1)*V := by
    rw [hV, hX, hY, hT]
    unfold W
    rw [← Finset.sum_add_distrib]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i hi => pair_step m (hx i hi) (hy i hi) hr (d i))
  have hw : C = 2*W := hC
  rw [hw]
  exact ⟨H, by linarith only [hcs]⟩

/-- Spectral pairs have eigenvalues x and y, and d is the matrix
    element divided by the square root of the partition function.
    X,Y are their visible contributions to the squared multiplier,
    V the sum, and T the one-step correlation. -/
public theorem spectral {ι : Type*} (s : Finset ι) (m : ℕ)
    (x y d : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    {X Y V T r : ℝ}
    (hX : X = ∑ i ∈ s, ((x i)^(m+1)*d i)^2)
    (hY : Y = ∑ i ∈ s, ((y i)^(m+1)*d i)^2)
    (hV : V = X + Y)
    (hT : T = ∑ i ∈ s, (((x i)^m)^2*x i*y i + ((y i)^m)^2*y i*x i)*(d i)^2)
    (hr : 0 ≤ r) (hmin : r*V ≤ T) :
    (r^(m+1) * V)^2 + (V-2*Y)^2 ≤ V^2 := by
  let u (i : ι) := (x i)^(m+1)*d i
  let v (i : ι) := (y i)^(m+1)*d i
  let W := ∑ i ∈ s, u i * v i
  have h := partial_bounds s m x y d hx hy hX hY hV hT (C := 2*W) rfl hr
  have H := h.1
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hV0 : 0 ≤ V := by rw [hV]; exact add_nonneg hX0 hY0
  have hmin' := mul_le_mul_of_nonneg_left hmin
    (show 0 ≤ ((m : ℝ) + 1)*r^m by positivity)
  have hW : r^(m+1)*V ≤ 2*W := by
    simp only [pow_succ] at H ⊢
    linarith only [H,hmin']
  have hsq : (r^(m+1)*V)^2 ≤ (2*W)^2 :=
    pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr _) hV0) hW _
  subst V
  linarith only [hsq,h.2]

/-- Extract the coarser large-volume occupation bound from the visible
    weight estimate. q includes every odd state, visible or invisible. -/
public theorem flux {V Y a q : ℝ} (hV : 0 < V) (hY : Y ≤ q)
    (hs : (a*V)^2 + (V-2*Y)^2 ≤ V^2) : a^2*V ≤ 4*q := by
  apply le_of_mul_le_mul_right _ hV
  linarith only [hs,sq_nonneg Y,mul_le_mul_of_nonneg_right hY hV.le]

/-- If a correlation is within a squared relative deficit e² of its
    zero-time value, the odd probability is at least (1-e)V/2. -/
public theorem visible {V Y a q e : ℝ} (hV : 0 ≤ V) (he : 0 ≤ e)
    (hY : Y ≤ q) (ha : 1-e^2 ≤ a^2)
    (hs : (a*V)^2 + (V-2*Y)^2 ≤ V^2) : (1-e)*V ≤ 2*q := by
  have h : V-2*Y ≤ e*V := by
    by_contra! h'
    have hg := mul_pos (sub_pos.mpr h')
      (show 0 < V-2*Y+e*V by linarith only [h',mul_nonneg he hV])
    linarith only [hg,hs,mul_le_mul_of_nonneg_right ha (sq_nonneg V)]
  linarith only [h,hY]

/-- Passage from finite partial sums to a convergent spectral exhaustion.
    The form without division is stable even when every visible weight is zero.
    Here P and Q are the even and odd visible weights, T the first correlation,
    and C the half-period correlation of a finite exhaustion. -/
public theorem spectral_limit
    {P Q T C : ℕ → ℝ} {X Y V t w : ℝ}
    (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hP : Filter.Tendsto P Filter.atTop (nhds X))
    (hQ : Filter.Tendsto Q Filter.atTop (nhds Y))
    (hT : Filter.Tendsto T Filter.atTop (nhds t))
    (hC : Filter.Tendsto C Filter.atTop (nhds w))
    (hV : V = X + Y) (hV0 : 0 ≤ V) (hmin : r*V ≤ t)
    (hstep : ∀ k, ((m : ℝ)+1)*r^m*T k ≤ C k + (m : ℝ)*r^(m+1)*(P k + Q k))
    (hcs : ∀ k, (C k)^2 ≤ 4*P k*Q k) :
    (r^(m+1)*V)^2 + (V-2*Y)^2 ≤ V^2 := by
  have h1 : ((m : ℝ)+1)*r^m*t ≤ w + (m : ℝ)*r^(m+1)*(X+Y) :=
    le_of_tendsto_of_tendsto (hT.const_mul _) (hC.add ((hP.add hQ).const_mul _))
      (Filter.Eventually.of_forall hstep)
  have h2 : w^2 ≤ 4*X*Y :=
    le_of_tendsto_of_tendsto (hC.pow 2) ((hP.const_mul 4).mul hQ)
      (Filter.Eventually.of_forall hcs)
  have hmin' := mul_le_mul_of_nonneg_left hmin
    (show 0 ≤ ((m : ℝ) + 1)*r^m by positivity)
  have hw : r^(m+1)*V ≤ w := by
    rw [← hV] at h1
    simp only [pow_succ] at h1 ⊢
    linarith only [h1,hmin']
  have hsq : (r^(m+1)*V)^2 ≤ w^2 :=
    pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr _) hV0) hw _
  subst V
  linarith only [hsq,h2]

/-- Spectral occupation from a summable family of pairs. Any sequence
    of finite sets for which the four indicated sums converge suffices.
    The one-step lower bound is required only on the limiting spectrum. -/
public theorem spectral_series {ι : Type*} (s : ℕ → Finset ι) (m : ℕ)
    (x y d : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    {X Y V t w r : ℝ}
    (hX : Filter.Tendsto (fun k => ∑ i ∈ s k, ((x i)^(m+1)*d i)^2)
      Filter.atTop (nhds X))
    (hY : Filter.Tendsto (fun k => ∑ i ∈ s k, ((y i)^(m+1)*d i)^2)
      Filter.atTop (nhds Y))
    (hT : Filter.Tendsto (fun k =>
      ∑ i ∈ s k, (((x i)^m)^2*x i*y i + ((y i)^m)^2*y i*x i)*(d i)^2)
      Filter.atTop (nhds t))
    (hC : Filter.Tendsto (fun k =>
      2 * ∑ i ∈ s k, ((x i)^(m+1)*d i)*((y i)^(m+1)*d i))
      Filter.atTop (nhds w))
    (hV : V = X + Y) (hr : 0 ≤ r) (hmin : r*V ≤ t) :
    (r^(m+1)*V)^2 + (V-2*Y)^2 ≤ V^2 := by
  have hV0 : 0 ≤ V := by
    have a : 0 ≤ X := ge_of_tendsto hX
      (Filter.Eventually.of_forall (fun k => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    have b : 0 ≤ Y := ge_of_tendsto hY
      (Filter.Eventually.of_forall (fun k => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    rw [hV]
    exact add_nonneg a b
  have H := fun (k : ℕ) => partial_bounds (s k) m x y d
    (fun i _ => hx i) (fun i _ => hy i) rfl rfl rfl rfl rfl hr
  exact spectral_limit m hr hX hY hT hC hV hV0 hmin (fun k => (H k).1) (fun k => (H k).2)

end ThermalOccupation
