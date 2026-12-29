module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Scalar certificates for the integrated curvature and slab calculation

The first part is an exact sum-of-squares proof of the pointwise
estimate obtained after integration by parts. It treats every admissible
choice of the scalar data, without optimization or a numerical grid.
The remaining checks address the finite calculation, not the analytic
derivation of a one-link inequality.
-/

@[expose] public section

namespace WilsonScreening.Slab

noncomputable section

/-- Pointwise lower expression after completing the matrix square.
Here r is the inverse squared rank. The arguments x, h are the two
real parts of the local field, D, T are the centered second and first
moments in the test direction, and j, S are the normalized imaginary
trace and its variance across eigenvalues. -/
def curvature (r x h D T j S : ℝ) : ℝ :=
  let c : ℝ := 10 / 9
  let d : ℝ := 17 / 50
  1/2 + (1 - c*(1/2-r))*x - c*(1/2 - d*(1-r))*h +
    (c-3*c^2/8)*D + (c^2/4)*T^2 + (c-c^2/2)*j*T -
    (c*d+c^2/8)*S - c^2*j^2/2 - c^2*d^2*r*(j^2+S)

/-- A rational identity at infinite rank. Every nonconstant term on
the right is nonnegative on the full feasible set. -/
theorem curvature_squares (x h D T j S : ℝ) :
    curvature 0 x h D T j S =
      1125179/43335000 +
      (10/27) * (x + 3/5)^2 +
      (10/27) * (9/25 - (x^2+D+2*j*T+j^2)) +
      (55/54) * (D-T^2) +
      (215/162) * (T+(20/43)*j)^2 +
      (227/232200) * j^2 +
      (107/200) * (h-160/963)^2 +
      (47/16200) * S +
      (107/200) * (9/25-(h^2+j^2+S)) := by
  unfold curvature
  ring

/-- Uniform finite-rank correction including the possible scalar
phase of the field. No scalar phase or sign assumption is needed. -/
theorem curvature_lower {r x h D T j S : ℝ} (hr : 0 ≤ r) (hD : T^2 ≤ D)
    (hS : 0 ≤ S) (hx : x^2+D+2*j*T+j^2 ≤ 9/25)
    (hh : h^2+j^2+S ≤ 9/25) :
    1125179/43335000 - (5314/5625)*r ≤ curvature r x h D T j S := by
  have h₀ : (1125179 : ℝ)/43335000 ≤ curvature 0 x h D T j S := by
    rw [curvature_squares]
    linarith only [hD, hS, hx, hh, sq_nonneg (x + 3/5),
      sq_nonneg (T + (20/43)*j), sq_nonneg j, sq_nonneg (h-160/963)]
  have ha : -(3/5) ≤ x := by
    nlinarith [sq_nonneg (T+j), sq_nonneg (x+3/5)]
  have hb : h ≤ 3/5 := by
    nlinarith [sq_nonneg j, sq_nonneg (h-3/5)]
  have hc : j^2 + S ≤ 9/25 := by linarith [sq_nonneg h]
  unfold curvature at *
  dsimp at *
  linarith only [h₀, mul_le_mul_of_nonneg_left ha hr,
    mul_le_mul_of_nonneg_left hb hr, mul_le_mul_of_nonneg_left hc hr]

/-- In particular the pointwise part of the N/40 spectral estimate
works for ranks as low as 32. -/
theorem curvature_one_fortieth {r x h D T j S : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ 1/1024) (hD : T^2 ≤ D) (hS : 0 ≤ S)
    (hx : x^2+D+2*j*T+j^2 ≤ 9/25) (hh : h^2+j^2+S ≤ 9/25) :
    1/40 ≤ curvature r x h D T j S := by
  linarith only [curvature_lower hr hD hS hx hh, hr']

/-- A single affine majorant through height 4/27 at p. Averaging
over eigenvalues x of the squared field when their mean is p gives
the two-letter moment bound used in the marked recurrence. -/
theorem cubic_variance (p : ℝ) :
    ∃ q : ℝ, ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      x * (x-p)^2 ≤ 4/27 + q*(x-p) := by
  rcases le_total p (1/2) with h|h
  · refine ⟨(1-p)^2, fun x hx h1 => ?_⟩
    have hm := mul_nonneg (sq_nonneg (p-1/3)) (show 0 ≤ 4/3-p by linarith only [h])
    have ha := mul_nonneg (mul_nonneg hx (sub_nonneg.mpr h1))
      (show 0 ≤ 1+x-2*p by linarith)
    linarith only [hm, ha]
  · refine ⟨(1-p)^2 - (2*p-1)^2/4, fun x _ h1 => ?_⟩
    have hm := mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (x-(2*p-1)/2))
    linarith only [hm, h]

end


/-! ## Integer upper iteration

All entries represent upper bounds with denominator 100000000.
Right sides before final rounding are in the squared denominator.
At the worst rank 40000, d_k times the denominator is 5000 + k/16,
at most 5001 in all rows used. Also round the two intermediate errors
and each P upward. This intentionally differs slightly from keeping
those entries rational in the companion calculation.
-/

namespace IntegerBounds

def scale : ℕ := 100000000

def r : ℕ := 30000000

def up (x : ℕ) : ℕ := (x + scale - 1) / scale

def jPlus (k : ℕ) : ℕ := (k*k*k-k)/6 + k

def a (k : ℕ) : ℕ := 250000000 * jPlus k

def a' (k : ℕ) : ℕ := 50000000000 * jPlus k

def get (v : List ℕ) (i : ℕ) := v[i]?.getD 0

/-- Sum of products from j = m to j = k-2 inclusive. -/
def productSum (x y : List ℕ) (k m : ℕ) : ℕ :=
  ((List.range (k-1-m)).map fun i => get x (m+i) * get y (k-(m+i))).sum

structure Means where
  m : List ℕ
  y : List ℕ
  z : List ℕ

def start : Means :=
  let v := List.replicate 15 scale
  ⟨v,v,v⟩

def eps (m : List ℕ) := up (r * get m 2 + 5001 * get m 1 + a 1)

def eps' (y : List ℕ) := up (r * get y 2 + 5001 * get y 1 + a' 1)

def meanStep (v : Means) : Means :=
  let m := v.m
  let y := v.y
  let z := v.z
  let e := eps m
  let f := eps' y
  let row (old : List ℕ) (low : ℕ) (g : ℕ → ℕ) :=
    (List.range 15).map fun i =>
      if i < low ∨ i = 14 then get old i else min (get old i) (up (g i))
  ⟨row m 1 fun k =>
     if k = 1 then (r + e) * scale else
     r * get m (k+1) + 5001 * get m k + a k +
     (if k = 2 then 351000000000000 + r*e + e * get m 1
      else (r+2*e) * get m (k-1) + productSum m m k 2),
   row y 1 fun k =>
     if k = 1 then (r + f) * scale else
     r * get y (k+1) + 5001 * get y k + a' k +
     (r+e) * get y (k-1) + productSum y m k 1,
   row z 2 fun k =>
     r * get z (k+1) + 5001 * get z k + a' k +
     (if k = 2 then 900000000000000 + r*f + (2*r+e)*e
      else (r+e) * get z (k-1) + get m 1 * get m (k-1) + productSum z m k 2)⟩

def meanSteps : ℕ → Means
  | 0 => start
  | k+1 => meanStep (meanSteps k)

def testMean (v : Means) : Bool :=
  let q2 := scale * scale + r * r + 2 * r * eps' v.y
  decide (q2 ≤ 105600000 * 105600000 ∧
    q2 + scale * get v.z 2 + 2 * r * get v.z 3 + r * r ≤
      2 * 83100000 * 83100000)

def covStart := (List.range 15).map (fun k => 40*k*scale)

def covStep (m v : List ℕ) : List ℕ :=
  let e := eps m
  let p (k : ℕ) :=
    let conv := ((List.range (k-2)).map fun i =>
      get m (i+2) * get v (k-(i+2))).sum
    up (5001 * get v k + 127500000000000 * jPlus k +
      (3 * get m k * get v 1 + 4)/5 +
      (r+2*e) * get v (k-1) + 2*conv)
  (List.range 15).map fun k =>
    if k = 0 ∨ 12 < k then get v k else
    min (get v k) (up ((if k = 1 then 83100000 else 105600000) * scale +
      p k * scale + r*p (k+1) + 9000000 * get v (k+2)))

def covSteps (m : List ℕ) : ℕ → List ℕ
  | 0 => covStart
  | k+1 => covStep m (covSteps m k)

def passed (k : ℕ) : Bool :=
  let v := meanSteps k
  testMean v && decide (get (covSteps v.m k) 1 < 160000000)

/-- The square checks for the two sources and the final strict
bound for the order-one row both hold using only integer arithmetic. -/
theorem check_slab : passed 35 = true := by decide +kernel

end IntegerBounds
end WilsonScreening.Slab
