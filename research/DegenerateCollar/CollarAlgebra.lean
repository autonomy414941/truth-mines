import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Algebra used in the compact-section argument. These are the scalar multiplier
bounds, the angular Gram determinant test and its evaluations. They make no
formal assertion about a differential operator or an Einstein spacetime.
-/

namespace CompactCollar

noncomputable section

def beta (k : ℝ) : ℝ := 1 / 2 - (1 - k) / 4

def alpha (k : ℝ) : ℝ := (1 / 2 + beta k) / 2

/-- The rate is positive, grows strictly faster than the multiplier
before the cap, and grows slowly enough for the cap at twice log N. -/
theorem rates {k : ℝ} (hk : 0 ≤ k) (h : k < 1) :
    0 < beta k ∧ beta k < alpha k ∧ 0 < 1 - 2 * alpha k := by
  unfold alpha beta
  refine ⟨?_, ?_, ?_⟩ <;> linarith

def form (k b x y d p : ℝ) : ℝ :=
  (b + beta k) * d^2 + (1 - beta k) * y^2 - k * x * y +
  beta k * x^2 + (b - beta k) * p^2

theorem completed_square (k x y : ℝ) :
    (1 - beta k) * y^2 - k * x * y + beta k * x^2 =
    k / 2 * (x-y)^2 + (1-k) / 4 * (x^2 + 3*y^2) := by
  unfold beta
  ring

theorem growth_region {k : ℝ} (hk : 0 ≤ k) (h : k < 1) (x y d p : ℝ) :
    (1-k) / 8 * (x^2 + y^2 + d^2 + p^2) ≤ form k (alpha k) x y d p := by
  have hi : 0 ≤ 1-k := by linarith
  have hq := mul_nonneg hk (sq_nonneg (x-y))
  have hx := mul_nonneg hi (sq_nonneg x)
  have hy := mul_nonneg hi (sq_nonneg y)
  have hd := mul_nonneg hk (sq_nonneg d)
  unfold form alpha beta
  linarith only [hq, hx, hy, hd, sq_nonneg d]

/-- On the cap the derivative of the rate can vanish. The assumed bound on p
is the scalar consequence of the spectral estimate after integration. -/
theorem capped_region {k b : ℝ} (hk : 0 ≤ k) (h : k < 1) (hb : 0 ≤ b)
    (x y d p : ℝ) (hp : p^2 ≤ (1-k) / 8 * (x^2 + y^2)) :
    (1-k) / 8 * (x^2 + y^2 + d^2 + p^2) ≤ form k b x y d p := by
  have hi : 0 ≤ 1-k := by linarith
  have hq := mul_nonneg hk (sq_nonneg (x-y))
  have hx := mul_nonneg hi (sq_nonneg x)
  have hy := mul_nonneg hi (sq_nonneg y)
  have hd := mul_nonneg hk (sq_nonneg d)
  have hp' := mul_nonneg hi (sq_nonneg p)
  have hb1 := mul_nonneg hb (sq_nonneg d)
  have hb2 := mul_nonneg hb (sq_nonneg p)
  unfold form beta
  linarith only [hq, hx, hy, hd, hp', hp, hb1, hb2, sq_nonneg d, sq_nonneg p]

/-- Squared norm under the symmetric angular metric with array [[a,b],[b,d]]. -/
def normSq (a b d u v : ℝ) : ℝ := a*u^2 + 2*b*u*v + d*v^2

def pairing (a b d u v x y : ℝ) : ℝ := a*u*x + b*(u*y+v*x) + d*v*y

/-- cΓ times the squared angular speed less the squared area of the angular pair. -/
def gap (a b d w u v x y : ℝ) : ℝ :=
  w * normSq a b d u v - (a*d-b^2)*(u*y-v*x)^2

theorem gap_gram (a b d w u v x y : ℝ) :
    gap a b d w u v x y =
    (w - normSq a b d x y)*normSq a b d u v + (pairing a b d u v x y)^2 := by
  unfold gap normSq pairing
  ring

def sigma (a b t : ℝ) : ℝ := a*b+a^2*(1-t)+b^2*t

theorem sigma_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 < sigma a b t := by
  have h : 0 ≤ 1-t := by linarith
  unfold sigma
  positivity

/-- The physical stationary line is (1,1). R is the extremal radius. -/
def mpGap (a b t R : ℝ) : ℝ :=
  let L := a+b
  let s := sigma a b t
  gap (L^2/s * (a^2*t + a*b*t^2)) (L^2/s * (a*b*t*(1-t)))
    (L^2/s * (b^2*(1-t) + a*b*(1-t)^2)) (4*s/L^4)
    1 1 (2*R/(a*L^2)) (2*R/(b*L^2))

theorem mp_gap_identity {a b t R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hR : R^2 = a*b) :
    mpGap a b t R = 4*a*b / sigma a b t := by
  have hs := sigma_pos ha hb ht ht'
  have hl : 0 < a+b := by positivity
  have hcross : (1*(2*R/(b*(a+b)^2))-1*(2*R/(a*(a+b)^2)))^2 =
      4*(a-b)^2/(a*b*(a+b)^4) := by
    rw [show 1*(2*R/(b*(a+b)^2))-1*(2*R/(a*(a+b)^2)) =
      R * (2*(a-b)/(a*b*(a+b)^2)) by field_simp]
    rw [mul_pow, hR]
    field_simp
    ring
  unfold mpGap
  dsimp only
  unfold gap normSq
  rw [hcross]
  field_simp
  unfold sigma
  ring

theorem mp_gap_positive {a b t R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hR : R^2 = a*b) : 0 < mpGap a b t R := by
  rw [mp_gap_identity ha hb ht ht' hR]
  have hs := sigma_pos ha hb ht ht'
  positivity

/-- At the equator of the ring use the line (1/(2a),1) in the primed angle
and the physical length coordinate. k is the angular component of K. -/
def ringGap (a k : ℝ) : ℝ :=
  gap (4*a^2) (2*a) 3 (1/(8*a^2)) (1/(2*a)) 1 k 0

theorem ring_gap_negative {a k : ℝ} (ha : 0 < a) (hk : k^2 = 1/(8*a^4)) :
    ringGap a k = -(1/(4*a^2)) ∧ ringGap a k < 0 := by
  have hi : ringGap a k = -(1/(4*a^2)) := by
    unfold ringGap gap normSq
    rw [mul_zero, one_mul, zero_sub, neg_sq, hk]
    field_simp
    ring
  rw [hi]
  exact ⟨rfl, neg_neg_of_pos (by positivity)⟩

end

end CompactCollar
