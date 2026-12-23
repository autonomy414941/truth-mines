module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The genus-two quotient for biquadratic real multiplication

Write `Dₙ(z + z⁻¹) = zⁿ + z⁻ⁿ`. We use the double plane
`w² = r (D₅(X) + b D₄(r - 2) + c)` and the product of two cyclic
covers `v¹⁰ = x⁸ - (1 + t) + t/x⁸`. The substitution below uses
the fifth power of the ratio of the two cover coordinates. This gives
a genus-two pencil and retains both the order-eight and order-five
characters.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3


variable {K : Type*} [Field K]

/-- The two Dickson polynomials are normalized at parameter one. -/
def d4 (x : K) : K := x ^ 4 - 4 * x ^ 2 + 2

def d5 (x : K) : K := x ^ 5 - 5 * x ^ 3 + 5 * x

def rhs (b c X r : K) : K := r * (d5 X + b * d4 (r - 2) + c)

/-- Right hand side of the cyclic covering equation. -/
def branch (t x : K) : K := x ^ 8 - (1 + t) + t / x ^ 8

/-- Parameters and choices of roots for the two curves. -/
structure Parameters (K : Type*) [Field K] where
  t : K
  u : K
  a : K
  d : K
  t_ne : t ≠ 0
  u_ne : u ≠ 0
  one_t : 1 - t ≠ 0
  one_u : 1 - u ≠ 0
  a_ne : a ≠ 0
  d_ne : d ≠ 0
  a_spec : a ^ 16 * u = t
  d_spec : d ^ 10 * (1 - u) = 1 - t

namespace Parameters

variable (p : Parameters K)

def b : K := 4 * (p.a ^ 8 * p.u) / ((1 - p.t) * (1 - p.u))

def c : K := -2 * (1 + p.t) * (1 + p.u) / ((1 - p.t) * (1 - p.u))

def map {L : Type*} [Field L] (f : K →+* L) : Parameters L where
  t := f p.t
  u := f p.u
  a := f p.a
  d := f p.d
  t_ne := by simpa using f.injective.ne p.t_ne
  u_ne := by simpa using f.injective.ne p.u_ne
  one_t := by simpa using f.injective.ne p.one_t
  one_u := by simpa using f.injective.ne p.one_u
  a_ne := by simpa using f.injective.ne p.a_ne
  d_ne := by simpa using f.injective.ne p.d_ne
  a_spec := by simpa using congrArg f p.a_spec
  d_spec := by simpa using congrArg f p.d_spec

@[simp] theorem map_b {L : Type*} [Field L] (f : K →+* L) : (p.map f).b = f p.b := by
  have h : f 4 = 4 := by
    rw [show (4 : K) = 1 + 1 + 1 + 1 by ring, map_add, map_add, map_add, map_one]
    ring
  simp [map, b, h]

@[simp] theorem map_c {L : Type*} [Field L] (f : K →+* L) : (p.map f).c = f p.c := by
  have h : f 2 = 2 := by
    rw [show (2 : K) = 1 + 1 by ring, map_add, map_one]
    ring
  simp [map, c, h]

end Parameters

/-- The open product, away from the coordinate zeros and poles. -/
structure Source (p : Parameters K) where
  x : K
  y : K
  v₁ : K
  v₂ : K
  x_ne : x ≠ 0
  y_ne : y ≠ 0
  v₁_ne : v₁ ≠ 0
  v₂_ne : v₂ ≠ 0
  first : v₁ ^ 10 = branch p.t x
  second : v₂ ^ 10 = branch p.u y

theorem dickson_four {z : K} (hz : z ≠ 0) :
    d4 ((z + z⁻¹) ^ 2 - 2) = z ^ 8 + (z ^ 8)⁻¹ := by
  unfold d4
  field_simp
  ring

theorem dickson_five {s : K} (hs : s ≠ 0) :
    d5 (s ^ 2 + (s ^ 2)⁻¹) = s ^ 10 + (s ^ 10)⁻¹ := by
  unfold d5
  field_simp
  ring

namespace Source

variable {p : Parameters K} (P : Source p)

def z : K := P.x / (p.a * P.y)

def q : K := P.z + P.z⁻¹

def s : K := P.v₁ / (p.d * P.v₂)

/-- The signed discriminant of the quadratic in the eighth power of `y`. -/
def delta : K := (p.t / P.x ^ 8 - P.x ^ 8) -
    P.v₁ ^ 10 / P.v₂ ^ 10 * (p.u / P.y ^ 8 - P.y ^ 8)

def W : K := P.delta / (1 - p.t)

def X : K := P.s ^ 2 + (P.s ^ 2)⁻¹

def r : K := P.q ^ 2

def w : K := P.q * (P.W / P.s ^ 5)

theorem z_ne : P.z ≠ 0 := div_ne_zero P.x_ne (mul_ne_zero p.a_ne P.y_ne)
theorem s_ne : P.s ≠ 0 := div_ne_zero P.v₁_ne (mul_ne_zero p.d_ne P.v₂_ne)

theorem ratio :
    P.s ^ 10 = P.v₁ ^ 10 / P.v₂ ^ 10 * (1 - p.u) / (1 - p.t) := by
  rw [s, div_pow, mul_pow, ← p.d_spec]
  field_simp [p.d_ne, p.one_u, P.v₂_ne]

private theorem branch_discriminant (A B t u m : K) (hA : A ≠ 0) (hB : B ≠ 0)
    (h : A - (1+t) + t/A = m * (B - (1+u) + u/B)) :
    (t/A - A - m * (u/B - B)) ^ 2 =
      (1-t)^2 + m^2 * (1-u)^2 +
      m * (4 * (u * A / B + t * B / A) - 2 * (1+t) * (1+u)) := by
  have e : (t/A - A - m * (u/B - B)) ^ 2 =
      (A + t/A - m * (B + u/B)) ^ 2 - 4 * (A - m * B) * (t/A - m * u/B) := by
    ring
  have g : A + t/A - m * (B + u/B) = (1+t) - m * (1+u) := by
    linear_combination h
  rw [e, g]
  field_simp
  ring

theorem delta_square :
    P.delta ^ 2 = (1-p.t)^2 + (P.v₁^10 / P.v₂^10)^2 * (1-p.u)^2 +
      P.v₁^10 / P.v₂^10 * (4 * (p.u * P.x^8 / P.y^8 + p.t * P.y^8 / P.x^8)
        - 2 * (1+p.t) * (1+p.u)) := by
  apply branch_discriminant _ _ _ _ _ (pow_ne_zero _ P.x_ne) (pow_ne_zero _ P.y_ne)
  change branch p.t P.x = _ * branch p.u P.y
  rw [← P.first, ← P.second, div_mul_cancel₀ _ (pow_ne_zero _ P.v₂_ne)]

theorem dickson_term :
    p.a ^ 8 * p.u * d4 (P.r - 2) = p.u * P.x ^ 8 / P.y ^ 8 + p.t * P.y ^ 8 / P.x ^ 8 := by
  rw [r, q, dickson_four P.z_ne, z, ← p.a_spec]
  field_simp [P.x_ne, P.y_ne, p.a_ne]

theorem intermediate :
    P.W ^ 2 = (P.s ^ 10) ^ 2 + (p.b * d4 (P.r - 2) + p.c) * P.s ^ 10 + 1 := by
  rw [W, div_pow, P.delta_square, ← P.dickson_term, P.ratio, Parameters.b, Parameters.c]
  field_simp [p.one_t, p.one_u, P.v₂_ne]
  ring

/-- The genus-two quotient, followed by the common sign quotient. -/
theorem equation : P.w ^ 2 = rhs p.b p.c P.X P.r := by
  rw [w, rhs, X, dickson_five P.s_ne, mul_pow, div_pow, P.intermediate,
    ← pow_mul P.s 5 2, show 5 * 2 = 10 from rfl]
  unfold r
  field_simp [P.s_ne]
  ring

end Source

end TruthMines.BiquadraticDicksonK3
