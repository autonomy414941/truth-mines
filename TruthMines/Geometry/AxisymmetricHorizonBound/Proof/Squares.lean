module

public import TruthMines.Geometry.AxisymmetricHorizonBound.Statement
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Set

namespace TruthMines.Geometry.AxisymmetricHorizonBound

/-- Derivative of the meridional primitive, written in terms of jets.
Here p = X, l = X'/2 + X (u'/u − P), e,b are the potentials, c,d
the two charges, and a is the area divided by 4π. -/
def rate (a Λ k c d s p p₁ l l₁ e e₁ b b₁ : ℝ) : ℝ :=
  -(2 * k ^ 2 * s * l + (1 + k ^ 2 * s ^ 2) * l₁) +
    k ^ 2 * (p + s * p₁) + k ^ 2 * (e ^ 2 + b ^ 2 + s * (2 * e * e₁ + 2 * b * b₁)) -
    2 * (c * (e₁ + k * (b + s * b₁)) + d * (b₁ - k * (e + s * e₁))) -
    Λ * a ^ 2 * (1 + k ^ 2 * s ^ 2) + (c ^ 2 + d ^ 2)

/-- The electromagnetic and gravitational completions use the same parameter. -/
theorem rate_bound (a Λ k c d s p p₁ l₁ e e₁ b b₁ r h : ℝ)
    (hp : 0 ≤ p)
    (hl : 0 ≤ -l₁ - p * (r ^ 2 + h ^ 2) - Λ * a ^ 2 - e₁ ^ 2 - b₁ ^ 2) :
    2 * k * (p * h + e * b₁ - b * e₁) ≤
      rate a Λ k c d s p p₁ (p₁ / 2 + p * r) l₁ e e₁ b b₁ := by
  rw [← sub_nonneg]
  have hf : 0 ≤ 1 + k ^ 2 * s ^ 2 := by positivity
  convert add_nonneg
    (add_nonneg (mul_nonneg hf hl)
      (add_nonneg (sq_nonneg (e₁ + k * (b + s * b₁) - c))
        (sq_nonneg (b₁ - k * (e + s * e₁) - d))))
    (mul_nonneg hp (add_nonneg (sq_nonneg (r - k * s * h))
      (sq_nonneg (h + k * s * r - k)))) using 1
  unfold rate
  ring

/-- Divide the Jacobi equation by the positive supersolution. -/
theorem reduce_jacobi (a Λ p p₁ p₂ g g₁ H e₁ b₁ u u₁ u₂ : ℝ) (hu : 0 < u)
    (hl : 0 ≤ -(p₁ * u₁ + p * u₂) + 2 * p * g * u₁ +
       (p₁ * g + p * g₁ - p * g ^ 2 - a ^ 2 * p * H ^ 2 -
        p₂ / 2 - Λ * a ^ 2 - e₁ ^ 2 - b₁ ^ 2) * u) :
    0 ≤ -(p₂ / 2 + (p₁ * (u₁ / u - g) + p * ((u₂ * u - u₁ * u₁) / u ^ 2 - g₁))) -
      p * ((u₁ / u - g) ^ 2 + (-a * H) ^ 2) - Λ * a ^ 2 - e₁ ^ 2 - b₁ ^ 2 := by
  convert div_nonneg hl hu.le using 1
  field_simp
  ring

/-! ## Differentiating the primitive -/

/-- A flux whose boundary jump sees both pole data and both charges. -/
def flux (a Λ k c d : ℝ) (X L E B : ℝ → ℝ) (s : ℝ) : ℝ :=
  -((1 + k ^ 2 * s ^ 2) * L s) + k ^ 2 * (s * X s) +
    k ^ 2 * (s * (E s ^ 2 + B s ^ 2)) -
    2 * (c * (E s + k * (s * B s)) + d * (B s - k * (s * E s))) -
    (Λ * a ^ 2) * (s + k ^ 2 * s ^ 3 / 3) + s * (c ^ 2 + d ^ 2)

variable {s : ℝ} {X L E B P u : ℝ → ℝ}

theorem flux_derivative (a Λ k c d : ℝ) (hx : DifferentiableAt ℝ X s)
    (hl : DifferentiableAt ℝ L s) (he : DifferentiableAt ℝ E s)
    (hb : DifferentiableAt ℝ B s) :
    HasDerivAt (flux a Λ k c d X L E B)
      (rate a Λ k c d s (X s) (deriv X s) (L s) (deriv L s)
        (E s) (deriv E s) (B s) (deriv B s)) s := by
  have t := hasDerivAt_id' s
  have h₁ := ((((t.pow 2).const_mul (k ^ 2)).const_add 1).fun_mul hl.hasDerivAt).neg
  have h₂ := (t.fun_mul hx.hasDerivAt).const_mul (k ^ 2)
  have h₃ := (t.fun_mul ((he.hasDerivAt.pow 2).add (hb.hasDerivAt.pow 2))).const_mul (k ^ 2)
  have he' := (he.hasDerivAt.add ((t.fun_mul hb.hasDerivAt).const_mul k)).const_mul c
  have hb' := (hb.hasDerivAt.sub ((t.fun_mul he.hasDerivAt).const_mul k)).const_mul d
  have h₄ := (he'.add hb').const_mul 2
  have h₅ := (t.add (((t.pow 3).const_mul (k ^ 2)).div_const 3)).const_mul (Λ * a ^ 2)
  have h₆ := t.mul_const (c ^ 2 + d ^ 2)
  convert ((((h₁.add h₂).add h₃).sub h₄).sub h₅).add h₆ using 1
  · rfl
  unfold rate
  simp only [Pi.pow_apply, Pi.add_apply]
  ring

def traceTerm (X P u : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv X s / 2 + X s * (deriv u s / u s - P s)

theorem twice {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f s) :
    DifferentiableAt ℝ (deriv f) s :=
  (hf.derivWithin (m := 1) (by exact le_rfl)).differentiableAt_one

theorem trace_derivative (hx : ContDiffAt ℝ 2 X s) (hp : ContDiffAt ℝ 1 P s)
    (hu : ContDiffAt ℝ 2 u s) (hpos : 0 < u s) :
    HasDerivAt (traceTerm X P u)
      (deriv (deriv X) s / 2 + (deriv X s * (deriv u s / u s - P s) + X s *
        ((deriv (deriv u) s * u s - deriv u s * deriv u s) / u s ^ 2 - deriv P s))) s := by
  have dx := (hx.differentiableAt (by decide)).hasDerivAt
  have du := (hu.differentiableAt (by decide)).hasDerivAt
  have dr := ((twice hu).hasDerivAt.fun_div du hpos.ne').sub hp.differentiableAt_one.hasDerivAt
  exact ((twice hx).hasDerivAt.div_const 2).add (dx.fun_mul dr)

end TruthMines.Geometry.AxisymmetricHorizonBound
end
