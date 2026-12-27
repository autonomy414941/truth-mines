import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalEulerMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
  Local polynomial checks for the cubic root-count section at p > 3.
  Y = p^(-t), R = p^(t-1). M = (1-Y) times the root series.
  D = Y^index (1-Y)(1-Y^2) times the maximal-order zeta factor,
  where index denotes the p-adic valuation of the order index.
-/
set_option autoImplicit false
noncomputable section
namespace Projection.Cubic
variable {K : Type*} [Field K]

def top (Y R M : K) := Y*(1+R)*(1-Y*R)+(Y-R^2)*(M-1)

def reflects (Y R M N D E : K) : Prop :=
  R*(1+Y)*top Y R M*E = Y*(1+R)*top R Y N*D

/-- Includes partially split reduction, even if the quadratic order is
nonmaximal. The hypothesis is the quadratic order identity with
G = (1-Y) J₂(t), H = (1-R) J₂(1-t). -/
theorem linear (Y R G H : K) (h : R*(1-G)*H=Y*(1-H)*G) :
    reflects Y R (Y+(1-Y^2)*G) (R+(1-R^2)*H) ((1+Y)*G) ((1+R)*H) := by
  unfold reflects top
  linear_combination -(1+R)*(1+Y)*(R^2*Y^2+R^2*Y-R^2+R*Y^2-R*Y-Y^2)*h

/-- Irreducible modulo p. -/
theorem inert (Y R : K) (hy : 1+Y+Y^2 ≠ 0) (hr : 1+R+R^2 ≠ 0) :
    reflects Y R (1-Y) (1-R) ((1-Y^2)/(1+Y+Y^2)) ((1-R^2)/(1+R+R^2)) := by
  unfold reflects top
  field_simp
  ring

theorem eisenstein (Y R : K) :
    reflects Y R (1-Y^2) (1-R^2) (1-Y^2) (1-R^2) := by
  unfold reflects top
  ring

theorem ramifiedLinear (p Y R : K) (hp : p*Y*R=1) :
    reflects Y R (1+(p-1)*Y^2) (1+(p-1)*R^2) (Y*(1+Y)) (R*(1+R)) := by
  unfold reflects top
  have hy : Y ≠ 0 := by intro h; simp [h] at hp
  have hr : R ≠ 0 := by intro h; simp [h] at hp
  rw [show p = 1/(Y*R) by apply (eq_div_iff (mul_ne_zero hy hr)).mpr; rwa [← mul_assoc]]
  field_simp
  ring

theorem slopeTwoThirds (p Y R : K) (hp : p*Y*R=1) :
    reflects Y R (1+(p-1)*Y^2-p*Y^3) (1+(p-1)*R^2-p*R^3)
      (Y*(1-Y^2)) (R*(1-R^2)) := by
  unfold reflects top
  have hy : Y ≠ 0 := by intro h; simp [h] at hp
  have hr : R ≠ 0 := by intro h; simp [h] at hp
  rw [show p = 1/(Y*R) by apply (eq_div_iff (mul_ne_zero hy hr)).mpr; rwa [← mul_assoc]]
  field_simp
  ring

def lift (p Y M : K) := 1+(p-1)*Y^2-p*Y^3+p^2*Y^3*M

theorem triple (p Y R M : K) (hp : p*Y*R=1) :
    top Y R (lift p Y M) = p^2*Y^3*top Y R M := by
  unfold lift top
  have hy : Y ≠ 0 := by intro h; simp [h] at hp
  have hr : R ≠ 0 := by intro h; simp [h] at hp
  rw [show p = 1/(Y*R) by apply (eq_div_iff (mul_ne_zero hy hr)).mpr; rwa [← mul_assoc]]
  field_simp
  ring

theorem transport {p Y R M N D E : K} (hp : p*Y*R=1) (h : reflects Y R M N D E) :
    reflects Y R (lift p Y M) (lift p R N) (Y^3*D) (R^3*E) := by
  unfold reflects at *
  rw [triple _ _ _ _ hp, triple _ _ _ _ (show p*R*Y=1 by rwa [mul_right_comm])]
  linear_combination p^2*Y^3*R^3*h

end Projection.Cubic

namespace Projection.Cubic
variable {K : Type*} [Field K]

/-- The special root coefficient clears the first transformation
without an extra multiplier dependent on the order. -/
theorem beta_special (Y M : K) :
    top Y (Y^2) M = Y*(1-Y^3)*(M+Y^2) := by
  unfold top
  ring

theorem beta_dual (Y N : K) :
    top (Y^2) Y N = Y^2*(1+Y)*(1-Y^3) := by
  unfold top
  ring

theorem beta_ratio (Y M N D E : K) (hy : Y ≠ 0)
    (h₁ : 1+Y ≠ 0) (h₂ : 1-Y^3 ≠ 0) (h : reflects Y (Y^2) M N D E) :
    (M+Y^2)*E = (1+Y^2)*D := by
  unfold reflects at h
  rw [beta_special, beta_dual] at h
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hy) h₁) h₂)
  linear_combination h

/-- Special Fourier coefficient at homogeneous degree -1.
m is the density of the curve on the projective plane mod p,
z is the power of Y⁻² at a primitive nonzero cubic value. -/
theorem beta_transform (Y m z : K) (hy : Y ≠ 0) (hq : 1+Y^3 ≠ 0)
    (h : 1-Y^2 ≠ 0) :
    (1+Y)*((1+Y^2+Y*((1/Y^3+1)*m-1))/(1+Y^3)
      - (1+(m-Y^3)/Y^2) + (1-Y)*(z-Y^2)/(1-Y^2)) = z := by
  field_simp
  ring

/-- Determinant for the trace-zero norm form. -/
theorem product_det (a b c d : K) :
    ((a*d-b*c)*(a*(-b-d)-b*(-a-c))*(c*(-b-d)-d*(-a-c)))^2
    = (a*d-b*c)^6 := by ring

end Projection.Cubic
